// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-250 through the public source and checked-package operations.
use super::*;
use filament_exact::Value as Scalar;
use fsl_analyze::analyze::BackendTool;
use fsl_analyze::provider::{ExternalProvider, ProviderAnswer, ProviderRequest};
use fsl_command::command::{self, AnalyzeReadContext, AnalyzeReadLimits, CommandLimits};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_route::{
    BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
};
use std::sync::{Arc, OnceLock};

const BACKEND: &str = "inductive-values";
const LIMITS: AnalyzeReadLimits = AnalyzeReadLimits {
    bytes: 16_777_216,
    items: 8,
    replay_cases: 1000,
};
const SIBLING: &str = "
predicate Other using values(m: Integer): Boolean { m != 1 }
predicate Start using values(a: Integer): Boolean { a != 1 }
predicate Next using values(i: Integer, j: Integer): Boolean { i = 0 and j = 1 }
function Rank using values(k: Integer): Integer pure { if k = 1 then 1 else 0 }
induction First of Other { base Start; step Next; order Rank; }
";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Part {
    Proof,
    Base,
    Step,
    FlatRank,
}

fn paths(part: Part, items: Value) -> (Case, [Value; 2]) {
    let (property, base, step, rank) = match part {
        Part::Proof => ("n = n", "true", "false", "0"),
        Part::Base => ("n != n", "true", "false", "0"),
        Part::Step => (
            "n != 1",
            "b != 1",
            "x = 0 and y = 1",
            "if x = 1 then 1 else 0",
        ),
        Part::FlatRank => ("n != 1", "b != 1", "x = 0 and y = 1", "0"),
    };
    let source = format!(
        "{SIBLING}
function SameBody using values(n: Integer): Boolean pure {{ {property} }}
predicate P using values(n: Integer): Boolean {{ {property} }}
predicate B using values(b: Integer): Boolean {{ {base} }}
predicate S using values(x: Integer, y: Integer): Boolean {{ {step} }}
function O using values(x: Integer): Integer pure {{ {rank} }}
induction Second of P {{ base B; step S; order O; }}
function Ordinary using values(n: Int[0,3]): Boolean pure {{ n <= 3 }}
"
    );
    paths_for_source(&source, items)
}

fn paths_for_source(source: &str, items: Value) -> (Case, [Value; 2]) {
    let source = format!("{SOURCE}{source}");
    checked_source_and_package(&source, request(items))
}

fn checked_source_and_package(source: &str, source_input: Value) -> (Case, [Value; 2]) {
    let (case, _) = counter(source.as_bytes(), &source_input);
    let mut compile = json!({"format":"native-compile/1","request":{
        "program":source_input["request"]["program"],
        "output":{"package":"package.json"}, "handoff":{"directory":"handoff",
        "package_name":"inductive-values", "native_join":{"storage":16777216_u64}}
    }});
    if let Some(models) = source_input["request"].get("models") {
        compile["request"]["models"] = models.clone();
    }
    command::compile(&command::CompileRequest::new(
        &case.json("compile.json", &compile),
    ))
    .expect("emit checked inductions");
    let mut package = source_input.clone();
    package["request"]
        .as_object_mut()
        .unwrap()
        .remove("program");
    package["request"]["package"] = json!({"directory":"handoff"});
    (case, [source_input, package])
}

/// Wire keys for the checked P, B and S declarations, independent of the
/// assignments in the result document.
#[derive(Debug)]
struct Parameters {
    property: Value,
    base: Value,
    smaller: Value,
    next: Value,
}

#[derive(Debug)]
struct Witness {
    part: Part,
    parameters: Arc<OnceLock<Parameters>>,
}

impl ExternalProvider for Witness {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let package = serde_json::from_slice(request.package().bytes()).unwrap();
        let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
        let graph = fsl_replay::WireGraph::of_package_value(&package, bounds, storage).unwrap();
        let mut answers = Vec::new();
        for item in request.items() {
            let selection = request
                .induction_selection(item.index())
                .expect("bound obligation");
            let obligation = selection.obligation();
            let base = obligation.base_parameters()[0].node();
            let x = obligation.step_parameters()[0].node();
            let y = obligation.step_parameters()[1].node();
            let selected = selection.original_index().get() == 1;
            if selected {
                self.parameters
                    .set(Parameters {
                        property: graph
                            .wire_value(&selection.target().parameters()[0].node())
                            .unwrap(),
                        base: graph.wire_value(&base).unwrap(),
                        smaller: graph.wire_value(&x).unwrap(),
                        next: graph.wire_value(&y).unwrap(),
                    })
                    .unwrap();
            }
            if selected && self.part == Part::Proof {
                answers.push(selection.proof_answer().unwrap());
                continue;
            }
            let zero = Scalar::Integer(fsl_replay_base::test_support::fixture_integer_value(0));
            let one = Scalar::Integer(fsl_replay_base::test_support::fixture_integer_value(1));
            let assignments = if selected && self.part == Part::Base {
                vec![(base, zero)]
            } else if selected {
                vec![(y, one), (x, zero)]
            } else {
                vec![(x, zero), (y, one)]
            };
            answers.push(selection.refutation_answer(assignments).unwrap());
        }
        Ok(answers)
    }
}

fn provider(part: Part, parameters: Arc<OnceLock<Parameters>>) -> Engine {
    induction_engine(Box::new(Witness { part, parameters }))
}

fn induction_engine(provider: Box<dyn ExternalProvider>) -> Engine {
    let descriptor = BackendDescriptor::new(
        Candidate::new(fsl_foundation::BackendId::new(BACKEND)),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [(
            filament_checked::model::capability::Capability::ValueValidity,
            Mode::Unbounded,
        )],
        None,
        None,
    )
    .unwrap()
    .with_obligation_forms([ObligationForm::Induction]);
    Engine::external(
        descriptor,
        BackendTool::new(BACKEND, "1").unwrap(),
        provider,
    )
    .unwrap()
}

fn prove(case: &Case, input: &Value, engines: Vec<Engine>) -> Value {
    let mut request = input.clone();
    request["format"] = json!("native-prove/1");
    command::prove_with_providers_and_limits(
        &case.json("prove.json", &request),
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        engines,
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("prove and read the strict terminal document")
    .outcome
    .as_json()
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
fn an_ordinary_backend_cannot_claim_an_induction() {
    let (case, inputs) = paths(
        Part::Base,
        json!([
            {"claim":"P","kind":"value-validity"},
            {"claim":"P","kind":"value-validity","backend":"value-checker"},
            {"claim":"Ordinary","kind":"value-validity"},
            {"claim":"SameBody","kind":"value-validity"}
        ]),
    );
    for input in inputs {
        let analyzed = command::analyze_with_providers_and_limits(
            &case.json("analyze.json", &input),
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
        )
        .unwrap();
        for document in [analyzed.value.as_value(), &prove(&case, &input, vec![])] {
            let items = document["items"].as_array().unwrap();
            assert_eq!(items[2]["record"]["result"], "proved", "{document}");
            assert_ne!(
                items[3]["request"]["claim"], items[0]["request"]["claim"],
                "{document}"
            );
            assert_ne!(
                items[3]["record"]["diagnostic"]["detail"]["kind"],
                "induction"
            );
            for item in &document["items"].as_array().unwrap()[..2] {
                assert_eq!(item["record"]["result"], "unsupported", "{item}");
                assert_eq!(item["claim_name"], "P");
                assert_eq!(item["request"]["kind"], "value-validity");
                assert_eq!(item["record"]["diagnostic"]["detail"]["kind"], "induction");
            }
        }
    }
}

fn binding(parameter: &Value, value: i64) -> Value {
    json!({"parameter":parameter,"value":{"type":"integer","value":value.to_string()}})
}

fn assert_outcome(document: &Value, part: Part, keys: &Parameters) {
    let sibling = &document["items"][0];
    assert_eq!(sibling["record"]["result"], "refuted", "{sibling}");
    assert_eq!(sibling["claim_name"], "Other");
    let item = &document["items"][1];
    assert_eq!(item["request_index"], 1);
    assert_eq!(item["claim_name"], "P");
    assert_eq!(item["record"]["backend"], BACKEND, "{item}");
    if part == Part::Proof {
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], "uncertified");
        assert!(item.get("counterexample").is_none());
        return;
    }
    if part == Part::FlatRank {
        assert_eq!(item["record"]["result"], "inconclusive");
        assert_eq!(item["record"]["cause"]["kind"], "replay-parity");
        assert!(item.get("counterexample").is_none());
        return;
    }
    assert_eq!(item["record"]["result"], "refuted", "{item}");
    assert_eq!(item["replay"]["target"]["function"], "P");
    assert_eq!(item["replay"]["reproduced"], true);
    let expected = if part == Part::Base {
        vec![binding(&keys.base, 0)]
    } else {
        vec![binding(&keys.smaller, 0), binding(&keys.next, 1)]
    };
    assert_eq!(item["counterexample"]["values"], json!(expected));
}

fn check_readback(reader: &AnalyzeReadContext<'_>, bytes: &[u8], part: Part, keys: &Parameters) {
    let read = reader
        .read(bytes, LIMITS)
        .expect("the actual assignments reproduce");
    assert_eq!(read.facts().records.len(), 2);
    if part == Part::Proof {
        assert!(matches!(
            read.facts().records[1].value(),
            fsl_replay::TerminalValue::Proved { .. }
        ));
        return;
    }
    let original: Value = serde_json::from_slice(bytes).unwrap();
    let change = |field: &str, value: Value| {
        let mut document = original.clone();
        *document["outcome"]["items"][1].pointer_mut(field).unwrap() = value;
        reader.read(&serde_json::to_vec(&document).unwrap(), LIMITS)
    };
    let values = "/counterexample/values";
    let reject = |bindings: Value| {
        assert!(
            change(values, bindings.clone()).is_err(),
            "accepted {bindings}"
        );
    };
    assert!(change("/request_index", json!(0)).is_err());
    assert!(change("/record/backend", json!("value-checker")).is_err());
    reject(original["outcome"]["items"][0]["counterexample"]["values"].clone());
    if part == Part::Base {
        reject(json!([binding(&keys.property, 0)]));
        reject(json!([{"parameter":keys.base,"value":{"type":"boolean","value":false}}]));
        return;
    }
    let x = binding(&keys.smaller, 0);
    let y = binding(&keys.next, 1);
    let base = binding(&keys.base, 0);
    change(values, json!([y, x])).expect("order independent identity lookup");
    for wrong in [
        json!([binding(&keys.smaller, 2), y]),
        json!([binding(&keys.smaller, 1), binding(&keys.next, 0)]),
    ] {
        assert!(matches!(
            change(values, wrong),
            Err(command::AnalyzeReadError::Context(
                "/items/counterexample/replay"
            ))
        ));
    }
    reject(json!([x]));
    reject(json!([base, y]));
    reject(json!([x, y, base]));
    assert!(matches!(
        change(values, json!([x, x, y])),
        Err(command::AnalyzeReadError::Assignments(_))
    ));
}

fn exercise(part: Part) {
    let (case, inputs) = paths(
        part,
        json!([
            {"claim":"Other","kind":"value-validity"},
            {"claim":"P","kind":"value-validity","backend":BACKEND}
        ]),
    );
    for input in inputs {
        let parameters = Arc::new(OnceLock::new());
        command::with_analyze_execution(
            &case.json("analyze.json", &input),
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![provider(part, parameters.clone())],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let result = compute.execute().expect("analyze both inductions");
                let keys = parameters
                    .get()
                    .expect("P dispatched to the capable provider");
                assert_outcome(result.value.as_value(), part, keys);
                if part != Part::FlatRank {
                    let bytes = reader
                        .encode(&result, LIMITS)
                        .expect("context-bound result");
                    check_readback(&reader, &bytes, part, keys);
                }
            },
        )
        .expect("admit analyze");
        let parameters = Arc::new(OnceLock::new());
        let document = prove(&case, &input, vec![provider(part, parameters.clone())]);
        assert_outcome(&document, part, parameters.get().unwrap());
    }
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-3", "FSpec-FR-833-AC-11")]
fn base_counterexample_uses_only_the_base_parameter() {
    exercise(Part::Base);
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-3", "FSpec-FR-833-AC-11")]
fn step_counterexample_replays_both_declared_parameters_by_identity() {
    exercise(Part::Step);
}

#[test]
#[trace("FSpec-FR-347-AC-3")]
fn equal_ranks_do_not_refute_an_induction_step() {
    exercise(Part::FlatRank);
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-833-AC-11")]
fn structural_induction_proves_without_claiming_certification() {
    exercise(Part::Proof);
}

mod domains;
mod enumeration;
mod smt;
