// SPDX-License-Identifier: AGPL-3.0-or-later
//! A provider receives the authored domain independently of enumeration support.
use super::*;
use filament_exact::{
    CollectionKind, CollectionType, FieldValue, IntegerInterval, OptionValue, Presence, ValueType,
};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment, TypeEnvironmentLimits,
};
use fsl_analyze::provider::ProviderVerdict;

#[derive(Clone, Copy, Debug)]
enum Domain {
    Sequence,
    Recursive,
}

impl ExternalProvider for Domain {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let [item] = request.items() else {
            panic!("expected only P");
        };
        let selection = request.induction_selection(item.index()).unwrap();
        let obligation = selection.obligation();
        let package: Value = serde_json::from_slice(request.package().bytes()).unwrap();
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let (bounds, storage) = (context.bounds(), context.storage());
        let graph = fsl_replay::WireGraph::of_package_value(&package, bounds, storage).unwrap();
        let declaration = |name: &str| {
            let node = package["semantic_graph"]["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|n| n["declaration"]["qualified_name"] == json!([name]))
                .unwrap_or_else(|| panic!("missing declaration {name}"));
            graph
                .key_of_value(&node["node_id"], bounds, storage)
                .expect("the declaration has a structural key")
        };
        assert_eq!(obligation.property(), &declaration("P"));
        assert_eq!(obligation.base(), &declaration("B"));
        assert_eq!(obligation.step(), &declaration("S"));
        assert_eq!(obligation.order(), &declaration("O"));
        let expected = match self {
            Self::Sequence => ValueType::collection(
                CollectionType::new(CollectionKind::Sequence, ValueType::Integer, None),
                bounds,
                storage,
            ).expect("the fixture sequence type constructs"),
            Self::Recursive => ValueType::Composite(declaration("Link")),
        };
        assert_eq!(obligation.domain(), &expected);
        Ok(vec![ProviderAnswer::new(
            item.index(),
            item.kind(),
            ProviderVerdict::Unknown,
        )
        .unwrap()])
    }
}

fn domain_paths(domain: Domain, property: &str) -> (Case, [Value; 2]) {
    let (declaration, ty) = match domain {
        Domain::Sequence => ("", "Sequence<Integer>"),
        Domain::Recursive => (
            "record Link { head: Int[0,9]; tail: Option<Link>; }",
            "Link",
        ),
    };
    let source = format!(
        "{declaration}
predicate P using values(n: {ty}): Boolean {{ {property} }}
predicate B using values(b: {ty}): Boolean {{ true }}
predicate S using values(x: {ty}, y: {ty}): Boolean {{ false }}
function O using values(x: {ty}): Integer pure {{ 0 }}
induction ByRank of P {{ base B; step S; order O; }}
"
    );
    paths_for_source(&source, json!([{"claim":"P","kind":"value-validity"}]))
}

fn exercise_domain(domain: Domain) {
    let (case, inputs) = domain_paths(domain, "1 = 1");
    for input in inputs {
        let refused = prove(&case, &input, vec![]);
        let record = &refused["items"][0]["record"];
        assert_eq!(record["result"], "unsupported", "{refused}");
        assert_eq!(record["diagnostic"]["detail"]["kind"], "induction");

        let routed = prove(&case, &input, vec![induction_engine(Box::new(domain))]);
        let record = &routed["items"][0]["record"];
        assert_eq!(record["backend"], BACKEND, "{routed}");
        assert_eq!(record["result"], "inconclusive", "{routed}");
    }
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
fn unbounded_sequence_negotiates_induction_without_enumeration() {
    exercise_domain(Domain::Sequence);
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
fn recursive_record_negotiates_induction_without_enumeration() {
    exercise_domain(Domain::Recursive);
}

#[derive(Debug)]
struct BaseWitness(Domain);

impl ExternalProvider for BaseWitness {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _: &Cancel,
        _: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let [item] = request.items() else {
            panic!("expected only P");
        };
        let selection = request.induction_selection(item.index()).unwrap();
        let obligation = selection.obligation();
        let [base] = obligation.base_parameters() else {
            panic!("one parameter in B");
        };
        let witness = match (self.0, obligation.domain()) {
            (Domain::Sequence, ValueType::Collection(ty)) => {
                let context = fsl_replay_base::test_support::FixtureContext::new();
                match filament_exact::construct_collection(
                    ty,
                    vec![],
                    context.bounds(),
                    context.storage(),
                ) {
                    filament_exact::Outcome::Completed(empty) => empty,
                    filament_exact::Outcome::Stopped(stop) => {
                        panic!("the unbounded sequence admits an empty value: {stop:?}")
                    }
                }
            }
            (Domain::Recursive, ValueType::Composite(link)) => link_witness(link),
            _ => panic!("expected the authored domain for {:?}", self.0),
        };
        Ok(vec![selection
            .refutation_answer(vec![(base.node(), witness)])
            .unwrap()])
    }
}

fn link_witness(link: &filament_exact::NodeKey) -> Scalar {
    use fsl_replay_base::test_support::prelude::{fixture_integer_value, FixtureContext};

    let fixture = FixtureContext::new();
    let (bounds, storage) = (fixture.bounds(), fixture.storage());
    let head = ValueType::Int(
        IntegerInterval::construct(
            fixture_integer_value(0),
            fixture_integer_value(9),
            bounds,
            storage,
        )
        .expect("the authored integer domain is non-empty"),
    );
    let tail_type = ValueType::option(ValueType::Composite(link.clone()), bounds, storage)
        .expect("the recursive option type constructs");
    let filament_exact::Outcome::Completed(tail) = OptionValue::construct_admitted(
        ValueType::Composite(link.clone()), None, bounds, storage,
    ) else {
        panic!("the fixture's absent option must construct");
    };
    let shape = CompositeShape::Record(vec![
        FieldDeclaration::new("head", head, Presence::Required),
        FieldDeclaration::new("tail", tail_type, Presence::Required),
    ]);
    TypeEnvironment::bounded(
        [CompositeDeclaration::new(link.clone(), "Link", shape)],
        [], TypeEnvironmentLimits::default(), bounds, storage,
    )
        .unwrap()
        .record(
            link.clone(),
            vec![
                (
                    "head",
                    FieldValue::Present(Scalar::Integer(
                        fsl_replay_base::test_support::fixture_integer_value(0),
                    )),
                ),
                ("tail", FieldValue::Present(tail)),
            ],
            bounds,
            storage,
        )
        .unwrap()
}

fn check_base(domain: Domain) {
    let (case, inputs) = domain_paths(domain, "1 = 0");
    for input in inputs {
        command::with_analyze_execution(
            &case.json("analyze.json", &input),
            RunLimits::default(),
            &CommandLimits::analyze(),
            &crate::negotiation::Fr290,
            vec![induction_engine(Box::new(BaseWitness(domain)))],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let result = compute.execute().unwrap();
                let item = &result.value.as_value()["items"][0];
                assert_eq!(item["record"]["backend"], BACKEND, "{item}");
                assert_eq!(item["record"]["result"], "refuted", "{item}");
                assert_eq!(item["replay"]["reproduced"], true);
                let bytes = reader.encode(&result, LIMITS).unwrap();
                let read = reader.read(&bytes, LIMITS).expect("B holds but P fails");
                assert!(matches!(
                    read.facts().records[0].value(),
                    fsl_replay::TerminalValue::Refuted
                ));
                let mut stored: Value = serde_json::from_slice(&bytes).unwrap();
                let value =
                    &mut stored["outcome"]["items"][0]["counterexample"]["values"][0]["value"];
                let wrong = json!({"type":"boolean","value":false});
                match domain {
                    Domain::Sequence => {
                        assert_eq!(*value, json!({"type":"sequence","elements":[]}));
                        value["elements"] = json!([wrong]);
                    }
                    Domain::Recursive => {
                        assert_eq!(value["type"], "record");
                        let head = &mut value["fields"][0];
                        assert_eq!(head["name"], "head");
                        assert_eq!(head["value"], json!({"type":"integer","value":"0"}));
                        head["value"] = wrong;
                    }
                }
                assert!(matches!(
                    reader.read(&serde_json::to_vec(&stored).unwrap(), LIMITS),
                    Err(command::AnalyzeReadError::Context(
                        "/items/counterexample/value"
                    ))
                ));
            },
        )
        .expect("admit induction over a non-enumerable domain");
    }
}

#[test]
#[trace("FSpec-FR-347-AC-3", "FSpec-FR-833-AC-11")]
fn unbounded_sequence_base_refutation_round_trips() {
    check_base(Domain::Sequence);
}

#[test]
#[trace("FSpec-FR-347-AC-3", "FSpec-FR-833-AC-11")]
fn recursive_record_base_refutation_round_trips() {
    check_base(Domain::Recursive);
}
