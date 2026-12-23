// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-483 and FR-484 (TC-972, TC-973): the `value-validity` check arm.
//!
//! The FSpec vectors `proposals/backend-check-arm-v1/vectors.json` are read
//! from the pinned package. A vector's `model` is a small
//! expression over bounded integers; each is written out as an FSL function,
//! compiled through S1 to S4 and checked by the arm through `analyze`, and
//! the arm's result is compared with the vector's result, cause and locus and
//! with an independent evaluation of the model. Every value-validity vector
//! that negotiates `supported` is accounted for below: decided here, decided
//! with a named deviation, or named as outside this arm. Counts are derived
//! from the vectors.
//!
//! The vectors place a clause at occurrence role `claim`; the tests build
//! that key on the function's node, as the vector states it.

use crate::provider_test_support::{answers, copy_verdict};
use crate::route::TestRoot;
use crate::value_validity_support::{package_of, package_with_source_mode};
use filament_semantic_value::checking::CheckMode;
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_integer_value, fixture_origin, fixture_storage, FixtureNumberExt,
};
use fsl_semantics::check::capability_wire;
use std::collections::{BTreeMap, HashMap};
use std::num::NonZeroU64;

use filament_checked::model::capability::Capability;
use filament_exact::{Cancel, IntegerInterval, Value};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as LocationOrigin,
};
use fsl_analyze::analyze::{
    analyze_items, value_item, AnalyzeItem, AnalyzeRecord, DispositionKind, Engine, Engines,
};
use fsl_analyze::provider::{provider_item, ExternalProvider, ProviderRequest, ProviderVerdict};
use fsl_analyze::value_check::{manifest, NativeValueTarget, ValueRequest};
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::value_check::{
    ParameterDomain, ValueCheckSelection, ValueCheckVerdict, ValueTarget, Violation,
};
use fsl_replay::OutcomeItem;
use fsl_replay::{
    Certification, DisagreementCause, IncompleteCause, InconclusiveCause, ModelCheckLimit,
    OccurrenceKey, ProofBasis, TerminalValue,
};
use fsl_route::Mode;
use fsl_semantics::check::NodeTag;
use ix_trace_rs::trace;
use serde_json::Value as Json;

// ---- reading the vectors ----

fn vectors() -> Vec<Json> {
    let document = crate::published_fspec::json("proposals/backend-check-arm-v1/vectors.json");
    document["cases"].as_array().expect("cases").clone()
}

fn descriptor_cases() -> Vec<Json> {
    let document = crate::published_fspec::json("proposals/backend-check-arm-v1/vectors.json");
    document["descriptor_cases"].as_array().unwrap().clone()
}

/// The value-validity vectors the negotiation settles `supported`: the ones
/// that reach an arm.
fn supported() -> Vec<Json> {
    vectors()
        .into_iter()
        .filter(|c| {
            c["item"]["kind"] == "value-validity" && c["negotiation"]["disposition"] == "supported"
        })
        .collect()
}

fn id_of(case: &Json) -> &str {
    case["id"].as_str().unwrap()
}

/// The functions a model declares, by name.
fn functions(model: &Json) -> Vec<(String, Json)> {
    model["functions"]
        .as_object()
        .map(|f| f.iter().map(|(k, v)| (k.clone(), v.clone())).collect())
        .unwrap_or_default()
}

fn calls(e: &Json, out: &mut Vec<String>) {
    if let Json::Array(items) = e {
        if items[0] == "call" {
            out.push(items[1].as_str().unwrap().to_owned());
        }
        items.iter().skip(1).for_each(|i| calls(i, out));
    }
}

/// Which vectors the arm cannot be given as an FSL package, and why.
#[derive(Debug, PartialEq)]
enum Shape {
    /// A clause model the arm decides.
    Clause,
    /// A scalar-operation model.
    Scalar,
    /// A call to a function that has no declared body (FR-484-AC-9).
    CalleeAbsent,
    /// A function that calls itself without a decreasing measure: FSL's
    /// termination check admits none, so no package holds it.
    NonReturning,
    /// No model: the vector exercises another provider or form.
    NoModel,
}

fn shape(case: &Json) -> Shape {
    let model = &case["model"];
    let declared: Vec<String> = functions(model).into_iter().map(|(n, _)| n).collect();
    let mut called = Vec::new();
    calls(&model["goal"], &mut called);
    for (_, f) in functions(model) {
        calls(&f["body"], &mut called);
    }
    if model.get("goal").is_none() && model.get("body").is_none() {
        return Shape::NoModel;
    }
    if model["body"].is_array() {
        return Shape::Scalar;
    }
    for (name, f) in functions(model) {
        let mut inner = Vec::new();
        calls(&f["body"], &mut inner);
        if inner.contains(&name) {
            return Shape::NonReturning;
        }
    }
    if called.iter().any(|c| !declared.contains(c)) {
        return Shape::CalleeAbsent;
    }
    Shape::Clause
}

// ---- the model as FSL source, and as an independent evaluation ----

fn source(e: &Json) -> String {
    match e {
        Json::Number(n) => {
            let n = n.as_i64().unwrap();
            if n < 0 {
                format!("(0 - {})", -n)
            } else {
                n.to_string()
            }
        }
        Json::String(name) => name.clone(),
        Json::Array(items) => {
            let op = items[0].as_str().unwrap();
            let arg = |i: usize| source(&items[i]);
            match op {
                "call" => {
                    let args: Vec<String> = (2..items.len()).map(arg).collect();
                    format!("{}({})", items[1].as_str().unwrap(), args.join(", "))
                }
                // The vector's `narrow` annotation supplies the function's
                // result bound; the checked source body remains its operand.
                "narrow" => arg(3),
                "if" => format!("(if {} then {} else {})", arg(1), arg(2), arg(3)),
                "@" => arg(2),
                "/" => format!("({} div {})", arg(1), arg(2)),
                _ => format!("({} {op} {})", arg(1), arg(2)),
            }
        }
        other => panic!("bad expression {other}"),
    }
}

/// `None` when the expression is undefined at `vars`.
fn eval(e: &Json, vars: &HashMap<String, i128>, functions: &Json) -> Option<i128> {
    match e {
        Json::Number(n) => Some(i128::from(n.as_i64().unwrap())),
        Json::String(name) => Some(vars[name]),
        Json::Array(items) => {
            let op = items[0].as_str().unwrap();
            let arg = |i: usize| eval(&items[i], vars, functions);
            let flag = |b: bool| Some(i128::from(b));
            match op {
                "+" => Some(arg(1)? + arg(2)?),
                "-" => Some(arg(1)? - arg(2)?),
                "*" => Some(arg(1)? * arg(2)?),
                "/" => {
                    let (a, d) = (arg(1)?, arg(2)?);
                    (d != 0).then(|| a.div_euclid(d))
                }
                ">" => flag(arg(1)? > arg(2)?),
                "<" => flag(arg(1)? < arg(2)?),
                "<=" => flag(arg(1)? <= arg(2)?),
                ">=" => flag(arg(1)? >= arg(2)?),
                "=" => flag(arg(1)? == arg(2)?),
                "!=" => flag(arg(1)? != arg(2)?),
                "and" => {
                    if arg(1)? == 0 {
                        Some(0)
                    } else {
                        flag(arg(2)? != 0)
                    }
                }
                "@" => arg(2),
                "if" => {
                    if arg(1)? != 0 {
                        arg(2)
                    } else {
                        arg(3)
                    }
                }
                "call" => {
                    let function = &functions[items[1].as_str().unwrap()];
                    let mut scope = HashMap::new();
                    for (i, p) in function["params"].as_array().unwrap().iter().enumerate() {
                        scope.insert(p.as_str().unwrap().to_owned(), arg(2 + i)?);
                    }
                    eval(&function["body"], &scope, functions)
                }
                other => panic!("operation {other} has no FSL spelling here"),
            }
        }
        other => panic!("bad expression {other}"),
    }
}

type Vars = HashMap<String, i128>;

fn assignments(model: &Json) -> Vec<Vars> {
    let mut all = vec![HashMap::new()];
    for v in model["variables"].as_array().unwrap() {
        let (lo, hi) = (v["lo"].as_i64().unwrap(), v["hi"].as_i64().unwrap());
        all = all
            .into_iter()
            .flat_map(|m| {
                (lo..=hi).map(move |x| {
                    let mut m = m.clone();
                    m.insert(v["name"].as_str().unwrap().to_owned(), i128::from(x));
                    m
                })
            })
            .collect();
    }
    all
}

/// Every assignment at which the clause goal is false or undefined.
fn violations(model: &Json) -> Vec<Vars> {
    assignments(model)
        .into_iter()
        .filter(|vars| eval(&model["goal"], vars, &model["functions"]) != Some(1))
        .collect()
}

fn param_list(model: &Json) -> String {
    model["variables"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| {
            format!(
                "{}: Int[{}, {}]",
                v["name"].as_str().unwrap(),
                v["lo"],
                v["hi"]
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn declarations_of(model: &Json) -> String {
    let mut text = String::new();
    for (name, function) in functions(model) {
        let params: Vec<String> = function["params"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| format!("{}: Integer", p.as_str().unwrap()))
            .collect();
        text += &format!(
            "function {name} using v({}): Integer pure {{ {} }}\n",
            params.join(", "),
            source(&function["body"])
        );
    }
    if model["goal"].is_array() {
        text += &format!(
            "function subject using v({}): Boolean pure {{ {} }}\n",
            param_list(model),
            source(&model["goal"])
        );
    } else {
        let result_type = match model["body"][0].as_str() {
            Some("and" | ">" | "<" | "=") => "Boolean".to_owned(),
            Some("narrow") => format!("Int[{}, {}]", model["body"][1], model["body"][2]),
            _ => "Integer".to_owned(),
        };
        text += &format!(
            "function subject using v({}): {} pure {{ {} }}\n",
            param_list(model),
            result_type,
            source(&model["body"])
        );
    }
    text
}

/// The path to a vector's marked expression, using the same child indices as
/// the checked package's body locations. The `@` marker labels the expression
/// but does not add a source node of its own.
fn marked_path(expression: &Json, marker: &str) -> Option<Vec<usize>> {
    fn visit(expression: &Json, marker: &str, path: &mut Vec<usize>) -> bool {
        let Json::Array(items) = expression else {
            return false;
        };
        if items.first().and_then(Json::as_str) == Some("@")
            && items.get(1).and_then(Json::as_str) == Some(marker)
        {
            return true;
        }
        if items.first().and_then(Json::as_str) == Some("narrow") {
            return items.get(3).is_some_and(|child| visit(child, marker, path));
        }
        for (index, child) in items.iter().enumerate().skip(1) {
            path.push(index - 1);
            if visit(child, marker, path) {
                return true;
            }
            path.pop();
        }
        false
    }

    let mut path = Vec::new();
    visit(expression, marker, &mut path).then_some(path)
}

fn marked_scalar_key(package: &CheckedPackage, model: &Json) -> OccurrenceKey {
    let marker = model["occurrence"]
        .as_str()
        .expect("vector occurrence label");
    let path = marked_path(&model["body"], marker)
        .unwrap_or_else(|| panic!("the model has no occurrence marker {marker:?}"));
    let matches: Vec<OccurrenceKey> = package
        .checker_record()
        .requirements()
        .iter()
        .filter_map(|(key, record)| {
            if record.requirements().kind() != Capability::ValueValidity
                || record.owner() != Some("subject")
            {
                return None;
            }
            let location = package
                .checked()
                .occurrences()
                .resolve(&key.node().clone(), key.origin())?;
            (location.path() == path).then(|| key.clone())
        })
        .collect();
    assert_eq!(matches.len(), 1, "{marker}: {matches:?}");
    matches.into_iter().next().expect("one marked occurrence")
}

// ---- compiling and running ----

fn package_of_mode(declarations: &str, mode: CheckMode) -> CheckedPackage {
    package_with_source_mode(declarations, mode).0
}

fn wire_of(package: &CheckedPackage, function: &str) -> filament_exact::NodeKey {
    let callable = package
        .checked()
        .functions()
        .callable(function)
        .expect("the function exists");
    package
        .checker_record()
        .semantic_graph()
        .node(callable.identity().clone())
        .and_then(|node| node.function_body())
        .expect("the function node holds its body expression")
}

/// The key the vector names: the function's Boolean body expression node (FSpec
/// FR-290) at the vector's role and
/// ordinal.
fn key_of(package: &CheckedPackage, function: &str, occurrence: &Json) -> OccurrenceKey {
    OccurrenceKey::new(
        wire_of(package, function),
        fixture_origin(
            occurrence["role"].as_str().unwrap(),
            occurrence["ordinal"].as_u64().unwrap(),
        ),
    )
}

/// A cancellation that ends the run after a minute, so a search that does
/// not stop (an unenforced budget, a lost violation) fails the test that
/// asserts its result instead of never returning.
fn guarded() -> Cancel {
    let cancel = Cancel::new();
    let watchdog = cancel.clone();
    std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_secs(60));
        watchdog.cancel(filament_exact::CancelCause::Deadline);
    });
    cancel
}

fn index() -> RequestIndex {
    RequestIndex::new(0)
}

fn integer(n: i128) -> Value {
    Value::Integer(fixture_integer_value(i128::from(n)))
}

fn copy_assignment(assignment: &[Value]) -> Vec<Value> {
    assignment
        .iter()
        .map(|value| {
            value
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("bounded fixture assignment")
        })
        .collect()
}

fn engines_with(max_cases: u64) -> Engines {
    let mut engines = Engines::default();
    engines
        .with(Engine::value_check_with_max_cases(NonZeroU64::new(max_cases).unwrap()).unwrap())
        .unwrap();
    engines
}

struct Ask {
    max_cases: Option<u64>,
    reported: Option<Vec<Value>>,
}

impl Ask {
    fn search() -> Self {
        Self {
            max_cases: None,
            reported: None,
        }
    }
}

fn run_in(
    engines: &Engines,
    package: &CheckedPackage,
    key: &OccurrenceKey,
    function: &str,
    ask: Ask,
) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
    let request = ValueTarget::select(package, function, key, fixture_bounds(), fixture_storage())
        .map(|target| ValueRequest {
            target: NativeValueTarget::new(target),
            max_cases: ask.max_cases.and_then(NonZeroU64::new),
            reported: ask.reported,
        });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&guarded());
    let record = analyze_items(
        engines,
        vec![value_item(
            index(),
            package,
            key,
            request,
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    (record, output_admission)
}

fn run(
    package: &CheckedPackage,
    key: &OccurrenceKey,
    function: &str,
    max_cases: Option<u64>,
) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
    run_in(
        &Engines::fsl().unwrap(),
        package,
        key,
        function,
        Ask {
            max_cases,
            reported: None,
        },
    )
}

fn terminal(record: &AnalyzeRecord) -> &TerminalValue {
    record
        .terminal()
        .unwrap_or_else(|| panic!("a terminal record, not {:?}", record.settlement))
        .value()
}

/// The item `record` writes over `package`.
fn item_of(
    record: AnalyzeRecord,
    package: &CheckedPackage,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> OutcomeItem {
    record
        .outcome_item(package, &TestRoot::new().exec(), output_owner)
        .expect("a terminal item")
        .expect("the counterexample is spelled")
}

/// The item's FR-331 result label, as the outcome writer renders it.
fn label(
    record: AnalyzeRecord,
    package: &CheckedPackage,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> String {
    let item = record
        .outcome_item(package, &TestRoot::new().exec(), output_owner)
        .expect("a terminal item")
        .expect("the counterexample is spelled");
    serde_json::to_value(&item).unwrap()["result"]
        .as_str()
        .unwrap()
        .to_owned()
}

fn named(model: &Json, assignment: &[Value]) -> Vars {
    model["variables"]
        .as_array()
        .unwrap()
        .iter()
        .zip(assignment)
        .map(|(v, value)| {
            let Value::Integer(n) = value else {
                panic!("an integer")
            };
            (
                v["name"].as_str().unwrap().to_owned(),
                n.fixture_to_string().parse().unwrap(),
            )
        })
        .collect()
}

fn candidate_of(model: &Json, candidate: &Json) -> Vec<Value> {
    model["variables"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| {
            integer(i128::from(
                candidate[v["name"].as_str().unwrap()].as_i64().unwrap(),
            ))
        })
        .collect()
}

/// The vector's registry default for `max_cases`.
fn registry_default(case: &Json) -> u64 {
    case["registry"][0]["bounds"]["max_cases"].as_u64().unwrap()
}

/// Where the vectors and FR-484 differ on the cause name of a zero divisor.
/// FR-484 says `cause` is "the catalogued reason the native evaluator
/// reports", which for a zero divisor is `division-by-zero` (TC-366 WA-08,
/// TC-348 UE-12); `quotient-outside-domain` is the cause of the distinct
/// `division_out_of_domain` refusal of a bounded consumer domain (FR-272,
/// TC-192 DIV-05). The arm carries the native reason; the vector's name is
/// recorded here, not matched.
const VECTOR_ZERO_DIVISOR_CAUSE: &str = "quotient-outside-domain";
const NATIVE_ZERO_DIVISOR_CAUSE: &str = "division-by-zero";

/// Compare one run against the vector's stated outcome: result, cause,
/// locus and counterexample.
fn assert_matches_vector(
    case: &Json,
    model: &Json,
    record: AnalyzeRecord,
    package: &CheckedPackage,
    claim_node: &filament_exact::NodeKey,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    let id = id_of(case);
    let expected = &case["outcome"]["results"][0];
    let result = expected["result"].as_str().unwrap();
    let mut undefined_reason = None;
    let mut stopped_record = None;
    let found = violations(model);
    match terminal(&record) {
        TerminalValue::Proved {
            basis,
            certification,
        } => {
            assert!(found.is_empty(), "{id}: the model has no violation");
            assert_eq!(case["method"], "enumeration", "{id}");
            assert_eq!(*basis, ProofBasis::Exhaustive, "{id}");
            assert_eq!(*certification, Certification::Uncertified, "{id}");
            assert!(expected.get("cause").is_none(), "{id}");
        }
        TerminalValue::Refuted => {
            let counterexample = record.value_check.as_ref().expect("a counterexample");
            let vars = named(model, counterexample.reproduced.assignment());
            assert!(found.contains(&vars), "{id}: {vars:?} violates the goal");
            let undefined = counterexample.reproduced.violation().undefined.as_ref();
            let model_undefined = eval(&model["goal"], &vars, &model["functions"]).is_none();
            assert_eq!(undefined.is_some(), model_undefined, "{id}");
            match expected.get("cause") {
                Some(cause) => {
                    assert_eq!(cause["type"], "undefined-evaluation", "{id}");
                    let at = undefined.expect("an undefined evaluation names its locus");
                    assert_eq!(cause["cause"], VECTOR_ZERO_DIVISOR_CAUSE, "{id}");
                    assert_eq!(
                        at.reason, NATIVE_ZERO_DIVISOR_CAUSE,
                        "{id}: the native cause"
                    );
                    // The locus is the innermost undefined subexpression, an
                    // `expression` occurrence of its own, never the claim.
                    assert_eq!(at.locus.origin().role().as_str(), "expression", "{id}");
                    assert_ne!(at.locus.node(), claim_node, "{id}: not the claim");
                    undefined_reason = Some(at.reason);
                }
                None => assert!(undefined.is_none(), "{id}: a false goal names no locus"),
            }
        }
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) => {
            let cause = &expected["cause"];
            assert_eq!(
                cause["setting"],
                ModelCheckLimit::ValueCheckMaxCases.setting(),
                "{id}"
            );
            assert_eq!(cause["value"], stop.bound.unwrap_or_default(), "{id}");
            assert_eq!(
                stop.setting,
                Some(ModelCheckLimit::ValueCheckMaxCases.setting()),
                "{id}"
            );
            stopped_record = Some(stop.as_ref().clone());
        }
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_)) => {
            assert_eq!(expected["result"], "inconclusive", "{id}");
        }
        other => panic!("{id}: the vector says {result}, the arm settled {other:?}"),
    }
    let item = serde_json::to_value(item_of(record, package, output_owner)).unwrap();
    assert_eq!(item["result"], result, "{id}: the result");
    if let Some(stop) = stopped_record {
        // FR-286 serializes every item stop as one common StopRecord.
        assert_eq!(item["cause"]["kind"], "stopped", "{id}: {item}");
        assert_eq!(
            item["cause"]["stop"],
            serde_json::to_value(stop.wire(|_| serde_json::Value::Null))
                .expect("StopRecordWire serializes"),
            "{id}: {item}"
        );
    }
    if let Some(reason) = undefined_reason {
        assert_eq!(
            item["cause"]["kind"], "undefined-evaluation",
            "{id}: {item}"
        );
        assert_eq!(item["cause"]["cause"], reason, "{id}");
    }
}

// ---- the vectors ----

/// Every supported value-validity vector is classified; the classes are
/// derived from the vectors, so a vector the FSpec adds is a new line here.
#[test]
fn every_supported_vector_is_decided_deviating_or_named_as_outside_this_arm() {
    let mut by_shape: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for case in supported() {
        by_shape
            .entry(format!("{:?}", shape(&case)))
            .or_default()
            .push(id_of(&case).to_owned());
    }
    let total: usize = by_shape.values().map(Vec::len).sum();
    assert_eq!(total, supported().len());
    // The shapes the other tests below decide.
    assert!(by_shape["Clause"].len() >= 9, "{by_shape:?}");
    assert!(by_shape["Scalar"].len() >= 5, "{by_shape:?}");
    assert_eq!(by_shape["CalleeAbsent"], ["VV-11"]);
    assert_eq!(by_shape["NonReturning"], ["VV-17"]);
    // The vectors of other providers carry no model: SMT, Kani, plugin,
    // timed-out and cancelled engines, the union case-clause and the
    // independence vector.
    assert!(
        by_shape["NoModel"].iter().all(|id| id != "VV-01"),
        "{by_shape:?}"
    );
}

#[trace("FSpec-TC-973", "FSpec-FR-484-AC-1")]
#[trace("FSpec-TC-973", "FSpec-FR-484-AC-2")]
#[trace("FSpec-TC-973", "FSpec-FR-484-AC-7")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-3")]
#[test]
fn the_clause_vectors_settle_as_the_vectors_state() {
    let cases: Vec<Json> = supported()
        .into_iter()
        .filter(|c| shape(c) == Shape::Clause)
        .collect();
    assert!(cases.len() >= 9);
    for case in cases {
        let id = id_of(&case);
        let model = &case["model"];
        let package = package_of(&declarations_of(model));
        let key = key_of(&package, "subject", &case["item"]["occurrence"]);
        assert_eq!(
            key.origin().role().as_str(),
            "claim",
            "{id}: the vector's own role"
        );
        let engines = engines_with(registry_default(&case));
        let item_limit = case["item"]["check_limit"].as_u64();
        let node = wire_of(&package, "subject");
        // Searched by the arm, unless the vector's point is a reported
        // candidate that is not itself a violation.
        let candidate = case.get("candidate").map(|c| candidate_of(model, c));
        let candidate_violates = candidate
            .as_ref()
            .is_none_or(|c| violations(model).contains(&named(model, c)));
        if candidate_violates {
            let (record, mut _record_output_owner) = run_in(
                &engines,
                &package,
                &key,
                "subject",
                Ask {
                    max_cases: item_limit,
                    reported: None,
                },
            );
            assert_matches_vector(
                &case,
                model,
                record,
                &package,
                &node,
                &mut _record_output_owner,
            );
        }
        // The vector's candidate reaches the arm as an engine's report, and
        // the native replay settles it.
        if let Some(candidate) = candidate {
            let (record, mut _record_output_owner) = run_in(
                &engines,
                &package,
                &key,
                "subject",
                Ask {
                    max_cases: item_limit,
                    reported: Some(copy_assignment(&candidate)),
                },
            );
            if candidate_violates {
                let found = record.value_check.as_ref().unwrap();
                assert_eq!(found.reproduced.assignment().len(), candidate.len(), "{id}");
                assert_eq!(
                    named(model, found.reproduced.assignment()),
                    named(model, &candidate),
                    "{id}: the replayed candidate"
                );
            } else {
                // FR-483-AC-3: the replay does not reproduce it.
                assert!(
                    matches!(
                        terminal(&record),
                        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                            DisagreementCause::Verdicts { .. }
                        ))
                    ),
                    "{id}: {:?}",
                    record.settlement
                );
                assert!(record.value_check.is_none(), "{id}");
            }
            assert_matches_vector(
                &case,
                model,
                record,
                &package,
                &node,
                &mut _record_output_owner,
            );
        }
    }
}

/// Scalar-operation vectors use the evaluator's occurrence trace to prove
/// assignments that reach the selected operator, including the target range
/// supplied by a direct narrowing conversion.
#[trace("FSpec-TC-973", "FSpec-FR-484-AC-4")]
#[trace("FSpec-TC-973", "FSpec-FR-484-AC-5")]
#[trace("FSpec-TC-973", "FSpec-FR-484-AC-6")]
#[trace("FSpec-TC-973", "FSpec-FR-484-AC-7")]
#[test]
fn scalar_operation_vectors_use_occurrence_reach_and_undefinedness() {
    let cases: Vec<Json> = supported()
        .into_iter()
        .filter(|c| shape(c) == Shape::Scalar)
        .collect();
    let ids: Vec<&str> = cases.iter().map(id_of).collect();
    assert_eq!(ids, ["VV-04", "VV-05", "VV-06", "VV-08", "VV-10", "VV-18"]);
    for case in cases {
        let id = id_of(&case);
        let model = &case["model"];
        let package = package_of(&declarations_of(model));
        let key = marked_scalar_key(&package, model);
        let (record, mut _record_output_owner) = run(&package, &key, "subject", None);
        match id {
            "VV-05" => {
                let found = record.value_check.as_ref().unwrap();
                let at = found.reproduced.violation().undefined.as_ref().unwrap();
                assert_eq!(at.locus, key, "the locus is the occurrence itself");
                assert_eq!(at.reason, NATIVE_ZERO_DIVISOR_CAUSE);
                // The vector's candidate (b = 0) replays to the same locus.
                let candidate = candidate_of(model, &case["candidate"]);
                let (replayed, mut _replayed_output_owner) = run_in(
                    &Engines::fsl().unwrap(),
                    &package,
                    &key,
                    "subject",
                    Ask {
                        max_cases: None,
                        reported: Some(candidate),
                    },
                );
                let again = replayed.value_check.as_ref().unwrap();
                assert_eq!(again.reproduced.violation(), found.reproduced.violation());
                assert_eq!(
                    label(replayed, &package, &mut _replayed_output_owner),
                    "refuted"
                );
            }
            "VV-04" | "VV-06" => {
                assert_eq!(case["outcome"]["results"][0]["result"], "proved");
            }
            "VV-08" => {
                let found = record.value_check.as_ref().unwrap();
                let at = found.reproduced.violation().undefined.as_ref().unwrap();
                assert_eq!(at.locus, key, "the undefined modulus is the occurrence");
                assert_eq!(at.reason, NATIVE_ZERO_DIVISOR_CAUSE);
                let candidate = candidate_of(model, &case["candidate"]);
                assert!(matches!(
                    candidate.as_slice(),
                    [Value::Integer(value)] if value.fixture_to_string() == "0"
                ));
                let (replayed, mut _replayed_output_owner) = run_in(
                    &Engines::fsl().unwrap(),
                    &package,
                    &key,
                    "subject",
                    Ask {
                        max_cases: None,
                        reported: Some(candidate),
                    },
                );
                let again = replayed.value_check.as_ref().unwrap();
                assert_eq!(again.reproduced.violation(), found.reproduced.violation());
                assert_eq!(
                    label(replayed, &package, &mut _replayed_output_owner),
                    "refuted"
                );
            }
            "VV-10" => {
                assert!(
                    matches!(
                        terminal(&record),
                        TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof)
                    ),
                    "no assignment reaches the occurrence, so the path premises are vacuous"
                );
            }
            "VV-18" => {
                assert_eq!(case["outcome"]["results"][0]["result"], "proved");
            }
            other => panic!("unexpected scalar vector {other}"),
        }
        let outcome = label(record, &package, &mut _record_output_owner);
        match id {
            "VV-05" | "VV-08" => assert_eq!(outcome, "refuted"),
            "VV-04" | "VV-06" => {
                assert_eq!(outcome, "proved", "{id}: reached occurrences are decided")
            }
            "VV-10" => assert_eq!(outcome, "inconclusive"),
            "VV-18" => assert_eq!(outcome, "proved", "the target narrow's bound is retained"),
            other => panic!("unexpected scalar vector {other}"),
        }
    }
}

// ---- the clause semantics ----

#[trace("FSpec-TC-973", "FSpec-FR-484-AC-3")]
#[test]
fn a_case_clause_enumerates_union_members_and_replays_the_payload() {
    let package = package_of(
        "union Shape { Empty, Circle(Int[0, 1]), Rect(Int[0, 1], Int[0, 1]) }\n\
         function subject using v(s: Shape): Boolean pure \
         { case s { Circle(r): r > 0; Rect(w, h): true; Empty: true; } }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (record, mut _record_output_owner) = run(&package, &key, "subject", None);
    assert!(matches!(terminal(&record), TerminalValue::Refuted));
    let counterexample = record.value_check.as_ref().unwrap();
    let Value::Union(union) = &counterexample.reproduced.assignment()[0] else {
        panic!("the counterexample must preserve the active union member")
    };
    assert_eq!(union.member().identifier(), "Circle");
    assert!(matches!(union.payload(), [Value::Integer(n)] if n.fixture_to_string() == "0"));
}

#[trace("FSpec-TC-973", "FSpec-FR-483-AC-4")]
#[test]
fn a_large_union_domain_stops_at_the_item_case_budget() {
    let package = package_of(
        "union Shape { Circle(Int[0, 100000]) }\n\
         function subject using v(s: Shape): Boolean pure \
         { case s { Circle(r): r >= 0; } }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (record, mut _record_output_owner) = run(&package, &key, "subject", Some(2));
    assert!(matches!(
        terminal(&record),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ValueCheckMaxCases.setting())
                && stop.bound == Some(2)
    ));
}

#[trace("FSpec-TC-973", "FSpec-FR-484-AC-9")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-4")]
#[test]
fn recursive_function_body_evaluations_consume_the_item_case_budget() {
    let package = package_of(
        "function subject using v(n: Int[0, 20]): Boolean pure decreases(n) \
         { if n = 0 then true else subject(n - 1) }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let target = ValueTarget::select(
        &package,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let node = target.parameters()[0].node();
    let only_deep_input = IntegerInterval::construct(
        fixture_integer_value(i128::from(20_i64)),
        fixture_integer_value(i128::from(20_i64)),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let target = target
        .bounded(node, &only_deep_input, fixture_bounds(), fixture_storage())
        .unwrap();
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&guarded());
    let record = analyze_items(
        &Engines::fsl().unwrap(),
        vec![value_item(
            index(),
            &package,
            &key,
            Ok(ValueRequest {
                target: NativeValueTarget::new(target),
                max_cases: NonZeroU64::new(5),
                reported: None,
            }),
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(matches!(
        terminal(&record),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::ValueCheckMaxCases.setting())
                && stop.bound == Some(5)
    ));
}

#[trace("FSpec-TC-973", "FSpec-FR-484-AC-7")]
#[test]
fn an_undefined_subexpression_is_located_at_its_own_occurrence() {
    let package = package_of(
        "function subject using v(a: Int[-1, 1], b: Int[-1, 1]): Boolean pure \
         { (a div b) = (a div b) }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (record, mut _record_output_owner) = run(&package, &key, "subject", None);
    assert!(matches!(terminal(&record), TerminalValue::Refuted));
    let found = record.value_check.as_ref().unwrap();
    let at = found.reproduced.violation().undefined.as_ref().unwrap();
    // The first operand of the comparison, the first `a div b` evaluated.
    let expected = Location::at(
        LocationOrigin::Body {
            function: "subject".to_owned(),
            index: 0,
        },
        &[0],
    );
    let package_location = package
        .checked()
        .occurrences()
        .resolve(&at.locus.node().clone(), at.locus.origin())
        .expect("the locus is an occurrence of the package");
    assert_eq!(package_location, &expected);
    assert_ne!(at.locus, key);
    assert_eq!(at.reason, NATIVE_ZERO_DIVISOR_CAUSE);
    // Capture the actual observed node before the record is consumed for spelling.
    let observed_node = format!(
        "node {:?}, occurrence {}/{}",
        at.locus.node(),
        at.locus.origin().role().as_str(),
        at.locus.origin().ordinal(),
    );
    // The assignment is the first violating one in enumeration order.
    let first = [integer(-1), integer(0)];
    assert_eq!(found.reproduced.assignment().len(), first.len());
    assert!(
        matches!(&found.reproduced.assignment()[1], Value::Integer(b) if b.fixture_to_string() == "0")
    );
    let written = serde_json::to_value(item_of(record, &package, &mut _record_output_owner))
        .expect("the item has a wire representation");
    assert_eq!(written["cause"]["kind"], "undefined-evaluation");
    assert_eq!(written["cause"]["cause"], NATIVE_ZERO_DIVISOR_CAUSE);
    assert_eq!(written["cause"]["where"], observed_node);
}

#[trace("FSpec-TC-973", "FSpec-FR-484-AC-7")]
#[test]
fn an_undefinedness_inside_a_callee_is_located_in_the_callees_body() {
    let package = package_of(
        "function inverse using v(n: Integer): Integer pure { 10 div n }\n\
         function subject using v(x: Int[-1, 1]): Boolean pure { inverse(x) >= 0 - 10 }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (record, mut _record_output_owner) = run(&package, &key, "subject", None);
    assert!(
        matches!(terminal(&record), TerminalValue::Refuted),
        "{:?}",
        record.settlement
    );
    let found = record.value_check.as_ref().unwrap();
    let at = found.reproduced.violation().undefined.as_ref().unwrap();
    let location = package
        .checked()
        .occurrences()
        .resolve(&at.locus.node().clone(), at.locus.origin())
        .unwrap();
    // The call site is not a second locus: the locus lies in the callee.
    assert!(
        matches!(&location.origin, LocationOrigin::Body { function, .. } if function == "inverse"),
        "{location:?}"
    );
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-2")]
#[test]
fn an_unsatisfiable_domain_is_inconclusive_with_the_value_check_vacuity_cause() {
    let package = package_of("function subject using v(x: Int[0, 3]): Boolean pure { x >= 0 }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let target = ValueTarget::select(
        &package,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let node = target.parameters()[0].node();
    let outside = IntegerInterval::construct(
        fixture_integer_value(i128::from(10_i64)),
        fixture_integer_value(i128::from(20_i64)),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let target = target
        .bounded(node, &outside, fixture_bounds(), fixture_storage())
        .unwrap();
    assert!(matches!(
        target.parameters()[0].domain(),
        ParameterDomain::Integers(None)
    ));
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&guarded());
    let record = analyze_items(
        &Engines::fsl().unwrap(),
        vec![value_item(
            index(),
            &package,
            &key,
            Ok(ValueRequest {
                target: NativeValueTarget::new(target),
                max_cases: None,
                reported: None,
            }),
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    // This is an inconclusive ValueValidity result, not a Kani proof with
    // zero SUCCESS checks.
    assert!(
        matches!(
            terminal(&record),
            TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof)
        ),
        "{:?}",
        record.settlement
    );
    let item = serde_json::to_value(item_of(record, &package, &mut output_admission)).unwrap();
    assert_eq!(item["result"], "inconclusive", "{item}");
    assert_eq!(item["category"], "inconclusive", "{item}");
    assert_eq!(item["cause"]["kind"], "kani-vacuous-proof", "{item}");
}

/// FR-255-AC-47: a direct `evaluate` runs under the published default case
/// budget (`DEFAULT_MAX_CASES`, `value_check.max_cases`'s default), not an
/// unbounded one; a budget of no cases reports `CaseLimit` without
/// evaluating, and one case admits the single body evaluation.
#[trace("FR-255-AC-47")]
#[test]
fn a_value_evaluation_over_its_case_budget_reports_the_case_limit() {
    let package = package_of("function subject using v(x: Int[0, 3]): Boolean pure { x >= 0 }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let target = ValueTarget::select(
        &package,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let at = [integer(1)];
    let cancel = Cancel::new();
    assert_eq!(fsl_replay::value_check::DEFAULT_MAX_CASES, 1_048_576);
    assert!(matches!(
        target
            .evaluate(&at, &mut TestRoot::with_cancel(&cancel).exec())
            .unwrap(),
        ValueCheckVerdict::Holds
    ));
    assert!(matches!(
        target
            .evaluate_with_case_budget(&at, &mut TestRoot::with_cancel(&cancel).exec(), 0)
            .unwrap(),
        (ValueCheckVerdict::CaseLimit, 0)
    ));
    assert!(matches!(
        target
            .evaluate_with_case_budget(&at, &mut TestRoot::with_cancel(&cancel).exec(), 1)
            .unwrap(),
        (ValueCheckVerdict::Holds, 1)
    ));
}

/// The mutation kills at the replay: a replay compares the violation it
/// reproduces with the one it was asked to confirm.
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-3")]
#[test]
fn a_replay_confirms_the_violation_it_was_asked_about_and_no_other() {
    let package = package_of(
        "function subject using v(a: Int[-1, 1], b: Int[-1, 1]): Boolean pure \
         { (a div b) = (a div b) }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let target = ValueTarget::select(
        &package,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let at = [integer(1), integer(0)];
    let ValueCheckVerdict::Violated(actual) =
        target.evaluate(&at, &mut TestRoot::new().exec()).unwrap()
    else {
        panic!("undefined at b = 0")
    };
    assert!(target
        .replay(&at, &actual, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_some());
    // A false goal is not the undefined one the candidate claimed.
    let claimed_false = Violation { undefined: None };
    assert!(target
        .replay(&at, &claimed_false, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_none());
    // A different locus or reason is not the same violation.
    let mut elsewhere = actual.clone();
    elsewhere.undefined.as_mut().unwrap().reason = "none-value";
    assert!(target
        .replay(&at, &elsewhere, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_none());
    let mut other_locus = actual.clone();
    other_locus.undefined.as_mut().unwrap().locus = key.clone();
    assert!(target
        .replay(&at, &other_locus, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_none());
    // Where the goal holds, no violation is reproduced.
    let fine = [integer(1), integer(1)];
    assert_eq!(
        target.evaluate(&fine, &mut TestRoot::new().exec()).unwrap(),
        ValueCheckVerdict::Holds
    );
    assert!(target
        .replay(&fine, &actual, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_none());
    // A false goal replays only as a false goal.
    let false_goal = package_of("function subject using v(x: Int[0, 3]): Boolean pure { x < 3 }");
    let key = key_of(
        &false_goal,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let target = ValueTarget::select(
        &false_goal,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let three = [integer(3)];
    assert!(target
        .replay(&three, &claimed_false, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_some());
    assert!(target
        .replay(&three, &actual, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_none());
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-5")]
#[test]
fn a_claim_that_selects_no_form_is_declined_without_a_check() {
    let package = package_of(
        "function f using v(x: Int[0, 3]): Int[0, 4] pure { x + 1 }\n\
         function a using v(x: Int[0, 3]): Boolean pure { x >= 0 }\n\
         function b using v(x: Int[0, 3]): Boolean pure { x >= 1 }",
    );
    let none = OccurrenceKey::new(
        crate::fixture_ids::node_key([7]),
        fixture_origin("claim", 0),
    );
    assert!(matches!(
        ValueTarget::select(&package, "f", &none, fixture_bounds(), fixture_storage()),
        Err(ValueCheckSelection::NoForm)
    ));
    // A non-Boolean function is not a clause, by either role.
    for role in ["declaration", "claim"] {
        let key = OccurrenceKey::new(wire_of(&package, "f"), fixture_origin(role, 0));
        assert!(matches!(
            ValueTarget::select(&package, "f", &key, fixture_bounds(), fixture_storage()),
            Err(ValueCheckSelection::NoForm)
        ));
    }
    // A node the package does not hold has no family, so FR-507 refuses it
    // before the arm; the clause of `a` is a `value` claim that selects no
    // form of the function `b`.
    let clause_of_a = OccurrenceKey::new(wire_of(&package, "a"), fixture_origin("claim", 0));
    assert!(matches!(
        ValueTarget::select(
            &package,
            "b",
            &clause_of_a,
            fixture_bounds(),
            fixture_storage()
        ),
        Err(ValueCheckSelection::NoForm)
    ));
    let (record, mut _record_output_owner) = run(&package, &clause_of_a, "b", None);
    let TerminalValue::Declined { cause, .. } = terminal(&record) else {
        panic!("declined, not {:?}", record.settlement)
    };
    assert_eq!(cause.as_str(), "invalid-input");
    assert_eq!(
        label(record, &package, &mut _record_output_owner),
        "declined"
    );
}

// ---- the budget ----

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-4")]
#[test]
fn the_item_limit_replaces_the_descriptor_default_and_the_descriptor_default_applies() {
    let package = package_of("function subject using v(x: Int[0, 255]): Boolean pure { x >= 0 }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let limit = |record: &AnalyzeRecord| match terminal(record) {
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) => {
            assert_eq!(
                stop.setting,
                Some(ModelCheckLimit::ValueCheckMaxCases.setting())
            );
            stop.bound
        }
        TerminalValue::Proved { .. } => None,
        other => panic!("{other:?}"),
    };
    // The descriptor publishes 50: no item limit stops at 50.
    let engines = engines_with(50);
    let (by_default, mut _by_default_output_owner) =
        run_in(&engines, &package, &key, "subject", Ask::search());
    assert_eq!(limit(&by_default), Some(50));
    // The item's 100 replaces the default of 50, and replaces a default of
    // 10,000 the other way: distinct values on both sides.
    let (item, mut _item_output_owner) = run_in(
        &engines,
        &package,
        &key,
        "subject",
        Ask {
            max_cases: Some(100),
            reported: None,
        },
    );
    assert_eq!(limit(&item), Some(100));
    let large = engines_with(10_000);
    let (small_item, mut _small_item_output_owner) = run_in(
        &large,
        &package,
        &key,
        "subject",
        Ask {
            max_cases: Some(30),
            reported: None,
        },
    );
    assert_eq!(limit(&small_item), Some(30));
    // Each of 256 assignments and its function-body evaluation consumes one
    // case; the exact budget finishes and one short does not.
    let (exact, mut _exact_output_owner) = run(&package, &key, "subject", Some(512));
    assert_eq!(limit(&exact), None);
    let (short, mut _short_output_owner) = run(&package, &key, "subject", Some(511));
    assert_eq!(limit(&short), Some(511));
    // The production default is the descriptor's own.
    let production = Engines::fsl().unwrap();
    let descriptor = production
        .registrations()
        .find(|d| d.id().as_str() == manifest::BACKEND_ID)
        .expect("the arm is registered");
    assert_eq!(descriptor.max_cases(), Some(manifest::DEFAULT_MAX_CASES));
}

/// The domain is enumerated one value at a time: an item with a budget no
/// machine could hold in memory over a domain no machine could enumerate
/// starts, and stops at its first violation or its small real limit.
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-4")]
#[test]
fn a_huge_domain_and_a_huge_budget_are_enumerated_lazily() {
    let package = package_of(
        "function wide using v(x: Int[0, 1000000000000000000000000000000], \
         y: Int[0, 1000000000000000000000000000000]): Boolean pure { x + y >= 0 }\n\
         function breaks using v(x: Int[0, 1000000000000000000000000000000]): Boolean pure \
         { x < 5 }",
    );
    let wide = key_of(
        &package,
        "wide",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (stopped, mut _stopped_output_owner) = run(&package, &wide, "wide", Some(1_000));
    assert!(matches!(
        terminal(&stopped),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.bound == Some(1_000)
    ));
    let breaks = key_of(
        &package,
        "breaks",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let cancel = guarded();
    let request = ValueTarget::select(
        &package,
        "breaks",
        &breaks,
        fixture_bounds(),
        fixture_storage(),
    )
    .map(|target| ValueRequest {
        target: NativeValueTarget::new(target),
        max_cases: NonZeroU64::new(u64::MAX),
        reported: None,
    });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&cancel);
    let huge = analyze_items(
        &Engines::fsl().unwrap(),
        vec![value_item(
            index(),
            &package,
            &breaks,
            request,
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(
        matches!(terminal(&huge), TerminalValue::Refuted),
        "{:?}",
        huge.settlement
    );
    let found = huge.value_check.as_ref().unwrap();
    assert!(
        matches!(&found.reproduced.assignment()[0], Value::Integer(x) if x.fixture_to_string() == "5")
    );
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-4")]
#[test]
fn a_cancelled_run_is_incomplete_cancelled_and_evaluates_nothing() {
    let package = package_of("function subject using v(x: Int[0, 255]): Boolean pure { x >= 0 }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_deadline();
    let cancel = fixture.bounds().cancel();
    let request = ValueTarget::select(
        &package,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .map(|target| ValueRequest {
        target: NativeValueTarget::new(target),
        max_cases: None,
        reported: None,
    });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(cancel);
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![value_item(
            index(),
            &package,
            &key,
            request,
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    assert!(matches!(
        terminal(&records[0]),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

// ---- negotiation and registration ----

#[trace("FSpec-TC-973", "FSpec-FR-484-AC-8")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-6")]
#[test]
fn an_unbounded_integer_parameter_needs_a_bound_and_a_bound_makes_it_bounded() {
    let package = package_of("function subject using v(n: Integer): Boolean pure { n + 1 > n }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (record, mut _record_output_owner) = run(&package, &key, "subject", None);
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement else {
        panic!("a disposition, not {:?}", record.settlement)
    };
    assert_eq!(disposed.kind, DispositionKind::Unsupported);
    let target = ValueTarget::select(
        &package,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let node = target.parameters()[0].node();
    let bound = IntegerInterval::construct(
        fixture_integer_value(i128::from(-3_i64)),
        fixture_integer_value(i128::from(3_i64)),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let target = target
        .bounded(node, &bound, fixture_bounds(), fixture_storage())
        .unwrap();
    assert!(matches!(
        target.parameters()[0].domain(),
        ParameterDomain::Integers(Some(_))
    ));
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&guarded());
    let record = analyze_items(
        &Engines::fsl().unwrap(),
        vec![value_item(
            index(),
            &package,
            &key,
            Ok(ValueRequest {
                target: NativeValueTarget::new(target),
                max_cases: None,
                reported: None,
            }),
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(matches!(
        terminal(&record),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            ..
        }
    ));
}

#[test]
fn a_parameter_the_arm_does_not_enumerate_is_unsupported_not_proved() {
    let package = package_of("function subject using v(t: String): Boolean pure { t = t }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (record, mut _record_output_owner) = run(&package, &key, "subject", None);
    assert!(
        matches!(terminal(&record), TerminalValue::Unsupported(_)),
        "{:?}",
        record.settlement
    );
    assert_eq!(
        label(record, &package, &mut _record_output_owner),
        "unsupported"
    );
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-7")]
#[test]
fn the_production_registry_holds_the_arm_and_an_absent_provider_is_refused() {
    let engines = Engines::fsl().unwrap();
    let descriptor = engines
        .registrations()
        .find(|d| d.id().as_str() == manifest::BACKEND_ID)
        .expect("a ValueValidity candidate is registered");
    let pairs: Vec<_> = descriptor.advertises().collect();
    assert_eq!(pairs, [(Capability::ValueValidity, Mode::Bounded)]);
    // No provider linked: the item names a candidate the set does not hold.
    let package = package_of("function subject using v(x: Int[0, 3]): Boolean pure { x >= 0 }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let request = ValueTarget::select(
        &package,
        "subject",
        &key,
        fixture_bounds(),
        fixture_storage(),
    )
    .map(|target| ValueRequest {
        target: NativeValueTarget::new(target),
        max_cases: None,
        reported: None,
    });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::new();
    let records = analyze_items(
        &Engines::default(),
        vec![value_item(
            index(),
            &package,
            &key,
            request,
            crate::route::value_limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &records[0].settlement
    else {
        panic!("a disposition")
    };
    assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
}

/// The vectors' `descriptor_cases`: a descriptor that advertises
/// `value-validity` or `operation-contract` is admitted only with a positive
/// `max_cases` count.
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-4")]
#[test]
fn a_check_arm_descriptor_needs_a_positive_max_cases_default() {
    use fsl_route::{
        descriptor_from_manifest_with_max_cases, Candidate, ManifestMembers, MaxCasesMember,
        ProviderOrigin,
    };
    let member = |bounds: &Json| match bounds {
        Json::Null => MaxCasesMember::Absent,
        Json::Object(o) => match o.get("max_cases") {
            None => MaxCasesMember::Absent,
            Some(n) => n
                .as_u64()
                .map_or(MaxCasesMember::NotACount, MaxCasesMember::Count),
        },
        _ => MaxCasesMember::NotACount,
    };
    let cases = descriptor_cases();
    assert!(cases.len() >= 5);
    for kind in ["value-validity", "operation-contract"] {
        for entry in &cases {
            let admitted = descriptor_from_manifest_with_max_cases(
                Candidate::new(fsl_foundation::BackendId::new("arm")),
                ProviderOrigin::Linked,
                fsl_route::ProviderParty::FirstParty,
                [(Some(kind), Some("bounded"))],
                ManifestMembers {
                    domains: Some(&["integer"]),
                    ..ManifestMembers::default()
                },
                member(&entry["bounds"]),
            );
            assert_eq!(
                admitted.is_ok(),
                entry["valid"] == true,
                "{kind}: {}",
                entry["name"]
            );
            if let Ok(descriptor) = admitted {
                assert_eq!(
                    descriptor.max_cases().map(NonZeroU64::get),
                    entry["bounds"]["max_cases"].as_u64()
                );
            }
        }
    }
    // A backend of another kind is not asked for one.
    assert!(descriptor_from_manifest_with_max_cases(
        Candidate::new(fsl_foundation::BackendId::new("other")),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Some("refinement"), Some("bounded"))],
        ManifestMembers {
            domains: Some(&["integer"]),
            ..ManifestMembers::default()
        },
        MaxCasesMember::Absent,
    )
    .map_or_else(|e| format!("{e:?}"), |_| String::new())
    .is_empty());
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-6")]
#[test]
fn negotiated_refusals_run_no_arm() {
    use fsl_route::routing::RouteDisposition;
    let package = package_of("function subject using v(x: Int[0, 3]): Boolean pure { x >= 0 }");
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    for (disposition, kind) in [
        (
            RouteDisposition::RequiresBound,
            DispositionKind::RequiresBound,
        ),
        (RouteDisposition::Unsupported, DispositionKind::Unsupported),
        (
            RouteDisposition::InvalidRequest,
            DispositionKind::InvalidRequest,
        ),
    ] {
        let request = ValueTarget::select(
            &package,
            "subject",
            &key,
            fixture_bounds(),
            fixture_storage(),
        )
        .map(|target| ValueRequest {
            target: NativeValueTarget::new(target),
            max_cases: None,
            reported: None,
        });
        let item: AnalyzeItem<'_> = value_item(
            index(),
            &package,
            &key,
            request,
            crate::route::value_limits(),
        )
        .disposed(disposition, None);
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = TestRoot::with_cancel(&guarded());
        let records = analyze_items(
            &Engines::fsl().unwrap(),
            vec![item],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output");
        let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &records[0].settlement
        else {
            panic!()
        };
        assert_eq!(disposed.kind, kind);
    }
}

/// TC-1284 / FSpec TC-192 DIV-07: Contract Codegen settles the missing-bound
/// request as `requires-bound`; routing gives it no target, and the analyzer
/// records the disposition without running a value-check arm.
// QSL-4021 W: Codegen differential is held until QSL-4148 restores the aligned Y edge.
#[cfg(any())]
#[trace("TC-1284", "FR-495-AC-7", "FSpec-TC-192")]
#[test]
fn missing_division_bound_is_negotiated_and_skips_value_evaluation() {
    use filament_contract_codegen::{
        negotiate_item, BackendDescriptor, BackendProfile, Candidate, Candidates, CapabilityKind,
        ExtentClassification, ExtentDomain, ItemRequirements, Mode as CodegenMode,
        ProviderOrigin as CodegenProviderOrigin, RequestItem, RequestedKind,
        RouteDisposition as CodegenDisposition,
    };
    use fsl_foundation::bound::DomainKind;
    use fsl_route::routing::RouteDisposition;
    use fsl_route::{
        BackendDescriptor as FslBackendDescriptor, Candidate as FslCandidate, Mode, ProviderOrigin,
        Registry,
    };
    use std::collections::BTreeSet;

    let backend = "kani";
    let (package, _) = package_with_source_mode(
        "function q using v(a: Integer, b: Integer): Integer pure \
         { if b != 0 then a div b else 0 }",
        CheckMode::Linked,
    );
    let descriptor = FslBackendDescriptor::new(
        FslCandidate::new(fsl_foundation::BackendId::new(backend)),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(
            filament_checked::model::capability::Capability::ValueValidity,
            Mode::Bounded,
        )],
        Some(BTreeSet::from([DomainKind::Integer])),
        None,
    )
    .expect("the bounded integer backend registers");
    let mut registry = Registry::new();
    registry
        .register(descriptor)
        .expect("one backend registration");
    let items = fsl_route::request::items_from_requirements(
        package.graph().requirements(),
        &registry,
        None,
    );
    let division = items
        .iter()
        .find(|item| {
            item.unbounded().len() == 2
                && item
                    .unbounded()
                    .iter()
                    .all(|(_, kind)| *kind == DomainKind::Integer)
        })
        .expect("the division requirement carries both Integer parameter domains");
    assert_eq!(
        division.kind(),
        filament_checked::model::capability::Capability::ValueValidity
    );
    assert_eq!(
        division.extent(),
        fsl_route::request::ExtentClassification::Unbounded {
            finite_bound_available: true
        }
    );
    let fsl_route::CandidateOutcome::Candidates(candidates) = division.candidates() else {
        panic!("the request builder computes the bounded candidate set");
    };
    let [candidate] = candidates.candidates() else {
        panic!("one bounded candidate: {candidates:?}");
    };
    let request = RequestItem {
        kind: RequestedKind::Known(CapabilityKind::ValueValidity),
        extent: Some(ExtentClassification {
            extent: CodegenMode::Unbounded,
            finite_bound_available: true,
            domains: division
                .unbounded()
                .iter()
                .map(|(domain, kind)| ExtentDomain {
                    domain: domain.clone(),
                    kind: *kind,
                })
                .collect(),
            bounds: Vec::new(),
        }),
        named_backend: None,
        candidates: Candidates::Set(vec![Candidate {
            identity: candidate.id().to_string(),
        }]),
        kani_form: None,
        requirements: ItemRequirements::default(),
    };
    let manifest = [BackendDescriptor {
        identity: backend.to_owned(),
        advertised: vec![(CapabilityKind::ValueValidity, CodegenMode::Bounded)],
        origin: CodegenProviderOrigin::Linked,
        domains: Some([DomainKind::Integer].into_iter().collect()),
        bounds: None,
        profile: BackendProfile::default(),
    }];

    let settled = negotiate_item(&manifest, &request).expect("one candidate settles the item");
    assert_eq!(
        serde_json::to_value(&settled).expect("the disposition serializes")["disposition"],
        "requires-bound"
    );
    let disposition = match settled {
        CodegenDisposition::RequiresBound { .. } => RouteDisposition::RequiresBound,
        other => panic!("the missing-bound request settles requires-bound, got {other:?}"),
    };
    assert_eq!(
        fsl_route::routing::route(std::slice::from_ref(&disposition)),
        [None]
    );

    let occurrence = division.occurrence().clone();
    let target = ValueTarget::select(
        &package,
        "q",
        &occurrence,
        fixture_bounds(),
        fixture_storage(),
    );
    let request = target.map(|target| ValueRequest {
        target: NativeValueTarget::new(target),
        max_cases: None,
        reported: None,
    });
    let item: AnalyzeItem<'_> = value_item(
        index(),
        &package,
        &occurrence,
        request,
        crate::route::value_limits(),
    )
    .disposed(disposition, None);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&guarded());
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![item],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &records[0].settlement
    else {
        panic!("a requires-bound disposition is settled without evaluating a value arm");
    };
    assert_eq!(disposed.kind, DispositionKind::RequiresBound);
}

/// The arm names an undefined subexpression by the `expression` occurrence
/// the package locates at the evaluator's location. Two occurrences of one
/// location would make that a guess, so the arm refuses to guess
/// (`locus_of`); here, over packages that nest calls, guards and repeated
/// applications, no location holds two non-parameter `expression`
/// occurrences, so every undefined subexpression has exactly one locus.
#[test]
fn a_location_holds_one_candidate_expression_occurrence() {
    let packages = [
        package_of(
            "function inverse using v(n: Integer): Integer pure { 10 div n }\n\
             function subject using v(x: Int[-1, 1]): Boolean pure { inverse(x) >= 0 - 10 }",
        ),
        package_of(
            "function subject using v(a: Int[-2, 2], b: Int[-2, 2]): Integer pure \
             { (if b != 0 then a div b else a) + a div b }",
        ),
        package_of(
            "function subject using v(a: Int[-2, 2], b: Int[-2, 2]): Boolean pure \
             { b != 0 and a div b > 0 }",
        ),
    ];
    for package in &packages {
        let graph = package.checker_record();
        let mut seen: HashMap<String, (String, u64)> = HashMap::new();
        for (node, origin, location) in graph
            .occurrences(fixture_bounds(), fixture_storage())
            .expect("bounded occurrences")
        {
            if origin.role().as_str() != "expression" {
                continue;
            }
            if graph
                .semantic_graph()
                .node(node.clone())
                .unwrap()
                .node_tag()
                == NodeTag::Value
            {
                continue;
            }
            let at = format!("{:?}{:?}", location.origin, location.path());
            let here = (format!("{node:?}"), origin.ordinal());
            if let Some(other) = seen.insert(at.clone(), here.clone()) {
                panic!("{at} holds {other:?} and {here:?}");
            }
        }
        assert!(!seen.is_empty());
    }
}

/// A reported candidate that is no assignment of the claim's parameters
/// (wrong arity, wrong type, outside the declared domain) is not a violation
/// the native replay can reproduce: `inconclusive` `replay-parity` with no
/// counterexample, never a failure of the item.
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-3")]
#[test]
fn a_reported_candidate_outside_the_domain_is_replay_parity_not_a_failure() {
    let package = package_of(
        "function subject using v(x: Int[0, 255], flag: Boolean): Boolean pure { x >= 0 }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let candidates = [
        vec![integer(3)],
        vec![integer(3), Value::Boolean(true), integer(1)],
        vec![integer(999), Value::Boolean(true)],
        vec![integer(-1), Value::Boolean(false)],
        vec![Value::Boolean(true), integer(3)],
    ];
    for candidate in candidates {
        let (record, mut _record_output_owner) = run_in(
            &Engines::fsl().unwrap(),
            &package,
            &key,
            "subject",
            Ask {
                max_cases: None,
                reported: Some(copy_assignment(&candidate)),
            },
        );
        assert!(
            matches!(
                terminal(&record),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ),
            "{candidate:?}: {:?}",
            record.settlement
        );
        assert!(record.value_check.is_none());
    }
}

// ---- the mathematical-integer division obligation (FSpec TC-192 DIV-14) ----

/// The Boolean value-validity claim that exercises integer division.
/// Kernel numbers have no public operator occurrence, so the check arm is
/// selected at the function's claim while replay still locates division in
/// the body expression.
fn division_claim_key(package: &CheckedPackage) -> OccurrenceKey {
    key_of(
        package,
        "q",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    )
}

/// The FSL half of FR-495-AC-5 for FSpec TC-192 DIV-14: a counterexample an
/// unbounded SMT backend reports over mathematical `Integer` parameters
/// replays through the complete-V1 executor to the violation, at its own
/// integers (never narrowed to an `Int[..]`). The provider's `proved` and
/// `refuted` verdicts and the cross-check warning are the provider's and
/// are not asserted here.
#[trace("TC-1284", "FR-495-AC-5")]
#[test]
fn a_mathematical_integer_division_counterexample_replays_to_the_violation() {
    // The mutated divisor domain: nothing excludes b = 0.
    // Kernel mode leaves the nonzero obligation for runtime, as this test
    // exercises the complete-V1 executor on that counterexample. Linked
    // refusal for the same divisor is covered by FR-495-AC-3.
    let violated = package_of_mode(
        "function q using v(a: Integer, b: Integer): Boolean pure { (a div b) = (a div b) }",
        CheckMode::Kernel,
    );
    let key = division_claim_key(&violated);
    let key_of_violated = key.clone();
    let target =
        ValueTarget::select(&violated, "q", &key, fixture_bounds(), fixture_storage()).unwrap();
    assert!(target
        .parameters()
        .iter()
        .all(|p| matches!(p.domain(), ParameterDomain::Unbounded)));
    let at = [integer(1_i128 << 100), integer(0)];
    assert!(target.admits(&at), "an Integer counterexample is admitted");
    let ValueCheckVerdict::Violated(found) =
        target.evaluate(&at, &mut TestRoot::new().exec()).unwrap()
    else {
        panic!("a / 0 is undefined")
    };
    let undefined = found.undefined.as_ref().expect("undefined, not false");
    assert_ne!(undefined.locus, key, "the violation is below the claim");
    assert_eq!(undefined.locus.origin().role().as_str(), "expression");
    let location = violated
        .checked()
        .occurrences()
        .resolve(undefined.locus.node(), undefined.locus.origin())
        .expect("the division occurrence resolves in the checked body");
    assert_eq!(
        location.path(),
        [0],
        "the division is the left claim operand"
    );
    assert_eq!(undefined.reason, NATIVE_ZERO_DIVISOR_CAUSE);
    let reproduced = target
        .replay(&at, &found, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .expect("the counterexample replays");
    assert_eq!(format!("{:?}", reproduced.assignment()), format!("{at:?}"));
    // Refusal controls: a defined assignment, the wrong violation and an
    // assignment of the wrong type reproduce nothing.
    let defined = [integer(7), integer(2)];
    assert_eq!(
        target
            .evaluate(&defined, &mut TestRoot::new().exec())
            .unwrap(),
        ValueCheckVerdict::Holds
    );
    assert!(target
        .replay(&defined, &found, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_none());
    let claimed_false = Violation { undefined: None };
    assert!(target
        .replay(&at, &claimed_false, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .is_none());
    assert!(!target.admits(&[Value::Boolean(true), integer(0)]));

    // The holding obligation: the guard keeps the divisor nonzero, so no
    // assignment, the zero divisor included, violates it.
    let holding = package_of_mode(
        "function q using v(a: Integer, b: Integer): Boolean pure \
         { if b != 0 then (a div b) = (a div b) else true }",
        CheckMode::Kernel,
    );
    let key = division_claim_key(&holding);
    let target =
        ValueTarget::select(&holding, "q", &key, fixture_bounds(), fixture_storage()).unwrap();
    for at in [
        [integer(7), integer(2)],
        [integer(7), integer(0)],
        [integer(-7), integer(-3)],
    ] {
        let verdict = target.evaluate(&at, &mut TestRoot::new().exec()).unwrap();
        assert!(
            matches!(
                verdict,
                ValueCheckVerdict::Holds | ValueCheckVerdict::NotDecisive
            ),
            "{at:?}: {verdict:?}"
        );
    }
    assert!(target
        .replay(
            &[integer(7), integer(0)],
            &found,
            &mut TestRoot::new().exec()
        )
        .unwrap()
        .unwrap()
        .is_none());

    // Item level, the bounded arm owns no unbounded item (FR-495-AC-7, FSpec
    // FR-147-AC-3): a reported candidate, the counterexample included, settles
    // `unsupported`/`unbounded-extent` before any replay, never `refuted`, and
    // the Integer parameters are not narrowed to search or replay them. The
    // replay of a provider's counterexample is the executor call above.
    let reported = |candidate: Vec<Value>| {
        run_in(
            &Engines::fsl().unwrap(),
            &violated,
            &key_of_violated,
            "q",
            Ask {
                max_cases: None,
                reported: Some(candidate),
            },
        )
    };
    for candidate in [copy_assignment(&at), vec![integer(7), integer(2)]] {
        let (record, mut _record_output_owner) = reported(copy_assignment(&candidate));
        let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement
        else {
            panic!("{candidate:?}: a disposition, not {:?}", record.settlement)
        };
        assert_eq!(disposed.kind, DispositionKind::Unsupported, "{candidate:?}");
        assert!(
            record.value_check.is_none(),
            "{candidate:?}: nothing replayed"
        );
    }

    // With only the bounded arm in the lock the obligation is never settled
    // `proved` or `refuted`.
    let (record, mut _record_output_owner) = run(&violated, &key, "q", None);
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement else {
        panic!("a disposition, not {:?}", record.settlement)
    };
    assert_eq!(disposed.kind, DispositionKind::Unsupported);
    assert!(record.terminal().is_none(), "no proved or refuted verdict");
}

// ---- the external provider arm (FR-281 "External provider arm") ----
//
// Every provider below is a deterministic test double that returns a fixed
// verdict. It exercises FSL's arm; it is not a cvc5 or Z3 run, so none of
// these tests carries FSpec FR-147-AC-7, FR-147-AC-8 or TC-266, and none
// stands in for the DIV-14 cross-check.

/// A provider that reports `verdict` and counts its calls.
#[derive(Debug)]
struct Fake {
    verdict: ProviderVerdict,
    calls: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}

impl ExternalProvider for Fake {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            let verdict = {
                self.calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                copy_verdict(&self.verdict)
            };
            answers(
                request,
                (0..request.items().len()).map(|_| copy_verdict(&verdict)),
            )
        })
    }
}

const SMT: &str = "fsl.test-smt";

fn smt_descriptor(mode: Mode) -> fsl_route::BackendDescriptor {
    smt_descriptor_of(
        mode,
        fsl_route::ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        None,
    )
}

fn smt_descriptor_of(
    mode: Mode,
    origin: fsl_route::ProviderOrigin,
    party: fsl_route::ProviderParty,
    max_cases: Option<u64>,
) -> fsl_route::BackendDescriptor {
    let members = fsl_route::ManifestMembers {
        domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
        fairness_kinds: None,
        evidence_kinds: None,
        memory_models: None,
        reductions: None,
    };
    let advertised = [(
        Some(capability_wire(Capability::ValueValidity)),
        Some(mode.to_wire()),
    )];
    let candidate = fsl_route::Candidate::new(fsl_foundation::BackendId::new(SMT));
    match max_cases {
        None => fsl_route::descriptor_from_manifest(candidate, origin, party, advertised, members),
        Some(count) => fsl_route::descriptor_from_manifest_with_max_cases(
            candidate,
            origin,
            party,
            advertised,
            members,
            fsl_route::MaxCasesMember::Count(count),
        ),
    }
    .expect("a well-formed descriptor")
}

fn fake(verdict: ProviderVerdict) -> (Fake, std::sync::Arc<std::sync::atomic::AtomicUsize>) {
    let calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let fake = Fake {
        verdict,
        calls: calls.clone(),
    };
    (fake, calls)
}

/// The arm's engines with the provider registered beside it.
fn engines_with_provider(
    verdict: ProviderVerdict,
) -> (Engines, std::sync::Arc<std::sync::atomic::AtomicUsize>) {
    engines_under(verdict, smt_descriptor(Mode::Unbounded))
}

fn engines_under(
    verdict: ProviderVerdict,
    descriptor: fsl_route::BackendDescriptor,
) -> (Engines, std::sync::Arc<std::sync::atomic::AtomicUsize>) {
    let (provider, calls) = fake(verdict);
    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::external(
                descriptor,
                fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
                Box::new(provider),
            )
            .unwrap(),
        )
        .unwrap();
    (engines, calls)
}

fn provider_run(
    engines: &Engines,
    package: &CheckedPackage,
    key: &OccurrenceKey,
) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
    let target = ValueTarget::select(package, "q", key, fixture_bounds(), fixture_storage());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&guarded());
    let record = analyze_items(
        engines,
        vec![provider_item(
            index(),
            &fsl_foundation::BackendId::new(SMT),
            fsl_analyze::provider::ProviderItemInput {
                package,
                packages: &fsl_semantics::model::intake::ModelPackageInput::default(),
                claim: key,
                routed: fsl_analyze::provider::routed_item(
                    package,
                    engines.registrations(),
                    index(),
                    key,
                    Some(&fsl_foundation::BackendId::new(SMT)),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("bounded routing"),
                value: crate::route::value_limits(),
                emit: fsl_package::EmitLimits::new(u64::MAX),
                read: fsl_package::V2ReadLimits::bounded(0),
                selection: target,
            },
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    (record, output_admission)
}

/// FSpec FR-331-AC-33: a provider item whose checked package does not emit
/// under the run's `emit.output_bytes` settles `unsupported`
/// `unsupported-requested-capability` naming the kind, the backend and that
/// the package is not emitted, and the provider is never called.
#[trace("FSpec-TC-220", "FSpec-FR-331-AC-33")]
#[test]
fn a_provider_item_over_a_package_that_does_not_emit_settles_unsupported() {
    let package = package_of(GUARDED);
    let key = division_claim_key(&package);
    let (engines, calls) = engines_with_provider(ProviderVerdict::Proved);
    let backend = fsl_foundation::BackendId::new(SMT);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(&guarded());
    let record = analyze_items(
        &engines,
        vec![provider_item(
            index(),
            &backend,
            fsl_analyze::provider::ProviderItemInput {
                package: &package,
                packages: &fsl_semantics::model::intake::ModelPackageInput::default(),
                claim: &key,
                routed: fsl_analyze::provider::routed_item(
                    &package,
                    engines.registrations(),
                    index(),
                    &key,
                    Some(&backend),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("bounded routing"),
                value: crate::route::value_limits(),
                emit: fsl_package::EmitLimits::new(0),
                read: fsl_package::V2ReadLimits::bounded(0),
                selection: ValueTarget::select(
                    &package,
                    "q",
                    &key,
                    fixture_bounds(),
                    fixture_storage(),
                ),
            },
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement else {
        panic!("expected a disposition: {:?}", record.settlement);
    };
    assert_eq!(disposed.kind, DispositionKind::Unsupported);
    let diagnostic = disposed.diagnostic.as_ref().expect("a diagnostic");
    assert_eq!(
        diagnostic.code.to_string(),
        "unsupported_projection/unsupported-requested-capability"
    );
    assert_eq!(
        serde_json::Value::Object(diagnostic.payload.detail()),
        serde_json::json!({
            "kind": "value-validity",
            "backend": SMT,
            "reason": "package-not-emitted",
        })
    );
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 0);
}

/// FR-635 "How a process provider runs an item": the request item of a
/// claim with a requirement record is that record's item, moved to the
/// analyze item's own request index, with the routed backend among its
/// candidates.
#[trace("TC-1595", "FR-635-AC-1")]
#[test]
fn a_record_claims_routed_item_is_its_record_item_at_the_request_index() {
    let package = package_of(GUARDED);
    let key = division_claim_key(&package);
    let (engines, _) = engines_with_provider(ProviderVerdict::Proved);
    let backend = fsl_foundation::BackendId::new(SMT);
    let at = RequestIndex::new(7);
    let routed = fsl_analyze::provider::routed_item(
        &package,
        engines.registrations(),
        at,
        &key,
        Some(&backend),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("routing fits fixture bounds")
    .expect("the record's item");
    let record = fsl_route::request::items_from_requirements(
        package.checker_record().requirements(),
        &fsl_route::Registry::new(),
        None,
    )
    .into_iter()
    .find(|item| item.occurrence() == &key)
    .expect("the scalar record");
    assert_eq!(routed.index(), at);
    assert_eq!(routed.occurrence(), &key);
    assert_eq!(routed.kind(), record.kind());
    assert_eq!(routed.unbounded(), record.unbounded());
    assert_eq!(routed.result_bound(), record.result_bound());
    let fsl_route::CandidateOutcome::Candidates(set) = routed.candidates() else {
        panic!("a candidate set");
    };
    let candidates: Vec<&str> = set
        .candidates()
        .iter()
        .map(|candidate| candidate.id().as_str())
        .collect();
    assert_eq!(candidates, [SMT]);
}

/// A provider that keeps the FSpec FR-331 `request` member of each request
/// it is sent and answers `proved`.
#[derive(Debug, Default)]
struct Serializing(std::sync::Arc<std::sync::Mutex<Vec<Json>>>);

impl ExternalProvider for Serializing {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            self.0
                .lock()
                .expect("the record")
                .push(serde_json::to_value(request).expect("the request serializes"));
            answers(
                request,
                (0..request.items().len()).map(|_| ProviderVerdict::Proved),
            )
        })
    }
}

/// FSpec FR-331 "Items": an item the analyze request named no backend for,
/// whose one candidate is the provider, is sent with no `backend` member
/// (the named backend is part of request identity), at `request_index` 0,
/// its position in the request, and its verdict settles the analyze item
/// at its own index.
#[trace("TC-1595", "FR-635-AC-1")]
#[test]
fn an_unnamed_single_candidate_item_is_sent_without_backend_at_its_request_position() {
    let package = package_of(GUARDED);
    let key = division_claim_key(&package);
    let provider = Serializing::default();
    let sent = std::sync::Arc::clone(&provider.0);
    let mut engines = Engines::default();
    engines
        .with(
            Engine::external(
                smt_descriptor(Mode::Unbounded),
                fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
                Box::new(provider),
            )
            .expect("an unbounded descriptor"),
        )
        .expect("a new backend");
    let backend = fsl_foundation::BackendId::new(SMT);
    let at = RequestIndex::new(3);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::new();
    let records = analyze_items(
        &engines,
        vec![provider_item(
            at,
            &backend,
            fsl_analyze::provider::ProviderItemInput {
                package: &package,
                packages: &fsl_semantics::model::intake::ModelPackageInput::default(),
                claim: &key,
                routed: fsl_analyze::provider::routed_item(
                    &package,
                    engines.registrations(),
                    at,
                    &key,
                    None,
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("bounded routing"),
                value: crate::route::value_limits(),
                emit: fsl_package::EmitLimits::new(u64::MAX),
                read: fsl_package::V2ReadLimits::bounded(0),
                selection: ValueTarget::select(
                    &package,
                    "q",
                    &key,
                    fixture_bounds(),
                    fixture_storage(),
                ),
            },
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    assert_eq!(records[0].request_index, at);
    assert!(
        matches!(
            records[0].terminal().map(fsl_replay::TerminalRecord::value),
            Some(TerminalValue::Proved { .. })
        ),
        "{:?}",
        records[0].settlement
    );
    let sent = sent.lock().expect("the record").clone();
    let [request] = sent.as_slice() else {
        panic!("one request: {sent:?}");
    };
    let item = &request["items"][0];
    assert_eq!(item["request_index"], 0, "{item}");
    assert!(item.get("backend").is_none(), "{item}");
    assert_eq!(
        item["candidates"],
        serde_json::json!({"type": "set", "backends": [SMT]})
    );
}

const UNGUARDED: &str =
    "function q using v(a: Integer, b: Integer): Boolean pure { (a div b) = (a div b) }";
const GUARDED: &str =
    "function q using v(a: Integer, b: Integer): Boolean pure { if b != 0 then (a div b) = (a div b) else true }";

/// FR-281-AC-14: a provider's `refuted` counterexample is replayed at its own
/// integers and settles `refuted` carrying it; a `proved` verdict settles
/// `proved`, `inductive` at depth 0, `uncertified`.
#[trace("FR-281-AC-14", "TC-1337")]
#[test]
fn a_provider_counterexample_that_replays_settles_refuted_and_a_proof_settles_proved() {
    let package = package_of(UNGUARDED);
    let key = division_claim_key(&package);
    let at = vec![integer(1_i128 << 100), integer(0)];
    let (engines, calls) = engines_with_provider(ProviderVerdict::Refuted {
        counterexample: copy_assignment(&at),
    });
    let (record, mut _record_output_owner) = provider_run(&engines, &package, &key);
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 1);
    let terminal = record.terminal().expect("a terminal record");
    assert!(matches!(terminal.value(), TerminalValue::Refuted));
    assert_eq!(terminal.backend().map(|b| b.as_str()), Some(SMT));
    let kept = record.value_check.as_ref().expect("the counterexample");
    assert_eq!(
        format!("{:?}", kept.reproduced.assignment()),
        format!("{at:?}"),
        "the integers are not narrowed"
    );
    assert_eq!(kept.claim, key);
    // The replay reproduced the division by zero at those integers, and the
    // counterexample is written as the canonical assignments.
    assert!(kept.reproduced.violation().undefined.is_some());
    let item = serde_json::to_value(item_of(record, &package, &mut _record_output_owner)).unwrap();
    let wire = &item["counterexample"];
    assert_eq!(wire["type"], "assignments");
    assert_eq!(
        wire["values"][0]["value"]["value"],
        (1_i128 << 100).to_string()
    );
    assert_eq!(wire["values"][1]["value"]["value"], "0");

    let package = package_of(GUARDED);
    let key = division_claim_key(&package);
    let (engines, _) = engines_with_provider(ProviderVerdict::Proved);
    let (record, mut _record_output_owner) = provider_run(&engines, &package, &key);
    let terminal = record.terminal().expect("a terminal record");
    assert_eq!(terminal.backend().map(|b| b.as_str()), Some(SMT));
    assert!(matches!(
        terminal.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Inductive { depth: 0 },
            certification: Certification::Uncertified,
        }
    ));
    assert!(record.value_check.is_none());
}

/// FR-281-AC-15: a counterexample the replay does not reproduce, or that is no
/// assignment of the parameters, is never `refuted`; `unknown` is
/// `inconclusive` `solver-inconclusive`.
#[trace("FR-281-AC-15", "TC-1337")]
#[test]
fn a_provider_counterexample_that_does_not_replay_is_not_refuted() {
    let package = package_of(UNGUARDED);
    let key = division_claim_key(&package);
    for counterexample in [
        vec![integer(7), integer(2)],
        vec![integer(0)],
        vec![Value::Boolean(true), integer(0)],
    ] {
        let (engines, calls) = engines_with_provider(ProviderVerdict::Refuted {
            counterexample: copy_assignment(&counterexample),
        });
        let (record, mut _record_output_owner) = provider_run(&engines, &package, &key);
        assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 1);
        assert!(
            matches!(
                terminal(&record),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ),
            "{counterexample:?}: {:?}",
            record.settlement
        );
        assert!(record.value_check.is_none(), "{counterexample:?}");
    }
    let (engines, _) = engines_with_provider(ProviderVerdict::Unknown);
    let (record, mut _record_output_owner) = provider_run(&engines, &package, &key);
    assert!(matches!(
        terminal(&record),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert!(record.value_check.is_none());
}

/// FR-281-AC-16: the bounded arm's item over an unbounded `Integer` claim
/// settles the same with a provider registered as without one, and the
/// provider is not called (the FND-002 control for FR-495-AC-7).
#[trace("FR-281-AC-16", "TC-1337")]
#[test]
fn registering_a_provider_leaves_the_bounded_arms_unbounded_item_requires_bound() {
    let package = package_of(UNGUARDED);
    let key = division_claim_key(&package);
    let (with_provider, calls) = engines_with_provider(ProviderVerdict::Proved);
    let settled = |engines: &Engines| {
        let (record, mut _record_output_owner) =
            run_in(engines, &package, &key, "q", Ask::search());
        let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement
        else {
            panic!("a disposition, not {:?}", record.settlement)
        };
        assert!(record.value_check.is_none());
        disposed.clone()
    };
    let beside = settled(&with_provider);
    let alone = settled(&Engines::fsl().unwrap());
    assert_eq!(beside, alone);
    assert_eq!(beside.kind, DispositionKind::Unsupported);
    assert_eq!(
        beside.backend.as_ref().map(|b| b.as_str()),
        Some(manifest::BACKEND_ID)
    );
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 0);
}

/// FR-281-AC-17: a provider is accepted only under a descriptor advertising
/// `value-validity` in the `unbounded` mode.
#[trace("FR-281-AC-17", "TC-1337")]
#[test]
fn a_provider_is_refused_under_a_bounded_only_descriptor() {
    let (provider, calls) = fake(ProviderVerdict::Proved);
    let refusal = Engine::external(
        smt_descriptor(Mode::Bounded),
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        Box::new(provider),
    )
    .expect_err("bounded only");
    assert_eq!(refusal.backend.as_str(), SMT);
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 0);
    let (provider, _) = fake(ProviderVerdict::Proved);
    let engine = Engine::external(
        smt_descriptor(Mode::Unbounded),
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        Box::new(provider),
    )
    .unwrap();
    assert_eq!(engine.id().as_str(), SMT);
}

/// FR-281-AC-18, FR-1052-AC-18: a first-party provider's proof is
/// `uncertified` and a plugin's `trusted` (FSpec FR-331, FR-354), whether
/// the provider is linked or a process.
#[trace(
    "FR-281-AC-18",
    "FR-1052-AC-18",
    "FR-288-AC-7",
    "FSpec-FR-305-AC-2",
    "TC-1337"
)]
#[test]
fn a_provider_proof_is_uncertified_first_party_and_trusted_as_a_plugin() {
    use fsl_route::{ProviderOrigin, ProviderParty};
    let package = package_of(GUARDED);
    let key = division_claim_key(&package);
    for (origin, party, certification) in [
        (
            ProviderOrigin::Linked,
            ProviderParty::FirstParty,
            Certification::Uncertified,
        ),
        (
            ProviderOrigin::Process,
            ProviderParty::ThirdParty,
            Certification::Trusted,
        ),
        (
            ProviderOrigin::Linked,
            ProviderParty::ThirdParty,
            Certification::Trusted,
        ),
        (
            ProviderOrigin::Process,
            ProviderParty::FirstParty,
            Certification::Uncertified,
        ),
    ] {
        let (engines, _) = engines_under(
            ProviderVerdict::Proved,
            smt_descriptor_of(Mode::Unbounded, origin, party, None),
        );
        let (record, mut _record_output_owner) = provider_run(&engines, &package, &key);
        match terminal(&record) {
            TerminalValue::Proved {
                basis: ProofBasis::Inductive { depth: 0 },
                certification: actual,
            } => assert_eq!(*actual, certification, "{origin:?}"),
            other => panic!("{origin:?}: expected an inductive proof, got {other:?}"),
        }
    }
}

/// A provider that cancels the run during its check, then reports `verdict`.
#[derive(Debug)]
struct Cancelling(ProviderVerdict);

impl ExternalProvider for Cancelling {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            let verdict = {
                cancel.cancel(filament_exact::CancelCause::Deadline);
                copy_verdict(&self.0)
            };
            answers(
                request,
                (0..request.items().len()).map(|_| copy_verdict(&verdict)),
            )
        })
    }
}

/// FR-281-AC-19: a replay that exhausts the case budget, and a cancelled
/// run, settle `incomplete`, never `refuted`.
#[trace("FR-281-AC-19", "TC-1337")]
#[test]
fn a_provider_item_stopped_by_the_case_budget_or_cancellation_is_incomplete() {
    let package = package_of(UNGUARDED);
    let key = division_claim_key(&package);
    let at = vec![integer(1_i128 << 100), integer(0)];
    let refuted = ProviderVerdict::Refuted {
        counterexample: copy_assignment(&at),
    };

    let (engines, _) = engines_under(
        copy_verdict(&refuted),
        smt_descriptor_of(
            Mode::Unbounded,
            fsl_route::ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
            Some(1),
        ),
    );
    let (record, mut _record_output_owner) = provider_run(&engines, &package, &key);
    assert!(
        matches!(
            terminal(&record),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ValueCheckMaxCases.setting())
        ),
        "{:?}",
        record.settlement
    );
    assert!(record.value_check.is_none());

    let (engines, calls) = engines_with_provider(copy_verdict(&refuted));
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_deadline();
    let cancel = fixture.bounds().cancel();
    let target = ValueTarget::select(&package, "q", &key, fixture_bounds(), fixture_storage());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = TestRoot::with_cancel(cancel);
    let record = analyze_items(
        &engines,
        vec![provider_item(
            index(),
            &fsl_foundation::BackendId::new(SMT),
            fsl_analyze::provider::ProviderItemInput {
                package: &package,
                packages: &fsl_semantics::model::intake::ModelPackageInput::default(),
                claim: &key,
                routed: fsl_analyze::provider::routed_item(
                    &package,
                    engines.registrations(),
                    index(),
                    &key,
                    Some(&fsl_foundation::BackendId::new(SMT)),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("bounded routing"),
                value: crate::route::value_limits(),
                emit: fsl_package::EmitLimits::new(u64::MAX),
                read: fsl_package::V2ReadLimits::bounded(0),
                selection: target,
            },
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(matches!(
        terminal(&record),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 0);

    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::external(
                smt_descriptor(Mode::Unbounded),
                fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
                Box::new(Cancelling(refuted)),
            )
            .unwrap(),
        )
        .unwrap();
    let (record, mut _record_output_owner) = provider_run(&engines, &package, &key);
    assert!(
        matches!(
            terminal(&record),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "{:?}",
        record.settlement
    );
    assert!(record.value_check.is_none());
}

/// Regression pin on the source route's spelling: a value-check
/// counterexample over a source `enum` parameter writes it in FR-181's typed
/// enum form, named by the declaration identity text. The route reads the
/// member through the scope's enum member index, which holds every source enum
/// member.
#[test]
fn a_source_enum_parameter_counterexample_is_spelled() {
    let package = package_of(
        "enum Color { red, blue }\n\
         function subject using v(c: Color): Boolean pure { c != Color::red }",
    );
    let key = key_of(
        &package,
        "subject",
        &serde_json::json!({"role": "claim", "ordinal": 0}),
    );
    let (record, mut _record_output_owner) = run(&package, &key, "subject", None);
    assert!(matches!(terminal(&record), TerminalValue::Refuted));
    let found = record.value_check.as_ref().expect("a counterexample");
    let [parameter] = found.parameters.as_slice() else {
        panic!("one parameter: {:?}", found.parameters);
    };
    let expected = serde_json::json!({"type": "assignments", "values": [{
        "parameter": fsl_foundation::node_wire::node_key_to_json(
            parameter,
            fixture_bounds(),
            fixture_storage(),
        )
            .expect("a parameter node"),
        "value": {"type": "enum", "name": r#"{"node":"Color","package":"package"}"#,
            "member": "red"},
    }]});
    let item = serde_json::to_value(item_of(record, &package, &mut _record_output_owner))
        .expect("the item has a wire representation");
    assert_eq!(item["counterexample"], expected);
}
