// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-185 (TC-620): the S3 check of the `random`, `reward` and `workload`
//! declarations over ADR-024 §7.2's `Service` model, and FR-186 (TC-621):
//! the S3 typing of a `probabilistic` claim over it.
//!
//! `Service` is a domain package with one object type, `Server { phase:
//! Phase, attempts: Attempts }` (and an operation-free `Client { phase }`), `Phase` and `Outcome` variant types,
//! `Attempts = Int[0, 2]`, and the operations `request`, `attempt(d,
//! outcome)` and `reset`. ADR-024 types `d` as `Quantity<Time>`; neither a
//! domain package nor complete-V1 source can declare a quantity-typed
//! parameter yet (STD-113), so this fixture types `d` as `Millis = Int[1,
//! 12]` and the ADR's `1 ms`, `3 ms` and `12 ms` are written `1`, `3` and
//! `12`. That is why FR-185-AC-1 and FR-185-AC-2, which name the quantity
//! type, are not tagged here; the unit does declare `dimension Time` and
//! `unit ms`, so a quantity literal types.

use filament_checked::model::probabilistic::Confidence;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::probabilistic::{
    Bound, BoundedMeasure, CheckedProbabilisticClaim, CheckedProbabilisticModel, CheckedReward,
    Event, ProbForm, ProbScheduler, ReachTarget, SupportValue,
};
use filament_checked::model::task::{ProbabilisticOperation, Workload};
use filament_checked::node::CheckedLiteral;
use filament_exact::{
    Bounds, Integer, PathSegment, Rational, StorageBudget, Value as KernelValue, ValueType,
};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{claim_exact_only, package_probabilistic_model};
use fsl_semantics::check::{
    BindingValue, BodyTerm, CheckCause, CheckingLimitKind, GroupMember, LeafTerm, MemberTerm,
    Owner, PackageDeclarations, PreconditionSite, ProbabilisticCause, SemanticCheckRefusal,
    SemanticNode, WeightOwner,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::reward::{RewardEvaluationFailure, RewardEvaluator};
use fsl_semantics::source::ClaimFacts;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::cell::RefCell;

use crate::model_operations::{parse_and_build, wire_envelope, wire_field, PACKAGE_IDENTITY};

const P: &str = PACKAGE_IDENTITY;

/// What the provider's model record does not answer by itself.
trait ModelQueries {
    fn claim(&self, name: &str) -> Option<&CheckedProbabilisticClaim>;
    fn is_empty(&self) -> bool;
    fn reward_function_check_mode(&self, function: &filament_exact::NodeKey) -> Option<CheckMode>;
}

impl ModelQueries for CheckedProbabilisticModel {
    fn claim(&self, name: &str) -> Option<&CheckedProbabilisticClaim> {
        self.claims().iter().find(|claim| claim.name() == name)
    }

    fn is_empty(&self) -> bool {
        self.random_parameters().is_empty()
            && self.rewards().is_empty()
            && self.read_rewards().is_empty()
            && self.workloads().is_empty()
            && self.delays().is_empty()
            && self.claims().is_empty()
    }

    fn reward_function_check_mode(&self, function: &filament_exact::NodeKey) -> Option<CheckMode> {
        self.rewards()
            .iter()
            .find(|reward| reward.function() == Some(function))
            .and_then(CheckedReward::function_mode)
    }
}

/// The facts of the claim `name`.
fn facts_of<'g>(graph: &'g SourceCheckedGraph, name: &str) -> &'g ClaimFacts {
    let index = graph
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .position(|claim| claim.name() == name)
        .expect("the claim is checked");
    &graph.probabilistic_facts().claims()[index]
}

struct ZeroRewardEvaluator;

impl RewardEvaluator for ZeroRewardEvaluator {
    fn evaluate(
        &self,
        _graph: &filament_checked::CheckedGraph,
        _reward: &CheckedReward,
        _arguments: Vec<KernelValue>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Result<KernelValue, RewardEvaluationFailure>, filament_exact::StopRecord> {
        Ok(Ok(KernelValue::Integer(Integer::from(0_i64))))
    }
}

struct NegativeRewardEvaluator(RefCell<Vec<(String, KernelValue)>>);

impl RewardEvaluator for NegativeRewardEvaluator {
    fn evaluate(
        &self,
        _graph: &filament_checked::CheckedGraph,
        reward: &CheckedReward,
        arguments: Vec<KernelValue>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<KernelValue, RewardEvaluationFailure>, filament_exact::StopRecord> {
        let value = arguments[0]
            .checked_copy(bounds, storage)
            .expect("the recorded argument is copied");
        self.0.borrow_mut().push((reward.name().to_owned(), value));
        Ok(Ok(KernelValue::Integer(match self.0.borrow().len() {
            1 => Integer::from(0_i64),
            _ => Integer::from(-1_i64),
        })))
    }
}

fn id(node: &str) -> String {
    format!("ix://{P}/{node}")
}

fn generated(node: &str) -> Value {
    json!({"generated": {
        "generatorIdentity": id(node),
        "generatorVersion": "1.0.0",
        "inputIdentities": [id(node)],
    }})
}

fn construct(name: &str, meaning: &str, shape: &str, members: Value) -> Value {
    json!({
        "kind": {"module": P, "name": name},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": shape, "members": members, "meaning": meaning},
    })
}

fn definition(name: &str, kind: &str, members: Value) -> Value {
    let mut definition = json!({
        "identity": id(name), "displayName": name,
        "kind": {"module": P, "name": kind},
        "roles": [], "origin": generated(name),
        "constraints": [], "extensions": [], "unknownPolicy": "reject",
    });
    definition
        .as_object_mut()
        .expect("an object")
        .extend(members.as_object().expect("an object").clone());
    definition
}

fn variant_type(name: &str, cases: &[&str]) -> Value {
    let cases: Vec<Value> = cases
        .iter()
        .enumerate()
        .map(|(line, case)| {
            json!({
                "identity": id(&format!("variant/{name}-{case}")),
                "name": case,
                "origin": {"source": {
                    "sourceIdentity": id("spec"), "path": "spec.fspec",
                    "startLine": line + 1, "startColumn": 3,
                }},
            })
        })
        .collect();
    definition(name, "variant_type", json!({"variants": cases}))
}

fn bounded_integer(name: &str, lower: &str, upper: &str) -> Value {
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": id(&format!("{name}/constraints/{keyword}")),
            "keyword": keyword,
            "operands": {"value": value},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"),
            "origin": generated(name),
        })
    };
    definition(
        name,
        "value_type",
        json!({
            "scalar": "integer",
            "constraints": [constraint("min", lower), constraint("max", upper)],
        }),
    )
}

fn parameter(operation: &str, name: &str, type_ref: &str) -> Value {
    let identity = id(&format!("Server/{operation}/{name}"));
    json!({
        "identity": identity.clone(), "name": name, "typeRef": type_ref,
        "presence": "required", "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": identity.clone(), "generatorVersion": "1.0.0",
            "inputIdentities": [identity],
        }},
    })
}

fn operation(name: &str, params: Vec<Value>, modifies: &[&str]) -> Value {
    let modifies: Vec<String> = modifies
        .iter()
        .map(|field| id(&format!("Server/{field}")))
        .collect();
    json!({
        "identity": id(&format!("Server/{name}")),
        "name": name,
        "params": params,
        "pre": [],
        "post": [],
        "origin": {"source": {
            "sourceIdentity": id("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1,
        }},
        "frame": {"modifies": modifies, "creates": [], "deletes": []},
    })
}

/// ADR-024 §7.2's `Service` domain package (see the module doc for `d`).
fn service_document() -> Vec<u8> {
    service_document_with(&[])
}

/// The timed fixture needs a model with one object node. Keep only `Server`
/// and its population so the timed declaration has one clock owner.
fn timed_service_document() -> Vec<u8> {
    let mut envelope: Value =
        serde_json::from_slice(&service_document()).expect("the Service fixture is JSON");
    envelope["types"]
        .as_array_mut()
        .expect("package types")
        .retain(|ty| ty["kind"]["name"] != "object_type" || ty["identity"] == id("Server"));
    envelope["populations"]
        .as_array_mut()
        .expect("package populations")
        .retain(|population| population["identity"] == id("servers"));
    serde_json::to_vec(&envelope).expect("serializes the timed fixture")
}

/// [`service_document`], with `requires` as `attempt`'s domain-package
/// `requires` clauses.
fn service_document_with(requires: &[&str]) -> Vec<u8> {
    service_document_full(requires, Vec::new())
}

/// [`service_document_with`], with `extra` operations on `Server` after
/// `reset`.
fn service_document_full(requires: &[&str], extra: Vec<Value>) -> Vec<u8> {
    service_document_with_parameter_type(requires, extra, &id("Millis"))
}

/// [`service_document_full`] with `attempt(d)` using a quantity unit type.
fn service_document_with_quantity_duration() -> Vec<u8> {
    service_document_with_parameter_type(&[], Vec::new(), "ix://filament/unit/ms")
}

/// [`service_document_full`] with an explicit type reference for `attempt(d)`.
fn service_document_with_parameter_type(
    requires: &[&str],
    extra: Vec<Value>,
    duration_type: &str,
) -> Vec<u8> {
    let mut attempt = operation(
        "attempt",
        vec![
            parameter("attempt", "d", duration_type),
            parameter("attempt", "outcome", &id("Outcome")),
        ],
        &["phase", "attempts"],
    );
    let clause_ids: Vec<_> = requires
        .iter()
        .enumerate()
        .map(|(position, _)| format!("AttemptRequires{position}"))
        .collect();
    let clauses: Vec<Value> = requires
        .iter()
        .zip(&clause_ids)
        .map(|(text, clause_id)| {
            let node = format!("Server/{clause_id}");
            json!({
                "identity": id(&node),
                "language": "filament",
                "clauseId": clause_id,
                "text": text,
                "origin": generated(&node),
            })
        })
        .collect();
    attempt["pre"] = json!(clause_ids);
    let operations: Vec<Value> = [
        operation("request", vec![], &["phase", "attempts"]),
        attempt,
        operation("reset", vec![], &["phase"]),
    ]
    .into_iter()
    .chain(extra)
    .collect();
    let server = definition(
        "Server",
        "object_type",
        json!({
            "supertypes": [],
            "fields": [
                wire_field(&id("Server/phase"), "phase", &id("Phase"), "required", 1),
                wire_field(&id("Server/attempts"), "attempts", &id("Attempts"), "required", 1),
            ],
            "operations": operations,
            "clauses": clauses,
            "relationships": [],
        }),
    );
    let client = definition(
        "Client",
        "object_type",
        json!({
            "supertypes": [],
            "fields": [wire_field(&id("Client/phase"), "phase", &id("Phase"), "required", 1)],
            "operations": [],
            "relationships": [],
        }),
    );
    let clients = json!({
        "identity": id("clients"), "displayName": id("clients"),
        "kind": {"module": P, "name": "population"},
        "members": [id("Client")], "extent": "closed",
        "origin": generated("clients"),
    });
    let population = json!({
        "identity": id("servers"), "displayName": id("servers"),
        "kind": {"module": P, "name": "population"},
        "members": [id("Server")], "extent": "closed",
        "origin": generated("servers"),
    });
    let constructs = json!([
        construct("object_type", meaning::OBJECT_TYPE, "record", json!({})),
        construct("population", meaning::POPULATION, "record", json!({})),
        construct("value_type", meaning::VALUE_TYPE, "record", json!({})),
        construct(
            "variant_type",
            meaning::VARIANT_TYPE,
            "enumeration",
            json!({"variants": "required"})
        ),
    ]);
    let types = json!([
        variant_type("Phase", &["Idle", "Busy", "Done"]),
        variant_type("Outcome", &["Ok", "Fail"]),
        bounded_integer("Attempts", "0", "2"),
        bounded_integer("Millis", "1", "12"),
        definition(
            "Orphan",
            "object_type",
            json!({"supertypes": [], "fields": [], "operations": [], "relationships": []}),
        ),
        server,
        client,
    ]);
    wire_envelope(constructs, types, json!([population, clients]))
        .to_string()
        .into_bytes()
}

/// The unit selecting `Service`, with `dimension Time` and `unit ms`, and
/// `body` after them; a `model` line of `body` is a second selection and
/// goes in the header.
fn service_unit(body: &str) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    service_unit_over(&service_document(), body)
}

/// [`service_unit`] over `document`.
fn service_unit_over(
    document: &[u8],
    body: &str,
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let packages = crate::package_input([document]).unwrap();
    let (selections, body): (Vec<&str>, Vec<&str>) =
        body.lines().partition(|line| line.starts_with("model "));
    let packages = if selections.is_empty() {
        packages
    } else {
        crate::package_input([document, other_document().as_slice()]).unwrap()
    };
    let (selections, body) = (selections.join("\n"), body.join("\n"));
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile tc = \"filament.temporal.complete/v1\";\n\
         profile tm = \"filament.temporal.timed/v1\";\n\
         model Service = {P:?};\n\
         {selections}\n\
         dimension Time;\n\
         dimension Length;\n\
         unit ms : Time = rational(1, 1);\n\
         unit s : Time = rational(1000, 1) * ms;\n\
         unit m : Length = rational(1, 1);\n\
         {body}\n"
    );
    (unit, packages)
}

fn assemble(body: &str) -> PackageDeclarations {
    assemble_over(&service_document(), body)
}

/// [`assemble`] over `document`.
fn assemble_over(document: &[u8], body: &str) -> PackageDeclarations {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (unit, packages) = service_unit_over(document, body);
    let built = parse_and_build(&unit);
    let models = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("I1 refused: {refusal:?}"))
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &qsl3309_parser_context,
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .unwrap_or_else(|failure| panic!("a kept operation clause does not parse: {failure:?}"));
    let raw = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-620"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit")
    .source()
    .reference()
    .clone();
    crate::kernel::assemble(
        raw,
        crate::TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        Vec::new(),
    )
    .unwrap_or_else(|refusal| panic!("{body}: the unit assembles: {refusal:?}"))
}

fn checked(body: &str) -> SourceCheckedGraph {
    assemble(body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"))
}

fn semantic_nodes(graph: &SourceCheckedGraph) -> Vec<&SemanticNode> {
    graph.semantic_graph().nodes().collect()
}

fn checked_timed_service(body: &str) -> SourceCheckedGraph {
    assemble_over(&timed_service_document(), body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the timed unit checks: {refusals:?}"))
}

fn refusals_of(body: &str) -> Vec<SemanticCheckRefusal> {
    assemble(body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &ZeroRewardEvaluator,
        )
        .expect_err("the unit refuses")
}

/// Each refusal's code, catalog cause and the source text its region names.
fn located(body: &str) -> Vec<(Code, Option<&'static str>, String)> {
    located_over(&service_document(), body)
}

fn located_over(document: &[u8], body: &str) -> Vec<(Code, Option<&'static str>, String)> {
    let declarations = assemble_over(document, body);
    let regions = declarations.regions();
    let (text, _) = service_unit_over(document, body);
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the unit refuses")
        .iter()
        .map(|refusal| {
            let region = regions
                .refusal_region(refusal)
                .unwrap_or_else(|| panic!("{refusal:?} names a region of the unit"));
            (
                refusal.cause.code(),
                refusal.cause.cause(),
                text[region.start() as usize..region.end() as usize].to_owned(),
            )
        })
        .collect()
}

fn invalid(cause: &'static str, at: &str) -> (Code, Option<&'static str>, String) {
    (Code::InvalidProbabilisticModel, Some(cause), at.to_owned())
}

/// The limit refusal of an exact value past the 65,536-bit default
/// `s3.rational_bits` ceiling, at `at`.
fn limit(at: &str) -> (Code, Option<&'static str>, String) {
    (
        Code::StageLimitExceeded,
        Some("rational-bits-exceeded"),
        at.to_owned(),
    )
}

const D: &str = "random Server::attempt(d) ~ { 1: 90, 3: 7, 12: 3 };";
const OUTCOME: &str =
    "random Server::attempt(outcome) ~ { Service::Outcome::Ok: 98, Service::Outcome::Fail: 2 };";
const DURATION: &str = "reward duration on Server::attempt = d;";
const STEADY: &str = "workload Steady on Service { weight Server::request = 1; \
     weight Server::attempt = 1; weight Server::reset = 1; }";

fn service(replacing: Option<(&str, &str)>, extra: &str) -> String {
    let mut declarations = vec![D, OUTCOME, DURATION, STEADY];
    if let Some((old, new)) = replacing {
        for declaration in &mut declarations {
            if *declaration == old {
                *declaration = new;
            }
        }
    }
    format!("{}\n{extra}", declarations.join("\n"))
}

/// `2^shift + offset`, spelled in decimal.
fn power_of_two_plus(shift: u64, offset: u64) -> String {
    ((num_bigint::BigInt::from(1) << shift) + offset).to_string()
}

fn copy_integer(value: &Integer) -> Integer {
    crate::kernel::built(value.checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()))
}

fn copy_rational(value: &Rational) -> Rational {
    crate::kernel::built(value.checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()))
}

fn same_literal(left: &CheckedLiteral, right: &CheckedLiteral) -> bool {
    crate::kernel::built(left.equals(right, &crate::kernel::bounds(), &crate::kernel::storage()))
}

fn same_support(left: &[SupportValue], right: &[SupportValue]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(left, right)| {
            same_literal(left.value(), right.value())
                && left.weight() == right.weight()
                && left.probability() == right.probability()
        })
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    crate::kernel::rational(Integer::from(numerator), Integer::from(denominator)).expect("nonzero")
}

/// TC-620 step 1 (FR-185-AC-1): `Service` checks, and the checked graph
/// records each random parameter's support and probabilities in declared
/// order, the `duration` reward's value type `Millis = Int[1, 12]` and
/// `Steady`'s weight per operation.
#[trace("TC-620", "FR-185-AC-1")]
#[test]
fn the_service_model_checks_and_records_its_declarations() {
    let graph = checked(&service(None, ""));
    let model = graph.checked().probabilistic_model();
    let [d, outcome] = model.random_parameters() else {
        panic!("two random parameters: {:?}", model.random_parameters());
    };
    assert_eq!((d.operation().name(), d.parameter()), ("attempt", "d"));
    assert_eq!(d.operation().model(), "Service");
    assert_eq!(d.position(), 0);
    let probabilities: Vec<&Rational> = d.support().iter().map(|v| v.probability()).collect();
    assert_eq!(
        probabilities,
        [&ratio(9, 10), &ratio(7, 100), &ratio(3, 100)]
    );
    let values = [1_i64, 3, 12]
        .map(|value| CheckedLiteral(filament_exact::Value::Integer(Integer::from(value))));
    assert_eq!(d.support().len(), values.len());
    for (support, value) in d.support().iter().zip(&values) {
        assert!(
            same_literal(support.value(), value),
            "{support:?} is not {value:?}"
        );
    }
    assert_eq!(
        outcome
            .support()
            .iter()
            .map(|value| value.probability())
            .collect::<Vec<_>>(),
        [&ratio(49, 50), &ratio(1, 50)]
    );
    assert_eq!(outcome.position(), 1);
    let found = model
        .random_parameter(d.operation().key(), "outcome")
        .expect("outcome is recorded");
    assert!(std::ptr::eq(found, outcome), "{found:?}");

    let [duration] = model.rewards() else {
        panic!("one reward");
    };
    assert_eq!(duration.name(), "duration");
    assert_eq!(duration.operation(), d.operation());
    assert_eq!(
        duration.value_type(),
        &ValueType::Int(crate::kernel::interval(1_i64.into(), 12_i64.into()).expect("an interval"))
    );
    assert_eq!(duration.parameters().len(), 2);

    let steady = model.workload("Steady").expect("Steady is recorded");
    assert_eq!(steady.model(), "Service");
    let weights: Vec<(&str, &Rational)> = steady
        .operations()
        .iter()
        .map(|(operation, weight)| (operation.name(), weight))
        .collect();
    assert_eq!(
        weights,
        [
            ("request", &ratio(1, 1)),
            ("attempt", &ratio(1, 1)),
            ("reset", &ratio(1, 1))
        ]
    );
}

/// The `Probabilistic` cause of each refusal.
fn causes(body: &str) -> Vec<ProbabilisticCause> {
    refusals_of(body)
        .into_iter()
        .map(|refusal| match *refusal.cause {
            CheckCause::Probabilistic(cause) => *cause,
            other => panic!("{body}: not a probabilistic refusal: {other:?}"),
        })
        .collect()
}

fn names_parameter(cause: &ProbabilisticCause, expected: &str) -> bool {
    match cause {
        ProbabilisticCause::InvalidWeight {
            owner: WeightOwner::Parameter { parameter, .. },
            ..
        }
        | ProbabilisticCause::RepeatedSupportValue { parameter, .. }
        | ProbabilisticCause::DuplicateDistribution { parameter, .. }
        | ProbabilisticCause::ValueOutsideType { parameter, .. }
        | ProbabilisticCause::RandomReadInPrecondition { parameter, .. } => parameter == expected,
        _ => false,
    }
}

/// TC-620 step 2 (FR-185 "Random parameters"): each random-parameter variant
/// of `Service` refuses with a diagnostic naming the parameter and carrying
/// its cause, at the value, weight or declaration it names. FR-185-AC-2
/// (with the precondition, exact-value and S1 tests below).
#[trace("TC-620", "FR-185-AC-2")]
#[test]
fn random_parameter_variants_refuse_naming_the_parameter() {
    for (replacement, cause, at) in [
        (
            "random Server::attempt(d) ~ { 1: 0, 3: 7 };",
            "invalid-weight",
            "0",
        ),
        (
            "random Server::attempt(d) ~ { 1: rational(-1, 1), 3: 7 };",
            "invalid-weight",
            "rational(-1, 1)",
        ),
        (
            "random Server::attempt(d) ~ { 1: 9, 1: 1 };",
            "repeated-support-value",
            "1",
        ),
        (
            "random Server::attempt(d) ~ { true: 9, 3: 1 };",
            "value-outside-type",
            "true",
        ),
        (
            "random Server::attempt(d) ~ { 1 ms: 9, 3: 1 };",
            "value-outside-type",
            "1 ms",
        ),
        (
            "random Server::attempt(d) ~ { 13: 9, 3: 1 };",
            "value-outside-type",
            "13",
        ),
        (
            "random Server::attempt(d) ~ { 1 + 2: 9 };",
            "value-outside-type",
            "1 + 2",
        ),
    ] {
        let body = service(Some((D, replacement)), "");
        assert_eq!(located(&body), [invalid(cause, at)], "{replacement}");
        let [found] = &causes(&body)[..] else {
            panic!("{replacement}: one refusal");
        };
        assert!(names_parameter(found, "d"), "{found:?}");
    }
    // The same value in another notation is the same value.
    let body = service(
        Some((
            OUTCOME,
            "random Server::attempt(outcome) ~ { Service::Outcome::Ok: 1, Service::Outcome::Ok: 2 };",
        )),
        "",
    );
    assert_eq!(
        located(&body),
        [invalid("repeated-support-value", "Service::Outcome::Ok")]
    );
    // A second distribution of `d` refuses at the second declaration.
    let second = "random Server::attempt(d) ~ { 3: 1 };";
    let body = service(None, second);
    assert_eq!(located(&body), [invalid("duplicate-distribution", second)]);
    assert!(names_parameter(&causes(&body)[0], "d"));
}

/// TC-620 step 2: a precondition of `Server::attempt` that reads `d`
/// refuses `random-read-in-precondition` at the read, naming the parameter
/// and the precondition; a postcondition may read it. FR-185-AC-2.
#[trace("TC-620", "FR-185-AC-2")]
#[test]
fn a_precondition_that_reads_a_random_parameter_refuses_at_the_read() {
    let pre = "pre Busy using v on Service::Server::attempt \
               { self.phase = Service::Phase::Busy and d < 5 }";
    let body = service(None, pre);
    assert_eq!(
        located(&body),
        [invalid("random-read-in-precondition", "d")]
    );
    assert_eq!(
        causes(&body),
        [ProbabilisticCause::RandomReadInPrecondition {
            operation: "attempt".to_owned(),
            parameter: "d".to_owned(),
            precondition: PreconditionSite::Clause("Busy".to_owned()),
        }]
    );
    // The same read of a parameter that is not random checks.
    let unread = "pre Busy using v on Service::Server::attempt \
                  { self.phase = Service::Phase::Busy and d < 5 }";
    checked(&format!("{OUTCOME}\n{DURATION}\n{STEADY}\n{unread}"));
    // A postcondition reads it.
    checked(&service(
        None,
        "post Counted using v on Service::Server::attempt { d >= 1 }",
    ));
    // A domain-package `requires` clause that reads it refuses at its
    // position.
    let document = service_document_with(&["d < 5"]);
    let refusals = assemble_over(&document, &service(None, ""))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the requires reads d");
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.cause(), Some("random-read-in-precondition"));
    assert_eq!(
        refusal.operation_member().map(|member| member.to_string()),
        Some("Operation.pre[0]".to_owned())
    );
}

/// FR-185-AC-9 / TC-620: a reference literal naming a Server key is refused
/// `value-outside-type`, naming the random parameter; the integer variant
/// remains a passing control.
#[trace("TC-620", "FR-185-AC-9")]
#[test]
fn a_reference_valued_random_parameter_refuses_value_outside_type() {
    let document = service_document_full(
        &[],
        vec![operation(
            "assign",
            vec![parameter("assign", "target", &id("Server"))],
            &["phase"],
        )],
    );
    let steady = "workload Steady on Service { weight Server::request = 1; \
         weight Server::attempt = 1; weight Server::reset = 1; weight Server::assign = 1; }";
    let body = |random: &str| format!("{D}\n{OUTCOME}\n{DURATION}\n{steady}\n{random}\n");
    let refused = body("random Server::assign(target) ~ { 3: 1 };");
    let refusals = assemble_over(&document, &refused)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("a reference-typed support is refused");
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.cause(), Some("value-outside-type"));
    let CheckCause::Probabilistic(cause) = refusal.cause.as_ref() else {
        panic!("a probabilistic refusal: {refusal:?}");
    };
    assert!(names_parameter(cause, "target"), "{cause:?}");

    let reference = body("random Server::assign(target) ~ { Service::Server#\"s1\": 1 };");
    let refusals = assemble_over(&document, &reference)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("FR-185 refuses reference-literal support values");
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.cause(), Some("value-outside-type"));
    let CheckCause::Probabilistic(cause) = refusal.cause.as_ref() else {
        panic!("a probabilistic refusal: {refusal:?}");
    };
    assert!(names_parameter(cause, "target"), "{cause:?}");

    // The `Int[1, 12]` parameter with the integer value `3` checks.
    assemble_over(&document, &body(""))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the integer-typed parameter checks");
}

/// TC-620 step 2: an operation or parameter the declaration names that does
/// not resolve refuses `missing_declaration`/`missing-name` at the name.
#[trace("TC-620")]
#[test]
fn an_unresolved_operation_or_parameter_refuses_missing_name() {
    let missing = |at: &str| {
        (
            Code::MissingDeclaration,
            Some("missing-name"),
            at.to_owned(),
        )
    };
    assert_eq!(
        located(&service(None, "random Server::launch(d) ~ { 1: 1 };")),
        [missing("Server::launch")]
    );
    assert_eq!(
        located(&service(
            None,
            "random Other::Server::attempt(d) ~ { 1: 1 };"
        )),
        [missing("Other::Server::attempt")]
    );
    assert_eq!(
        located(&service(None, "random Server::attempt(z) ~ { 1: 1 };")),
        [missing("z")]
    );
    assert_eq!(
        located(&service(None, "reward cost on Server::launch = 1;")),
        [missing("Server::launch")]
    );
    assert_eq!(
        located(&service(
            Some((
                STEADY,
                "workload Steady on Other { weight Server::request = 1; }"
            )),
            ""
        )),
        [missing("Other")]
    );
    // The model may be named.
    checked(&service(
        Some((
            D,
            "random Service::Server::attempt(d) ~ { 1: 90, 3: 7, 12: 3 };",
        )),
        "",
    ));
}

/// `2^(bits - 1)`, an integer of exactly `bits` bits, in decimal.
fn integer_of_bits(bits: u64) -> String {
    power_of_two_plus(bits - 1, 0)
}

fn steady_with_request(weight: &str) -> String {
    format!(
        "workload Steady on Service {{ weight Server::request = {weight}; \
         weight Server::attempt = 1; weight Server::reset = 1; }}"
    )
}

/// FR-185 "Exact values": a configured `s3.rational_bits` replaces the
/// default ceiling, inclusive, and the limit refusal names that setting and
/// the configured limit.
#[trace("TC-620")]
#[test]
fn a_configured_rational_bits_ceiling_is_named_by_the_refusal() {
    let within = service(Some((STEADY, &steady_with_request("255"))), "");
    assemble(&within)
        .check(
            CheckMode::Linked,
            CheckingLimits::default().with_rational_bits(8),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("255 is eight bits");
    let past = service(Some((STEADY, &steady_with_request("256"))), "");
    let refusals = assemble(&past)
        .check(
            CheckMode::Linked,
            CheckingLimits::default().with_rational_bits(8),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("256 is nine bits");
    let CheckCause::ResourceExhausted(limit) = refusals[0].cause.as_ref() else {
        panic!("a limit refusal: {:?}", refusals[0].cause);
    };
    assert_eq!(
        (limit.kind.setting().name(), limit.limit, limit.actual),
        ("s3.rational_bits", 8, 9)
    );
}

/// TC-620 step 2 (FR-185 "Exact values"), each as the weight of
/// `Server::request`: a value past 65,536 bits as written refuses before it
/// is reduced or expanded, with the limit refusal, even when it reduces to
/// 1; one within the ceiling is admitted and recorded reduced. FR-185-AC-2.
#[trace("TC-620", "FR-185-AC-2")]
#[test]
fn exact_values_are_bounded_as_written() {
    let n = integer_of_bits(70_000);
    for value in [
        "decimal(1, 4294967295)".to_owned(),
        format!("rational({n}, {n})"),
        format!("rational({}, 1)", integer_of_bits(65_537)),
        "decimal(1, 19729)".to_owned(),
    ] {
        let body = service(Some((STEADY, &steady_with_request(&value))), "");
        assert_eq!(located(&body), [limit(&value)], "{value:.40}");
        let refusals = refusals_of(&body);
        let CheckCause::ResourceExhausted(limit) = refusals[0].cause.as_ref() else {
            panic!("a limit refusal: {:?}", refusals[0].cause);
        };
        assert_eq!(limit.kind.setting().name(), "s3.rational_bits");
        assert_eq!(limit.limit, 65_536);
        assert!(limit.actual > 65_536, "{value:.40}");
    }
    let m = integer_of_bits(65_536);
    for (value, expected) in [
        (
            format!("rational({m}, 1)"),
            crate::kernel::whole(crate::kernel::built(Integer::parse_canonical(
                &m,
                &crate::kernel::bounds(),
                &crate::kernel::storage(),
            ))),
        ),
        (
            "decimal(1, 19728)".to_owned(),
            crate::kernel::whole(Integer::one())
                .divided_by_power_of_ten(
                    19_728,
                    &crate::kernel::bounds(),
                    &crate::kernel::storage(),
                )
                .expect("the roomy test limits stop nothing"),
        ),
        ("decimal(25, 3)".to_owned(), ratio(1, 40)),
        ("decimal(5, 0)".to_owned(), ratio(5, 1)),
        ("0.5".to_owned(), ratio(1, 2)),
    ] {
        let graph = checked(&service(Some((STEADY, &steady_with_request(&value))), ""));
        let steady = graph
            .checked()
            .probabilistic_model()
            .workload("Steady")
            .expect("Steady");
        assert_eq!(steady.operations()[0].1, expected, "{value:.40}");
    }
    // A zero denominator is undefined.
    let body = service(Some((STEADY, &steady_with_request("rational(1, 0)"))), "");
    assert_eq!(
        located(&body),
        [(
            Code::UndefinedExpression,
            Some("unproved-nonzero"),
            "rational(1, 0)".to_owned()
        )]
    );
}

/// TC-620 step 2: a bare `-1` is no `exact-value`, so S1 refuses it and S3
/// never sees it. FR-185-AC-2.
#[trace("TC-620", "FR-185-AC-2")]
#[test]
fn a_bare_negative_weight_is_refused_at_s1() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (unit, _) = service_unit("random Server::attempt(d) ~ { 1: -1 };");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-620"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    );
    let codes: Vec<fsl_cst::CompleteCode> = match &parsed {
        Ok(parsed) => parsed.diagnostics().iter().map(|d| d.code).collect(),
        Err(failure) => vec![failure.code],
    };
    assert!(
        codes.contains(&fsl_cst::CompleteCode::InvalidSyntax),
        "{codes:?}"
    );
}

fn names_workload_operation(cause: &ProbabilisticCause, expected: (&str, &str)) -> bool {
    match cause {
        ProbabilisticCause::IncompleteWorkload {
            workload,
            operation,
            ..
        }
        | ProbabilisticCause::UnknownOperation {
            workload,
            operation,
            ..
        }
        | ProbabilisticCause::DuplicateWeight {
            workload,
            operation,
            ..
        }
        | ProbabilisticCause::InvalidWeight {
            owner:
                WeightOwner::Workload {
                    workload,
                    operation,
                },
            ..
        } => (workload.as_str(), operation.as_str()) == expected,
        _ => false,
    }
}

/// TC-620 step 3 (FR-185 "Workloads"): a duplicate weight refuses naming
/// the workload and the operation and carrying its cause.
#[trace("TC-620", "FR-185-AC-3")]
#[test]
fn workload_duplicate_weight_is_refused() {
    let twice = "workload Steady on Service { weight Server::request = 1; \
         weight Server::attempt = 1; weight Server::reset = 1; weight Server::request = 2; }";
    let body = service(Some((STEADY, twice)), "");
    assert_eq!(
        located(&body),
        [invalid("duplicate-weight", "weight Server::request = 2;")]
    );
    assert!(names_workload_operation(
        &causes(&body)[0],
        ("Steady", "Server::request")
    ));
}

fn names_reward(cause: &ProbabilisticCause, expected: &str) -> bool {
    match cause {
        ProbabilisticCause::StateReadInReward { reward, .. }
        | ProbabilisticCause::RewardType { reward, .. }
        | ProbabilisticCause::DuplicateReward { reward, .. } => reward == expected,
        _ => false,
    }
}

/// TC-620 step 4 (FR-185 "Rewards"): each reward variant refuses naming the
/// reward and carrying its cause, and `reward cost on Server::request = 2`
/// checks.
#[trace("TC-620", "FR-185-AC-4")]
#[test]
fn reward_variants_refuse_naming_the_reward() {
    let body = service(
        Some((
            DURATION,
            "reward duration on Server::attempt = self.attempts;",
        )),
        "",
    );
    assert_eq!(located(&body), [invalid("state-read-in-reward", "self")]);
    assert!(names_reward(&causes(&body)[0], "duration"));

    let body = service(
        None,
        "reward ok on Server::attempt = (outcome = Service::Outcome::Ok);",
    );
    assert_eq!(
        located(&body),
        [invalid("reward-type", "outcome = Service::Outcome::Ok")]
    );
    assert!(names_reward(&causes(&body)[0], "ok"));

    let second = "reward duration on Server::attempt = 2 * d;";
    let body = service(None, second);
    assert_eq!(located(&body), [invalid("duplicate-reward", second)]);
    assert!(names_reward(&causes(&body)[0], "duration"));

    let graph = checked(&service(None, "reward cost on Server::request = 2;"));
    let rewards = graph.checked().probabilistic_model().rewards();
    let cost = rewards
        .iter()
        .find(|reward| reward.name() == "cost")
        .expect("cost is recorded");
    assert_eq!(cost.operation().name(), "request");
    assert!(matches!(
        cost.value_type(),
        ValueType::Integer | ValueType::Int(_)
    ));
}

/// FR-185 "Rewards": a reward of a quantity type checks, with the quantity
/// type of its unit; the same reward name on another operation, and another
/// name on the same operation, are other rewards.
#[trace("TC-620")]
#[test]
fn a_quantity_reward_checks_and_reward_names_are_per_operation() {
    let graph = checked(&service(
        None,
        "reward latency on Server::request = 5 ms;\n\
         reward duration on Server::reset = 1;\n\
         reward latency on Server::attempt = rational(1, 2) ms;",
    ));
    let rewards = graph.checked().probabilistic_model().rewards();
    assert_eq!(rewards.len(), 4);
    let latency = &rewards[1];
    assert_eq!(latency.name(), "latency");
    let ValueType::Quantity(unit) = latency.value_type() else {
        panic!("a quantity: {:?}", latency.value_type());
    };
    assert_eq!(rewards[3].value_type(), &ValueType::Quantity(unit.clone()));
}

/// FR-185-AC-8 (TC-620): a `Quantity<ms>` random parameter admits same-unit
/// supports in declaration order and refuses another unit, a Boolean support,
/// and a precondition read at S3.
#[trace("TC-620", "FR-185-AC-8")]
#[test]
fn a_quantity_random_parameter_checks_its_unit_and_precondition() {
    let document = service_document_with_quantity_duration();
    let random = "random Server::attempt(d) ~ { 1 ms: 90, 3 ms: 7, 12 ms: 3 };";
    let body = service(Some((D, random)), "");
    let graph = assemble_over(&document, &body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("same-unit quantities are a valid support");
    let model = graph.checked().probabilistic_model();
    let [duration, outcome] = model.random_parameters() else {
        panic!("two random parameters: {:?}", model.random_parameters());
    };
    assert_eq!(
        (duration.operation().name(), duration.parameter()),
        ("attempt", "d")
    );
    let magnitudes: Vec<&Rational> = duration
        .support()
        .iter()
        .map(|support| match &support.value().0 {
            filament_exact::Value::Quantity(quantity) => quantity.magnitude(),
            other => panic!("quantity support: {other:?}"),
        })
        .collect();
    assert_eq!(magnitudes, [&ratio(1, 1), &ratio(3, 1), &ratio(12, 1)]);
    assert_eq!(
        duration
            .support()
            .iter()
            .map(|support| support.probability())
            .collect::<Vec<_>>(),
        [&ratio(9, 10), &ratio(7, 100), &ratio(3, 100)]
    );
    assert_eq!(outcome.parameter(), "outcome");
    let [reward] = model.rewards() else {
        panic!("one reward: {:?}", model.rewards());
    };
    assert!(matches!(reward.value_type(), ValueType::Quantity(_)));

    for value in ["1 s", "true"] {
        let invalid = format!("random Server::attempt(d) ~ {{ {value}: 1 }};");
        let body = service(Some((D, &invalid)), "");
        let refusals = assemble_over(&document, &body)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect_err("wrong-unit and wrong-type supports are refused");
        assert_eq!(refusals.len(), 1, "one refusal for {value}: {refusals:?}");
        let refusal = &refusals[0];
        assert_eq!(refusal.cause.cause(), Some("value-outside-type"));
        let CheckCause::Probabilistic(cause) = refusal.cause.as_ref() else {
            panic!("a probabilistic refusal: {refusal:?}");
        };
        assert!(names_parameter(cause, "d"), "{cause:?}");
    }

    let pre = "pre Busy using v on Service::Server::attempt \
               { self.phase = Service::Phase::Busy and d < 5 ms }";
    let body = service(Some((D, random)), pre);
    let refusals = assemble_over(&document, &body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("a precondition cannot read a random parameter");
    assert_eq!(refusals.len(), 1, "one refusal: {refusals:?}");
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.cause(), Some("random-read-in-precondition"));
    let CheckCause::Probabilistic(cause) = refusal.cause.as_ref() else {
        panic!("a probabilistic refusal: {refusal:?}");
    };
    assert!(names_parameter(cause, "d"), "{cause:?}");
}

/// FR-185: a quantity literal types against the unit it names and refuses an
/// unknown unit; in a function body it types and checks (FR-093-AC-33).
#[trace("TC-620")]
#[test]
fn quantity_literals_type_against_the_declared_units() {
    assemble("function lag using v(): Boolean pure { 5 ms <= 3 ms }")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("a quantity literal in a function body checks");
    let refusals = refusals_of("function lag using v(): Boolean pure { 5 parsec <= 3 ms }");
    assert_eq!(
        refusals
            .iter()
            .map(|refusal| (refusal.cause.code(), refusal.cause.cause()))
            .collect::<Vec<_>>(),
        [(Code::MissingDeclaration, Some("missing-name"))]
    );
    let refusals = refusals_of("function lag using v(): Boolean pure { 5 ms }");
    assert_eq!(refusals[0].cause.code(), Code::IllTyped, "{refusals:?}");
}

/// FR-185 "Exact values": a quantity literal's magnitude is bounded by the
/// configured `s3.rational_bits`, inclusive, in a function body.
#[trace("TC-620")]
#[test]
fn a_quantity_literal_is_bounded_by_the_configured_rational_bits() {
    let limits = CheckingLimits::default().with_rational_bits(8);
    assemble("function lag using v(): Boolean pure { 255 ms <= 3 ms }")
        .check(
            CheckMode::Linked,
            limits,
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("eight bits is within the ceiling");
    let past = assemble("function lag using v(): Boolean pure { 256 ms <= 3 ms }")
        .check(
            CheckMode::Linked,
            limits,
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("256 is nine bits");
    let CheckCause::ResourceExhausted(limit) = past[0].cause.as_ref() else {
        panic!("a limit refusal: {:?}", past[0].cause);
    };
    assert_eq!(
        (limit.kind.setting().name(), limit.limit, limit.actual),
        ("s3.rational_bits", 8, 9)
    );
}

/// FR-185-AC-6 under a configured ceiling: weights `1/3` and `1/5` are each
/// within 3 bits, their sum `8/15` has 4, so the distribution is refused at
/// `d` naming `s3.rational_bits` and the configured limit.
#[trace("TC-620", "FR-185-AC-6")]
#[test]
fn a_distribution_total_is_bounded_by_the_configured_rational_bits() {
    let random = "random Server::attempt(d) ~ { 1: rational(1, 3), 3: rational(1, 5) };";
    let body = service(Some((D, random)), "");
    let limits = CheckingLimits::default().with_rational_bits(3);
    let refusals = assemble(&body)
        .check(
            CheckMode::Linked,
            limits,
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the sum is four bits");
    let CheckCause::ResourceExhausted(limit) = refusals[0].cause.as_ref() else {
        panic!("a limit refusal: {:?}", refusals[0].cause);
    };
    assert_eq!(
        (limit.kind.setting().name(), limit.limit, limit.actual),
        ("s3.rational_bits", 3, 4)
    );
    assemble(&body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default().with_rational_bits(7),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the sum is within seven bits (the other declarations' 98)");
}
const OVER: &str = "over (s: Service::Server)";

fn claim(body: &str) -> String {
    format!("probabilistic C using ev on Service {OVER} under Steady on origin {body}")
}

/// `Service::Phase::Idle`, `Busy` and `Done` as the predicates `holds(..)`
/// reads.
fn phase(case: &str) -> String {
    format!("s.phase = Service::Phase::{case}")
}

/// A reward of a quantity type: `Service`'s `attempt` takes 1 ms. ADR-024
/// §7.2 types `d` as `Quantity<Time>`; this fixture cannot (see the module
/// doc), so the quantity reward is declared beside the integer `duration`.
const LATENCY: &str = "reward latency on Server::attempt = 1 ms;";

/// ADR-024 §7's four claims, over this fixture's `Service` model: its
/// `Health` and `Avail` subjects (`n.healthy`, `v.up`) are `Server` objects
/// whose `phase` is read, so the claims keep their forms, windows,
/// thresholds and confidences.
fn no_fault() -> String {
    format!(
        "probabilistic NoFault using ev on Service {OVER} under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.0005 \
         {{ probability >= 0.999 [ always[0,1000] holds({}) ] }}",
        phase("Idle")
    )
}

fn p95(threshold: &str) -> String {
    format!(
        "probabilistic P95 using ev on Service {OVER} under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         {{ quantile 0.95 of (accumulate latency from holds({}) until holds({}) within 10) \
         <= {threshold} }}",
        phase("Busy"),
        phase("Done")
    )
}

fn long_run() -> String {
    format!(
        "probabilistic LongRun using ev on Service {OVER} under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.0002 \
         {{ long_run_fraction holds({}) >= 0.999 }}",
        phase("Idle")
    )
}

fn monthly() -> String {
    format!(
        "probabilistic Monthly using ev on Service {OVER} under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.005 \
         {{ probability >= 0.99 [ fraction holds({}) over [0, 10000] >= rational(999, 1000) ] }}",
        phase("Idle")
    )
}

/// The four claims and the quantity reward `P95` accumulates.
fn adr_claims() -> String {
    service(
        None,
        &format!(
            "{LATENCY}\n{}\n{}\n{}\n{}",
            no_fault(),
            p95("5 ms"),
            long_run(),
            monthly()
        ),
    )
}

const IDLE: &str = "s.phase = Service::Phase::Idle";

fn confidence(alpha: &str, beta: &str, indifference: &str) -> Confidence {
    let value = |text: &str| -> Rational {
        let (numerator, denominator) = text.split_once('/').expect("a ratio");
        ratio(
            numerator.parse().expect("a numerator"),
            denominator.parse().expect("a denominator"),
        )
    };
    fsl_semantics::check::admit_confidence(value(alpha), value(beta), value(indifference))
}

/// FR-186-AC-1 (TC-621 step 1): ADR-024 §7's four claims check, each with
/// `Workload(Steady)`, the model subject `Service`, the event-position
/// profile and its stated confidence; the forms, bounds, windows and the
/// reward are read back.
#[trace("TC-621", "FR-186-AC-1")]
#[test]
fn the_adr_024_claims_check_and_record_their_forms() {
    let graph = checked(&adr_claims());
    let model = graph.checked().probabilistic_model();
    let [no_fault, p95, long_run, monthly] = model.claims() else {
        panic!("four claims: {:?}", model.claims());
    };
    for (claim, name) in [
        (no_fault, "NoFault"),
        (p95, "P95"),
        (long_run, "LongRun"),
        (monthly, "Monthly"),
    ] {
        assert_eq!(claim.name(), name);
        assert_eq!(
            model.claim(name).map(CheckedProbabilisticClaim::name),
            Some(claim.name())
        );
        assert_eq!(claim.subject().alias, "Service");
        assert_eq!(claim.subject().package.identity, P);
        let profile = facts_of(&graph, name)
            .profile()
            .expect("the profile selection");
        assert_eq!(profile.authority(), "agent-ix");
        assert_eq!(
            profile.identity(),
            "filament.temporal.event-position.false-extension/v1"
        );
        assert_eq!(
            claim.scheduler(),
            &ProbScheduler::Workload("Steady".to_owned())
        );
        assert!(
            claim.fairness().is_empty(),
            "{name}: no fairness under a workload"
        );
        let (over_name, over_type, _) = claim.over().expect("the claim's over binding");
        assert_eq!(over_name, "s");
        assert!(matches!(over_type, ValueType::Reference(_)));
    }

    let ProbForm::Probability {
        bound,
        event: Event::Formula {
            formula, horizon, ..
        },
    } = &no_fault.form()
    else {
        panic!(
            "NoFault is a probability over a formula: {:?}",
            no_fault.form()
        );
    };
    assert_eq!(*bound, Bound::AtLeast(ratio(999, 1000)));
    assert_eq!(*horizon, 1000);
    assert!(formula.formula().nodes().iter().any(|node| matches!(
        node,
        filament_checked::model::temporal::FormulaNode::Unary { .. }
    )));
    assert_eq!(
        no_fault.confidence(),
        Some(&confidence("1/100", "1/100", "1/2000"))
    );

    let ProbForm::Quantile {
        q,
        measure: BoundedMeasure::Accumulate { reward, within, .. },
        threshold,
    } = &p95.form()
    else {
        panic!("P95 is a quantile of an accumulate: {:?}", p95.form());
    };
    assert_eq!(*q, ratio(19, 20));
    assert_eq!((reward.as_str(), *within), ("latency", 10));
    assert_eq!(*threshold, Bound::AtMost(ratio(5, 1)));
    assert_eq!(
        p95.confidence(),
        Some(&confidence("1/100", "1/100", "1/100"))
    );

    let ProbForm::LongRunFraction {
        bound,
        weight,
        predicate,
    } = &long_run.form()
    else {
        panic!("LongRun is a long-run fraction: {:?}", long_run.form());
    };
    assert_eq!(*bound, Bound::AtLeast(ratio(999, 1000)));
    assert!(weight.is_none());
    assert!(predicate.slots() >= 1, "the over parameter is bound");
    assert_eq!(
        long_run.confidence(),
        Some(&confidence("1/100", "1/100", "1/5000"))
    );

    let ProbForm::Probability {
        bound,
        event:
            Event::Compare {
                measure: BoundedMeasure::Fraction(fraction),
                bound: compared,
            },
    } = &monthly.form()
    else {
        panic!(
            "Monthly is a probability over a compared fraction: {:?}",
            monthly.form()
        );
    };
    assert_eq!(*bound, Bound::AtLeast(ratio(99, 100)));
    assert_eq!(fraction.window(), 10_000);
    assert!(fraction.weight().is_none());
    assert_eq!(*compared, Bound::AtLeast(ratio(999, 1000)));
    assert_eq!(
        monthly.confidence(),
        Some(&confidence("1/100", "1/100", "1/200"))
    );
}

/// FR-186 "Outputs", FR-498, FSpec FR-640: a claim is emitted as its own
/// node and the duration reward lowers as a linked clause function owned by
/// its model operation, with operation parameters in declared order.
#[trace("TC-621", "FR-094-AC-16")]
#[test]
fn a_checked_claim_and_a_reward_are_both_lowered() {
    for source in [
        format!("{LATENCY}\n{}\n{}", no_fault(), service(None, "")),
        format!("{}\n{LATENCY}\n{}", no_fault(), service(None, "")),
    ] {
        let graph = checked(&source);
        let model = graph.checked().probabilistic_model();
        assert!(!model.is_empty());
        assert!(model.claims()[0].occurrence().is_some());
        assert!(!model.rewards().is_empty());
        for reward in model.rewards() {
            assert!(
                reward.function().is_some(),
                "{}: the expression is lowered",
                reward.name()
            );
        }
        assert!(model
            .rewards()
            .iter()
            .any(|reward| reward.name() == "latency"));

        let reward = model
            .rewards()
            .iter()
            .find(|reward| reward.name() == "duration")
            .expect("the duration reward");
        let function_key = reward.function().expect("the lowered reward function");
        assert_eq!(
            model.reward_function_check_mode(function_key),
            Some(CheckMode::Linked)
        );
        let graph = graph.semantic_graph();
        let function = graph
            .node(function_key.clone())
            .expect("the reward clause function node");
        assert_eq!(function.semantic_form(), "pure_function");
        assert_eq!(function.declaration(), None);
        let Some(Owner::Model(owner)) = function.owner() else {
            panic!("reward function has a ModelOwner: {:?}", function.owner());
        };
        assert_eq!(owner.identity(), P);
        assert_eq!(owner.node(), format!("ix://{P}/Server/attempt"));
        let result = graph
            .node(function.semantic_type().expect("the reward result type"))
            .expect("the Millis result type node");
        assert_eq!(
            result.semantic_form(),
            "integer_range",
            "Millis is Int[1, 12]"
        );
        let integer_type = crate::kernel::node_key(
            "fsl-semantics-integration-tests",
            vec![
                PathSegment::Text("scalar_type".to_owned()),
                PathSegment::Text("integer".to_owned()),
            ],
            0,
        )
        .expect("the scalar integer type identity");
        let expected_result = crate::kernel::node_key(
            "fsl-semantics-integration-tests",
            vec![
                PathSegment::Text("bounded_domain".to_owned()),
                PathSegment::Text("integer_range".to_owned()),
                PathSegment::Text("min".to_owned()),
                PathSegment::Node(integer_type),
                PathSegment::Text("1".to_owned()),
                PathSegment::Text("max".to_owned()),
                PathSegment::Text("12".to_owned()),
            ],
            0,
        )
        .expect("the literal Millis interval identity");
        assert_eq!(function.semantic_type(), Some(expected_result));
        let BodyTerm::Aggregate(bounds) = result.body() else {
            panic!("Millis' bounded integer node has min and max bindings");
        };
        let values: Vec<_> = bounds
            .members
            .iter()
            .map(|member| match member {
                MemberTerm::Binding(binding) => match &binding.value {
                    BindingValue::Leaf(LeafTerm::Literal {
                        value: fsl_semantics::check::LiteralValue::Integer(value),
                        ..
                    }) => value.clone(),
                    _ => panic!("a bounded integer endpoint is literal"),
                },
                _ => panic!("a bounded integer endpoint is bound"),
            })
            .collect();
        assert_eq!(
            values.iter().map(|value| &**value).collect::<Vec<_>>(),
            [&Integer::from(1_i64), &Integer::from(12_i64)]
        );
        let BodyTerm::Aggregate(body) = function.body() else {
            panic!("the reward function body is an aggregate");
        };
        let [MemberTerm::Binding(parameters), MemberTerm::Binding(_expression), MemberTerm::Binding(clause)] =
            body.members.as_slice()
        else {
            panic!("the reward function has parameters, expression and clause bindings");
        };
        assert_eq!(parameters.name, "parameters");
        let BindingValue::Group(parameters) = &parameters.value else {
            panic!("the parameters binding is a group");
        };
        let parameter_keys: Vec<_> = parameters
            .members
            .iter()
            .map(|parameter| match parameter {
                GroupMember::Leaf(LeafTerm::Reference { target }) => target
                    .admitted()
                    .expect("an admitted operation parameter")
                    .clone(),
                _ => panic!("a reward parameter is an operation-parameter reference"),
            })
            .collect();
        assert_eq!(parameter_keys.len(), 2, "random d and outcome are retained");
        for (level, (key, name)) in parameter_keys.iter().zip(["d", "outcome"]).enumerate() {
            let parameter = graph.node(key.clone()).expect("operation parameter node");
            assert_eq!(parameter.semantic_form(), "parameter");
            let BodyTerm::Aggregate(parameter_body) = parameter.body() else {
                panic!("the operation parameter has name and level bindings");
            };
            let [MemberTerm::Binding(parameter_name), MemberTerm::Binding(parameter_level)] =
                parameter_body.members.as_slice()
            else {
                panic!("the operation parameter has the exact binder shape");
            };
            let BindingValue::Leaf(LeafTerm::Literal {
                value: fsl_semantics::check::LiteralValue::Text(actual_name),
                ..
            }) = &parameter_name.value
            else {
                panic!("parameter name is text");
            };
            assert_eq!(actual_name, name, "declared operation parameter order");
            let BindingValue::Leaf(LeafTerm::Literal {
                value: fsl_semantics::check::LiteralValue::Integer(actual_level),
                ..
            }) = &parameter_level.value
            else {
                panic!("parameter level is an integer");
            };
            assert_eq!(**actual_level, Integer::from(level as i64));
        }
        assert_eq!(clause.name, "clause");
        let BindingValue::Leaf(LeafTerm::Literal {
            value: fsl_semantics::check::LiteralValue::Text(value),
            ..
        }) = &clause.value
        else {
            panic!("the trailing clause binding is text");
        };
        assert_eq!(value, "reward");

        for other in graph.nodes().filter(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::Function
                && matches!(node.owner(), Some(Owner::Model(owner)) if owner.node().ends_with("/Server/attempt"))
        }) {
            let BodyTerm::Aggregate(other_body) = other.body() else {
                continue;
            };
            if let Some(MemberTerm::Binding(clause)) = other_body.members.last() {
                assert!(!matches!(
                    &clause.value,
                    BindingValue::Leaf(LeafTerm::Literal {
                        value: fsl_semantics::check::LiteralValue::Text(value),
                        ..
                    }) if value == "precondition" || value == "body"
                ), "the reward does not build operation guard/body functions");
            }
        }
    }
}

/// The checked claim `C` of `body`.
fn claim_of(graph: &SourceCheckedGraph) -> &CheckedProbabilisticClaim {
    graph
        .checked()
        .probabilistic_model()
        .claim("C")
        .expect("the claim C checks")
}

/// FR-186-AC-2 (TC-621 step 2): `P95` with the threshold `0.005 s` checks and
/// records `5 ms` (the reward's unit, converted exactly); with `5 m`, a length,
/// it is refused `ill_typed`/`unit-mismatch` naming both dimensions; an
/// integer reward takes a natural-number threshold and refuses a quantity.
#[trace("TC-621", "FR-186-AC-2")]
#[test]
fn a_threshold_converts_within_the_rewards_dimension_and_refuses_another() {
    let p95 = |threshold: &str| service(None, &format!("{LATENCY}\n{}", p95(threshold)));
    for (threshold, recorded) in [("0.005 s", 5), ("5 ms", 5), ("2 s", 2000)] {
        let graph = checked(&p95(threshold));
        let ProbForm::Quantile {
            threshold: bound, ..
        } = &graph
            .checked()
            .probabilistic_model()
            .claim("P95")
            .expect("P95")
            .form()
        else {
            panic!("a quantile");
        };
        assert_eq!(*bound, Bound::AtMost(ratio(recorded, 1)), "{threshold}");
    }
    let graph = checked(&p95("0.0005 s"));
    let ProbForm::Quantile { threshold, .. } = &graph
        .checked()
        .probabilistic_model()
        .claim("P95")
        .expect("P95")
        .form()
    else {
        panic!("a quantile");
    };
    assert_eq!(*threshold, Bound::AtMost(ratio(1, 2)), "a half millisecond");

    let mismatched = p95("5 m");
    assert_eq!(
        located(&mismatched),
        [(Code::IllTyped, Some("unit-mismatch"), "5 m".to_owned())]
    );
    let [ProbabilisticCause::UnitMismatch {
        claim: named,
        threshold,
        reward,
        ..
    }] = &causes(&mismatched)[..]
    else {
        panic!("a unit mismatch: {:?}", causes(&mismatched));
    };
    assert_eq!(
        (named.as_str(), threshold.as_str(), reward.as_str()),
        ("P95", "Length", "Time")
    );

    // An integer reward: a natural number, not a quantity.
    let measure = "accumulate duration from holds(s.phase = Service::Phase::Busy) \
                   until holds(s.phase = Service::Phase::Done) within 10";
    let graph = checked(&service(
        None,
        &claim(&format!("{{ quantile 0.95 of ({measure}) <= 5 }}")),
    ));
    let ProbForm::Quantile { threshold, .. } = &claim_of(&graph).form() else {
        panic!("a quantile");
    };
    assert_eq!(*threshold, Bound::AtMost(ratio(5, 1)));
    let quantity = service(
        None,
        &claim(&format!("{{ quantile 0.95 of ({measure}) <= 5 ms }}")),
    );
    let [ProbabilisticCause::UnitMismatch {
        threshold, reward, ..
    }] = &causes(&quantity)[..]
    else {
        panic!("a unit mismatch: {:?}", causes(&quantity));
    };
    assert_eq!(
        (threshold.as_str(), reward.as_str()),
        ("Time", "dimensionless")
    );
    // A quantity reward with a bare number is ill typed, at the threshold.
    let bare = p95("5");
    assert_eq!(
        located(&bare),
        [(Code::IllTyped, Some("type-mismatch"), "5".to_owned())]
    );
}

/// FR-186 "Events and measures": a comparison's threshold has the type of its
/// measure: a natural number for `steps`, an exact rational in `(0, 1)` for
/// `fraction`, the reward's type for `accumulate`.
#[trace("TC-621", "FR-186-AC-5")]
#[test]
fn a_comparison_threshold_has_the_type_of_its_measure() {
    let steps = "steps from holds(s.phase = Service::Phase::Busy) \
                 until holds(s.phase = Service::Phase::Done) within 5";
    let graph = checked(&service(
        None,
        &claim(&format!("{{ probability >= 0.5 [ {steps} >= 3 ] }}")),
    ));
    let ProbForm::Probability {
        bound,
        event:
            Event::Compare {
                measure: BoundedMeasure::Steps { within, .. },
                bound: compared,
            },
    } = &claim_of(&graph).form()
    else {
        panic!(
            "a probability over compared steps: {:?}",
            claim_of(&graph).form()
        );
    };
    assert_eq!(*bound, Bound::AtLeast(ratio(1, 2)));
    assert_eq!((*within, compared), (5, &Bound::AtLeast(ratio(3, 1))));

    let fraction = format!("fraction holds({IDLE}) over [0, 10]");
    for threshold in [
        "rational(1, 1)",
        "rational(0, 1)",
        "rational(3, 2)",
        "rational(-1, 2)",
    ] {
        let body = service(
            None,
            &claim(&format!(
                "{{ probability >= 0.5 [ {fraction} >= {threshold} ] }}"
            )),
        );
        assert_eq!(
            located(&body),
            [invalid("fraction-bound-out-of-range", threshold)],
            "{threshold}"
        );
    }
    let graph = checked(&service(
        None,
        &claim(&format!(
            "{{ probability >= 0.5 [ {fraction} <= rational(1, 4) ] }}"
        )),
    ));
    let ProbForm::Probability {
        event: Event::Compare { bound, .. },
        ..
    } = &claim_of(&graph).form()
    else {
        panic!("a compared fraction");
    };
    assert_eq!(*bound, Bound::AtMost(ratio(1, 4)));

    // A step count is no rational, and a duration is no step count.
    for threshold in ["rational(1, 2)", "5 ms"] {
        let body = service(
            None,
            &claim(&format!(
                "{{ probability >= 0.5 [ {steps} >= {threshold} ] }}"
            )),
        );
        let found = located(&body);
        assert_eq!(found.len(), 1, "{threshold}: {found:?}");
        assert_eq!(
            (found[0].0, found[0].1, found[0].2.as_str()),
            (Code::IllTyped, Some("type-mismatch"), threshold),
            "{threshold}"
        );
    }
}

/// FR-186 "Events and measures": `accumulate R` names a reward some operation
/// of the subject's model declares, and `weighted by R` names one; a name no
/// operation declares is `missing-name` at the name.
#[trace("TC-621", "FR-186-AC-6")]
#[test]
fn a_reward_a_claim_names_is_one_the_model_declares() {
    let accumulate = |reward: &str| {
        service(
            None,
            &claim(&format!(
                "{{ quantile 0.5 of (accumulate {reward} from holds({IDLE}) \
                 until holds({IDLE}) within 3) <= 4 }}"
            )),
        )
    };
    assert_eq!(
        located(&accumulate("nothing")),
        [(
            Code::MissingDeclaration,
            Some("missing-name"),
            "nothing".to_owned()
        )]
    );
    let graph = checked(&accumulate("duration"));
    let ProbForm::Quantile {
        measure: BoundedMeasure::Accumulate { reward, .. },
        ..
    } = &claim_of(&graph).form()
    else {
        panic!("an accumulate");
    };
    assert_eq!(reward.as_str(), "duration");

    let weighted = |weight: &str| {
        service(
            None,
            &format!(
                "{LATENCY}\n{}",
                claim(&format!(
                    "{{ mean of (fraction holds({IDLE}) over [0, 10] weighted by {weight}) >= 0.5 }}"
                ))
            ),
        )
    };
    let graph = checked(&weighted("latency"));
    let ProbForm::MeanOfFraction { bound, fraction } = &claim_of(&graph).form() else {
        panic!("a mean of a fraction");
    };
    assert_eq!(*bound, Bound::AtLeast(ratio(1, 2)));
    assert_eq!(fraction.window(), 10);
    assert!(matches!(
        fraction.weight().as_ref(),
        Some(Weighting::Reward(ref weight)) if weight.as_str() == "latency"
    ));
    let duration = checked(&weighted("duration"));
    let ProbForm::MeanOfFraction { fraction, .. } = &claim_of(&duration).form() else {
        panic!("a checked duration-weighted fraction");
    };
    assert!(matches!(
        fraction.weight().as_ref(),
        Some(Weighting::Reward(weight)) if weight.as_str() == "duration"
    ));
    assert_eq!(
        located(&weighted("nothing")),
        [(
            Code::MissingDeclaration,
            Some("missing-name"),
            "nothing".to_owned()
        )]
    );
    // FR-186: `delay` is the delay weighting, never a reward lookup; over the
    // untimed service it is ill typed at the `delay` word.
    assert_eq!(
        located(&weighted("delay")),
        [(Code::IllTyped, Some("type-mismatch"), "delay".to_owned())]
    );
    let long_run = |weight: &str| {
        service(
            None,
            &format!(
                "{LATENCY}\n{}",
                claim(&format!(
                    "{{ long_run_fraction holds({IDLE}) weighted by {weight} >= 0.5 }}"
                ))
            ),
        )
    };
    let graph = checked(&long_run("latency"));
    let ProbForm::LongRunFraction { weight, .. } = &claim_of(&graph).form() else {
        panic!("a long-run fraction");
    };
    assert!(matches!(
        weight,
        Some(Weighting::Reward(weight)) if weight.as_str() == "latency"
    ));
    let graph = checked(&long_run("duration"));
    let ProbForm::LongRunFraction { weight, .. } = &claim_of(&graph).form() else {
        panic!("a checked duration-weighted long-run fraction");
    };
    assert!(matches!(
        weight,
        Some(Weighting::Reward(weight)) if weight.as_str() == "duration"
    ));
}

/// FR-186-AC-15: `delay` is a timed weighting, not a reward named `delay`.
#[trace("TC-2168", "TC-2169", "FR-186-AC-15")]
#[test]
fn delay_weighting_is_a_timed_subject_form() {
    let timed = |form: &str| {
        service(
            None,
            &format!(
                "time Service dense unit ms;\nprobabilistic C using tm on Service {OVER} \
                 under Steady on origin {{ {form} }}"
            ),
        )
    };
    let long_run = checked_timed_service(&timed(&format!(
        "long_run_fraction holds({IDLE}) weighted by delay >= 0.5"
    )));
    let ProbForm::LongRunFraction { weight, .. } = &claim_of(&long_run).form() else {
        panic!("a checked long-run fraction");
    };
    assert_eq!(weight, &Some(Weighting::Delay));
    let unweighted =
        checked_timed_service(&timed(&format!("long_run_fraction holds({IDLE}) >= 0.5")));
    assert_ne!(
        facts_of(&long_run, "C").normal_form(),
        facts_of(&unweighted, "C").normal_form()
    );

    let fraction = checked_timed_service(&timed(&format!(
        "probability >= 0.5 [ fraction holds({IDLE}) over [0, 5 ms] \
         weighted by delay <= rational(1, 2) ]"
    )));
    let ProbForm::Probability {
        event:
            Event::Compare {
                measure: BoundedMeasure::Fraction(fraction),
                ..
            },
        ..
    } = &claim_of(&fraction).form()
    else {
        panic!("a checked weighted fraction");
    };
    assert_eq!(fraction.weight(), Some(&Weighting::Delay));

    let untimed = service(
        None,
        &claim(&format!(
            "{{ long_run_fraction holds({IDLE}) weighted by delay >= 0.5 }}"
        )),
    );
    let refusals = refusals_of(&untimed);
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::Probabilistic(cause)
            if matches!(cause.as_ref(), ProbabilisticCause::TimeTypeMismatch { .. })
    ));
    assert_eq!(
        located(&untimed),
        [(Code::IllTyped, Some("type-mismatch"), "delay".to_owned())]
    );
}

/// A reward name declared with two value types on two operations names no
/// one reward: `ambiguous_declaration`/`ambiguous-name` at the name.
#[trace("TC-621", "FR-186-AC-6")]
#[test]
fn a_reward_of_two_value_types_is_ambiguous() {
    let body = service(
        None,
        &format!(
            "{LATENCY}\nreward latency on Server::request = 2;\n{}",
            claim(&format!(
                "{{ quantile 0.5 of (accumulate latency from holds({IDLE}) \
                 until holds({IDLE}) within 3) <= 4 }}"
            ))
        ),
    );
    assert_eq!(
        located(&body),
        [(
            Code::AmbiguousDeclaration,
            Some("ambiguous-name"),
            "latency".to_owned()
        )]
    );
    // The same value type on both operations is one reward.
    let body = service(
        None,
        &format!(
            "{LATENCY}\nreward latency on Server::request = 2 ms;\n{}",
            claim(&format!(
                "{{ quantile 0.5 of (accumulate latency from holds({IDLE}) \
                 until holds({IDLE}) within 3) <= 4 ms }}"
            ))
        ),
    );
    checked(&body);
}

/// A claim's `over` type that resolves to no type refuses at the type, and
/// an accumulated measure compared in an event carries its reward, window and
/// bound.
#[trace("TC-621")]
#[test]
fn an_over_type_resolves_and_an_accumulate_event_compares() {
    let nowhere = service(
        None,
        "probabilistic C using ev on Service over (s: Service::Nowhere) under Steady on origin \
         { probability >= 0.5 [ holds(true) ] }",
    );
    let found = located(&nowhere);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1, Some("missing-name"));
    assert!(found[0].2.contains("Nowhere"), "{found:?}");

    let accumulate =
        format!("accumulate duration from holds({IDLE}) until holds({IDLE}) within 4 <= 7");
    let graph = checked(&service(
        None,
        &claim(&format!("{{ probability >= 0.5 [ {accumulate} ] }}")),
    ));
    let ProbForm::Probability {
        event:
            Event::Compare {
                measure: BoundedMeasure::Accumulate { reward, within, .. },
                bound,
            },
        ..
    } = &claim_of(&graph).form()
    else {
        panic!("a compared accumulate: {:?}", claim_of(&graph).form());
    };
    assert_eq!((reward.as_str(), *within), ("duration", 4));
    assert_eq!(*bound, Bound::AtMost(ratio(7, 1)));
}

/// FR-186-AC-3 (TC-621 step 3): a bounded-profile event with an operator that
/// has no closed interval is refused at operator admission; a nested window
/// checks with the horizon the intervals sum to.
#[trace("TC-621", "FR-186-AC-3")]
#[test]
fn an_unbounded_event_is_refused_and_a_windowed_one_has_its_horizon() {
    let event = |formula: &str| {
        service(
            None,
            &claim(&format!("{{ probability >= 0.99 [ {formula} ] }}")),
        )
    };
    let holds = format!("holds({IDLE})");
    for (formula, at) in [
        (format!("always {holds}"), "always"),
        (format!("eventually[0,100] always {holds}"), "always"),
        (format!("eventually[0,*] {holds}"), "[0,*]"),
    ] {
        assert_eq!(
            located(&event(&formula)),
            [(
                Code::UnsupportedConstruct,
                Some("expression-form"),
                at.to_owned()
            )],
            "{formula}"
        );
    }
    let graph = checked(&event(&format!("eventually[0,100] always[0,10] {holds}")));
    let ProbForm::Probability {
        event: Event::Formula {
            formula, horizon, ..
        },
        ..
    } = &claim_of(&graph).form()
    else {
        panic!("a formula event");
    };
    assert_eq!(*horizon, 110);
    let atom = formula
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, filament_checked::model::temporal::FormulaNode::Holds))
        .expect("one holds atom");
    assert!(
        formula.condition(atom).is_some(),
        "the atom's predicate is typed"
    );
    // A connective of bounded operators sums along the longest path.
    let graph = checked(&event(&format!(
        "eventually[0,7] {holds} and always[0,20] {holds}"
    )));
    let ProbForm::Probability {
        event: Event::Formula { horizon, .. },
        ..
    } = &claim_of(&graph).form()
    else {
        panic!("a formula event");
    };
    assert_eq!(*horizon, 20);
    // `a > b` refuses under every profile.
    let inverted = event(&format!("eventually[5,2] {holds}"));
    assert_eq!(
        located(&inverted),
        [(Code::IllTyped, Some("type-mismatch"), "[5,2]".to_owned())]
    );
    // An unbounded profile admits no event window.
    let inf = service(
        None,
        &format!(
            "probabilistic C using inf on Service {OVER} under Steady on origin \
             {{ probability >= 0.99 [ eventually[0,5] {holds} ] }}"
        ),
    );
    let [ProbabilisticCause::UnboundedEvent { claim: named, .. }] = &causes(&inf)[..] else {
        panic!("an unbounded event: {:?}", causes(&inf));
    };
    assert_eq!(named, "C");
    // The timed profile over this untimed model: `probabilistic_claim_timed_profile_untimed_model`.
}

/// FR-186 "Kind and subject": a claim over a name that is no `model` alias
/// but declares a type is a trace subject, refused `trace-subject`; a name
/// that declares nothing, an unknown profile alias, a profile that is no
/// temporal profile and an unknown workload are `missing-name` or
/// `not-temporal-profile`, each at the name.
#[trace("TC-621", "FR-186-AC-3", "FR-186-AC-6")]
#[test]
fn a_claim_names_a_model_a_temporal_profile_and_a_workload() {
    let trace = service(
        None,
        "record Reading { level: Integer; }\n\
         probabilistic C using ev on Reading under Steady on origin \
         { probability >= 0.9 [ holds(true) ] }",
    );
    assert_eq!(located(&trace), [invalid("trace-subject", "Reading")]);
    assert!(matches!(
        &causes(&trace)[..],
        [ProbabilisticCause::TraceSubject { claim: named, subject, .. }]
            if named == "C" && subject == "Reading"
    ));
    for (written, replacement, at) in [
        ("on Service", "on Nowhere", "Nowhere"),
        ("using ev", "using zz", "zz"),
        ("under Steady", "under Nope", "Nope"),
    ] {
        let source = claim("{ probability >= 0.9 [ holds(true) ] }").replace(written, replacement);
        assert_eq!(
            located(&service(None, &source)),
            [(
                Code::MissingDeclaration,
                Some("missing-name"),
                at.to_owned()
            )],
            "{replacement}"
        );
    }
    let not_temporal =
        claim("{ probability >= 0.9 [ holds(true) ] }").replace("using ev", "using v");
    assert_eq!(
        located(&service(None, &not_temporal)),
        [invalid("not-temporal-profile", "v")]
    );
}

/// FR-186-AC-3 (TC-621 step 3): a workload declared on another model than the
/// claim's subject is refused `foreign-workload` naming the workload and its
/// model; a workload of the subject's own model checks, and the checked claim
/// reads back its model.
#[trace("TC-621", "FR-186-AC-3")]
#[test]
fn a_workload_of_another_model_is_foreign() {
    let selection = other_model();
    let weights =
        "{ weight Server::request = 1; weight Server::attempt = 1; weight Server::reset = 1; }";
    let foreign_claim = |workload: &str| {
        format!(
            "probabilistic NoFault using ev on Other over (s: Other::Server) \
             under {workload} on origin \
             {{ probability >= 0.9 [ holds(s.phase = Other::Phase::Idle) ] }}"
        )
    };
    let body = |workload: &str| {
        let declarations = service(
            None,
            &format!(
                "workload Throttle on Service {weights}\nworkload Calm on Other {weights}\n{}",
                foreign_claim(workload)
            ),
        )
        .replace("random Server::", "random Service::Server::")
        .replace("on Server::attempt =", "on Service::Server::attempt =");
        format!("{selection}\n{declarations}")
    };
    let foreign = body("Throttle");
    assert_eq!(located(&foreign), [invalid("foreign-workload", "Throttle")]);
    let [ProbabilisticCause::ForeignWorkload {
        claim: named,
        workload,
        model,
        ..
    }] = &causes(&foreign)[..]
    else {
        panic!("a foreign workload: {:?}", causes(&foreign));
    };
    assert_eq!(
        (named.as_str(), workload.as_str(), model.as_str()),
        ("NoFault", "Throttle", "Service")
    );
    let graph = checked(&body("Calm"));
    let checked_claim = graph
        .checked()
        .probabilistic_model()
        .claim("NoFault")
        .expect("NoFault checks");
    assert_eq!(
        checked_claim.scheduler(),
        &ProbScheduler::Workload("Calm".to_owned())
    );
    assert_eq!(checked_claim.subject().alias, "Other");
    assert_eq!(checked_claim.subject().package.identity, OTHER);
}

/// FR-186-AC-3 (TC-621 step 3): `under every scheduler fair weak ...` checks
/// and carries its fairness set, each constraint with its kind, operation and
/// granularity; a repeated constraint joins the set once; an operation of no
/// model refuses `missing-name`.
#[trace("TC-621", "FR-186-AC-3", "FR-186-AC-6")]
#[test]
fn every_scheduler_carries_its_fairness_set() {
    let every = |fairness: &str| {
        service(
            None,
            &format!(
                "probabilistic C using ev on Service {OVER} \
                 under every scheduler {fairness} on origin \
                 {{ probability >= 0.9 [ holds({IDLE}) ] }}"
            ),
        )
    };
    let graph = checked(&every(
        "fair weak Server::attempt fair strong each Server::reset fair weak Server::attempt",
    ));
    let found = claim_of(&graph);
    assert_eq!(found.scheduler(), &ProbScheduler::Every);
    let set: Vec<(String, String, String)> = found
        .fairness()
        .iter()
        .map(|constraint| {
            (
                format!("{:?}", constraint.kind()),
                constraint.operation().name().to_owned(),
                format!("{:?}", constraint.granularity()),
            )
        })
        .collect();
    assert_eq!(
        set,
        [
            ("Weak".to_owned(), "attempt".to_owned(), "Whole".to_owned()),
            ("Strong".to_owned(), "reset".to_owned(), "Each".to_owned()),
        ]
    );
    let bare = checked(&every(""));
    assert!(claim_of(&bare).fairness().is_empty());
    assert_eq!(claim_of(&bare).scheduler(), &ProbScheduler::Every);
    assert_eq!(
        located(&every("fair weak Server::nothing")),
        [(
            Code::MissingDeclaration,
            Some("missing-name"),
            "Server::nothing".to_owned()
        )]
    );
}

/// A claim's state predicate is a Boolean clause over its `over` parameter,
/// located at its own text: a name the claim does not bind, a predicate that
/// is no Boolean and a claim with no `over` all refuse there.
#[trace("TC-621")]
#[test]
fn a_predicate_is_a_boolean_clause_over_the_over_parameter() {
    let predicate = |text: &str| {
        service(
            None,
            &claim(&format!("{{ probability >= 0.9 [ holds({text}) ] }}")),
        )
    };
    let graph = checked(&predicate(IDLE));
    let ProbForm::Probability {
        event: Event::Formula { formula, .. },
        ..
    } = &claim_of(&graph).form()
    else {
        panic!("a formula event");
    };
    let condition = formula
        .condition(0)
        .or_else(|| formula.condition(1))
        .expect("the atom");
    assert!(condition.slots() >= 1);
    let found = located(&predicate("t.phase = Service::Phase::Idle"));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(
        (found[0].0, found[0].1),
        (Code::MissingDeclaration, Some("missing-name"))
    );
    let found = located(&predicate("s.attempts"));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(
        (found[0].0, found[0].2.as_str()),
        (Code::IllTyped, "s.attempts")
    );
    let no_over = service(
        None,
        &format!(
            "probabilistic C using ev on Service under Steady on origin \
             {{ probability >= 0.9 [ holds({IDLE}) ] }}"
        ),
    );
    let found = located(&no_over);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1, Some("missing-name"));
}

/// FR-195-AC-7: expected elapsed over an untimed model is ill typed at its
/// time quantity.
#[trace("TC-2168", "FR-186-AC-11")]
#[test]
fn expected_elapsed_untimed_is_ill_typed() {
    let body = format!("{{ expected elapsed until holds({IDLE}) <= 3 ms }}");
    assert_eq!(
        located(&service(None, &claim(&body))),
        [(Code::IllTyped, Some("type-mismatch"), "3 ms".to_owned())]
    );
}

/// FR-186-AC-11: an elapsed measure over an untimed model is ill typed at
/// the measure.
#[trace("TC-2168", "FR-186-AC-11")]
#[test]
fn elapsed_untimed_is_ill_typed() {
    let a = format!("holds({IDLE})");
    let measure = format!("elapsed from {a} until {a} within 5");
    let body = format!("{{ probability >= 0.5 [ {measure} >= 3 ] }}");
    assert_eq!(
        located(&service(None, &claim(&body))),
        [(Code::IllTyped, Some("type-mismatch"), measure)]
    );
}

/// FR-186-AC-11: a time quantity in a measure window over an untimed model is
/// ill typed at the quantity.
#[trace("TC-2168", "FR-186-AC-11")]
#[test]
fn timed_window_untimed_is_ill_typed() {
    let a = format!("holds({IDLE})");
    let body = format!("{{ probability >= 0.5 [ steps from {a} until {a} within 5 ms >= 3 ] }}");
    assert_eq!(
        located(&service(None, &claim(&body))),
        [(Code::IllTyped, Some("type-mismatch"), "5 ms".to_owned())]
    );
}

/// FR-186-AC-12: expected elapsed, elapsed measures and timed measure windows
/// check against a dense timed subject and retain their time-unit bounds.
#[trace("TC-2169", "FR-186-AC-12")]
#[test]
fn elapsed_timed_checks() {
    let a = format!("holds({IDLE})");
    let timed = "time Service dense unit ms;";
    let source = |form: &str| {
        service(
            None,
            &format!(
                "{timed}\nprobabilistic C using tm on Service {OVER} under Steady \
                 on origin {{ {form} }}"
            ),
        )
    };

    let expected = checked_timed_service(&source(&format!("expected elapsed until {a} <= 3 ms")));
    let ProbForm::MeanTime { bound, .. } = &claim_of(&expected).form() else {
        panic!(
            "a checked mean-time claim: {:?}",
            claim_of(&expected).form()
        );
    };
    assert_eq!(bound, &Bound::AtMost(ratio(3, 1)));

    let elapsed = checked_timed_service(&source(&format!(
        "probability >= 0.5 [ elapsed from {a} until {a} within 5 ms >= 1 ms ]"
    )));
    let ProbForm::Probability {
        event:
            Event::Compare {
                measure: BoundedMeasure::Elapsed { within, .. },
                ..
            },
        ..
    } = &claim_of(&elapsed).form()
    else {
        panic!("an elapsed measure: {:?}", claim_of(&elapsed).form());
    };
    assert_eq!(within, &ratio(5, 1));

    let window = checked_timed_service(&source(&format!(
        "probability >= 0.5 [ steps from {a} until {a} within 5 ms >= 1 ]"
    )));
    let ProbForm::Probability {
        event:
            Event::Compare {
                measure: BoundedMeasure::Steps { timed_within, .. },
                ..
            },
        ..
    } = &claim_of(&window).form()
    else {
        panic!("a time-valued steps window: {:?}", claim_of(&window).form());
    };
    assert_eq!(timed_within, &Some(ratio(5, 1)));
}

/// FR-186-AC-16: an elapsed quantile keeps its elapsed measure and rejects
/// a unitless threshold or an elapsed form over an untimed subject.
#[trace("TC-2168", "TC-2169", "FR-186-AC-16")]
#[test]
fn elapsed_quantile_uses_the_timed_measure_form() {
    let from = format!("holds({IDLE})");
    let until = format!("holds({})", phase("Done"));
    let source = |form: &str| {
        service(
            None,
            &format!(
                "time Service dense unit ms;\nprobabilistic C using tm on Service {OVER} \
                 under Steady on origin {{ {form} }}"
            ),
        )
    };
    let form = format!("quantile 0.5 of (elapsed from {from} until {until} within 5 ms) <= 3 ms");
    let graph = checked_timed_service(&source(&form));
    let ProbForm::Quantile {
        q,
        measure: BoundedMeasure::Elapsed { within, .. },
        threshold,
    } = &claim_of(&graph).form()
    else {
        panic!("an elapsed quantile: {:?}", claim_of(&graph).form());
    };
    assert_eq!(*q, ratio(1, 2));
    assert_eq!(*within, ratio(5, 1));
    assert_eq!(*threshold, Bound::AtMost(ratio(3, 1)));

    let unitless = form.replace("<= 3 ms", "<= 3");
    assert_eq!(
        located_over(&timed_service_document(), &source(&unitless)),
        [(Code::IllTyped, Some("type-mismatch"), "3".to_owned())]
    );
    let untimed = service(
        None,
        &claim(&format!(
            "{{ quantile 0.5 of (elapsed from {from} until {until} within 5) <= 3 ms }}"
        )),
    );
    let measure = format!("elapsed from {from} until {until} within 5");
    assert_eq!(
        located(&untimed),
        [(Code::IllTyped, Some("type-mismatch"), measure)]
    );
}

/// A claim `C` `using` the profile `profile`, `on origin`, over `Service`'s
/// `Server`, under `scheduler` and with `confidence`.
fn exact_claim(profile: &str, scheduler: &str, confidence: &str, body: &str) -> String {
    service(
        None,
        &format!(
            "{LATENCY}\nprobabilistic C using {profile} on Service {OVER} under {scheduler} \
             on origin {confidence} {{ {body} }}"
        ),
    )
}

const CONFIDENT: &str = "with alpha 0.01, beta 0.01, indifference 0.002";

fn done() -> String {
    phase("Done")
}

/// Checks FR-195-AC-1 (TC-630 step 1): `probability >= 0.99 [eventually holds(..)]`
/// under the infinite-trace profile and every scheduler checks as
/// `Reach{AtLeast(99/100), Eventually}`, with `fair strong Server::attempt` it
/// records the fairness set, and the two have distinct normal forms; a
/// `holds(A) until holds(B)` event and an `always holds(P)` event check as
/// `Until` and `Always` under a workload.
#[trace("TC-630", "FR-195-AC-1")]
#[test]
fn an_unbounded_event_under_the_infinite_profile_is_a_reach_form() {
    let terminates = checked(&exact_claim(
        "inf",
        "every scheduler",
        "",
        &format!("probability >= 0.99 [ eventually holds({IDLE}) ]"),
    ));
    let terminates_graph = terminates;
    let terminates = claim_of(&terminates_graph);
    let ProbForm::Reach { bound, target } = &terminates.form() else {
        panic!("a reach form: {:?}", terminates.form());
    };
    assert_eq!(*bound, Bound::AtLeast(ratio(99, 100)));
    assert!(matches!(target, ReachTarget::Eventually(_)));
    assert_eq!(terminates.scheduler(), &ProbScheduler::Every);
    assert!(terminates.fairness().is_empty());

    let fair = checked(&exact_claim(
        "inf",
        "every scheduler fair strong Server::attempt",
        "",
        &format!("probability >= 0.99 [ eventually holds({IDLE}) ]"),
    ));
    let fair_graph = fair;
    let fair = claim_of(&fair_graph);
    assert!(matches!(
        fair.form(),
        ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        }
    ));
    let [constraint] = fair.fairness() else {
        panic!("one fairness constraint: {:?}", fair.fairness());
    };
    assert_eq!(
        (
            format!("{:?}", constraint.kind()),
            constraint.operation().name()
        ),
        ("Strong".to_owned(), "attempt")
    );
    assert_ne!(
        facts_of(&terminates_graph, "C").normal_form(),
        facts_of(&fair_graph, "C").normal_form()
    );

    let until = checked(&exact_claim(
        "inf",
        "Steady",
        "",
        &format!(
            "probability >= 0.95 [ holds(not ({})) until holds({}) ]",
            done(),
            done()
        ),
    ));
    let until = claim_of(&until);
    let ProbForm::Reach { bound, target } = &until.form() else {
        panic!("a reach form: {:?}", until.form());
    };
    assert_eq!(*bound, Bound::AtLeast(ratio(19, 20)));
    assert!(matches!(target, ReachTarget::Until(_, _)));

    let always = checked(&exact_claim(
        "inf",
        "Steady",
        "",
        &format!("probability <= 0.5 [ always holds({IDLE}) ]"),
    ));
    let always = claim_of(&always);
    let ProbForm::Reach { bound, target } = &always.form() else {
        panic!("a reach form: {:?}", always.form());
    };
    assert_eq!(*bound, Bound::AtMost(ratio(1, 2)));
    assert!(matches!(target, ReachTarget::Always(_)));
}

/// Checks FR-195-AC-1 (TC-630 step 1): a temporal operator, or a constant, where a
/// reachability event needs a `holds(P)` state predicate is refused
/// `not-state-predicate` at the operand; other events under the
/// infinite-trace profile stay unbounded; a bounded profile rejects an
/// interval-less operator at operator admission.
#[trace("TC-630", "FR-195-AC-1")]
#[test]
fn a_reach_operand_must_be_a_state_predicate() {
    let holds = format!("holds({IDLE})");
    let refused = |profile: &str, formula: &str| {
        located(&exact_claim(
            profile,
            "Steady",
            "",
            &format!("probability >= 0.9 [ {formula} ]"),
        ))
    };
    for (formula, at) in [
        (
            format!("eventually eventually {holds}"),
            format!("eventually {holds}"),
        ),
        (
            format!("{holds} until eventually {holds}"),
            format!("eventually {holds}"),
        ),
        (format!("always not {holds}"), format!("not {holds}")),
        ("eventually true".to_owned(), "true".to_owned()),
    ] {
        assert_eq!(
            refused("inf", &formula),
            [invalid("not-state-predicate", &at)],
            "{formula}"
        );
    }
    assert_eq!(
        refused("inf", &format!("eventually[0,5] {holds}")),
        [invalid(
            "unbounded-event",
            &format!("eventually[0,5] {holds}")
        )]
    );
    assert_eq!(
        refused("inf", &format!("{holds} and eventually {holds}")),
        [invalid(
            "unbounded-event",
            &format!("{holds} and eventually {holds}")
        )]
    );
    assert_eq!(
        refused("ev", &format!("eventually {holds}")),
        [(
            Code::UnsupportedConstruct,
            Some("expression-form"),
            "eventually".to_owned()
        )]
    );
}

/// Checks FR-195-AC-2 (TC-630 step 2): `expected accumulate R until holds(B) <= c`
/// checks as `ExpectedReward` with a threshold that is a rational for an
/// integer reward and a quantity in the reward's unit for a quantity reward;
/// a quantity of another dimension, a quantity for an integer reward and an
/// unknown reward are refused.
#[trace("TC-630", "FR-195-AC-2")]
#[test]
fn an_expected_reward_claim_is_typed_by_its_rewards_unit() {
    let expected = |body: &str| exact_claim("ev", "Steady", "", body);
    let target = format!("holds({IDLE} or {})", done());
    let graph = checked(&expected(&format!(
        "expected accumulate duration until {target} <= rational(6, 5)"
    )));
    let claim = claim_of(&graph);
    let ProbForm::ExpectedReward {
        bound,
        reward,
        until,
    } = &claim.form()
    else {
        panic!("an expected reward: {:?}", claim.form());
    };
    assert_eq!(*bound, Bound::AtMost(ratio(6, 5)));
    assert_eq!(reward.as_str(), "duration");
    assert!(until.slots() >= 1, "the over parameter is bound");
    assert!(claim.confidence().is_none());

    let whole = checked(&expected(&format!(
        "expected accumulate duration until {target} >= 3"
    )));
    assert!(matches!(
        claim_of(&whole).form(),
        ProbForm::ExpectedReward {
            bound: Bound::AtLeast(ref found),
            ..
        } if *found == ratio(3, 1)
    ));

    let quantity = checked(&expected(&format!(
        "expected accumulate latency until {target} <= 0.005 s"
    )));
    assert!(matches!(
        claim_of(&quantity).form(),
        ProbForm::ExpectedReward {
            bound: Bound::AtMost(ref found),
            ..
        } if *found == ratio(5, 1)
    ));

    assert_eq!(
        located(&expected(&format!(
            "expected accumulate latency until {target} <= 5 m"
        ))),
        [(Code::IllTyped, Some("unit-mismatch"), "5 m".to_owned())]
    );
    assert_eq!(
        located(&expected(&format!(
            "expected accumulate duration until {target} <= 5 ms"
        ))),
        [(Code::IllTyped, Some("unit-mismatch"), "5 ms".to_owned())]
    );
    assert_eq!(
        located(&expected(&format!(
            "expected accumulate nothing until {target} <= 3"
        ))),
        [(
            Code::MissingDeclaration,
            Some("missing-name"),
            "nothing".to_owned()
        )]
    );
    // `expected elapsed` over this untimed model: `time_forms_over_an_untimed_model_are_ill_typed`.
}

/// Checks FR-195-AC-3 (TC-630 step 3): `exact_only` is true for a reachability form,
/// an expected reward, a claim under every scheduler and a claim with no
/// confidence parameters, each alone, and false for a bounded event under a
/// workload with its confidence parameters.
#[trace("TC-630", "FR-195-AC-3")]
#[test]
fn exact_only_marks_the_claims_only_exact_evidence_decides() {
    let bounded = format!("probability >= 0.99 [ always[0,10] holds({IDLE}) ]");
    let reach = format!("probability >= 0.99 [ eventually holds({IDLE}) ]");
    let expected = format!("expected accumulate duration until holds({IDLE}) <= 3");
    for (case, source, only) in [
        (
            "P95 with its confidence under a workload",
            service(None, &format!("{LATENCY}\n{}", p95("5 ms"))),
            false,
        ),
        (
            "P95 with no confidence",
            service(
                None,
                &format!(
                    "{LATENCY}\n{}",
                    p95("5 ms")
                        .replace(", indifference 0.01", "")
                        .replace("with alpha 0.01, beta 0.01", "")
                ),
            ),
            true,
        ),
        (
            "a bounded event under every scheduler",
            exact_claim("ev", "every scheduler", CONFIDENT, &bounded),
            true,
        ),
        (
            "a bounded event with no confidence",
            exact_claim("ev", "Steady", "", &bounded),
            true,
        ),
        (
            "a reach form alone",
            exact_claim("inf", "Steady", CONFIDENT, &reach),
            true,
        ),
        (
            "an expected reward alone",
            exact_claim("ev", "Steady", CONFIDENT, &expected),
            true,
        ),
    ] {
        let graph = checked(&source);
        let found = graph
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == if case.starts_with("P95") { "P95" } else { "C" })
            .unwrap_or_else(|| panic!("{case}: the claim checks"));
        assert_eq!(claim_exact_only(found), only, "{case}");
    }
}

/// Checks FR-195-AC-1, AC-2 and FR-186 "Normal form": the obligation identity of an
/// exact-only claim binds its form: `eventually`, `until` and `always` of
/// one predicate, a different predicate, and two expected rewards that differ
/// only in the reward are six different claims.
#[trace("TC-630", "FR-195-AC-1")]
#[test]
fn exact_only_forms_have_distinct_normal_forms() {
    let idle = format!("holds({IDLE})");
    let done = format!("holds({})", done());
    let claim = |name: &str, body: &str| {
        format!(
            "probabilistic {name} using inf on Service {OVER} under Steady on origin \
             {{ {body} }}"
        )
    };
    let source = service(
        None,
        &[
            LATENCY.to_owned(),
            claim(
                "Eventually",
                &format!("probability >= 0.9 [ eventually {idle} ]"),
            ),
            claim("Always", &format!("probability >= 0.9 [ always {idle} ]")),
            claim(
                "Until",
                &format!("probability >= 0.9 [ {idle} until {done} ]"),
            ),
            claim(
                "Other",
                &format!("probability >= 0.9 [ eventually {done} ]"),
            ),
            claim(
                "Cost",
                &format!("expected accumulate duration until {idle} <= 3"),
            ),
            claim(
                "Latency",
                &format!("expected accumulate latency until {idle} <= 3 ms"),
            ),
        ]
        .join("\n"),
    );
    let graph = checked(&source);
    let forms: Vec<_> = ["Eventually", "Always", "Until", "Other", "Cost", "Latency"]
        .iter()
        .map(|name| facts_of(&graph, name).normal_form().cloned())
        .collect();
    for (at, form) in forms.iter().enumerate() {
        for other in &forms[at + 1..] {
            assert_ne!(form, other);
        }
    }
}

/// FR-186-AC-4 (TC-621 step 4): the claim's normal form binds the subject,
/// the profile, the form, the scheduler, its fairness set, the `over` type and
/// the stated confidence, and nothing else: claims that differ in any of those
/// have distinct normal forms, and claims that differ only in their name, the
/// spacing, the commutation of an equality, the `over` binder's name or the
/// order a workload's weights are written in have equal ones.
#[trace("TC-621", "FR-186-AC-4")]
#[test]
fn the_normal_form_binds_what_the_claim_asserts() {
    const BURST: &str = "workload Burst on Service { weight Server::request = 3; \
                         weight Server::attempt = 1; weight Server::reset = 1; }";
    const BURST_REORDERED: &str = "workload Burst on Service { weight Server::reset = 1; \
                         weight Server::attempt = 1; weight Server::request = 3; }";
    let source = |name: &str, header: &str, scheduler: &str, confidence: &str, body: &str| {
        service(
            None,
            &format!(
                "{BURST}\nprobabilistic {name} using {header} on Service {OVER} \
                 under {scheduler} on origin {confidence} {{ {body} }}"
            ),
        )
    };
    const WITH: &str = "with alpha 0.01, beta 0.01, indifference 0.0005";
    let event = format!("probability >= 0.999 [ always[0,1000] holds({IDLE}) ]");
    let form = |header: &str, scheduler: &str, confidence: &str, body: &str| {
        let graph = checked(&source("C", header, scheduler, confidence, body));
        facts_of(&graph, "C")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes()
            .to_vec()
    };
    let base = form("ev", "Steady", WITH, &event);
    let variants = [
        (
            "alpha 0.05",
            form(
                "ev",
                "Steady",
                "with alpha 0.05, beta 0.01, indifference 0.0005",
                &event,
            ),
        ),
        (
            "beta",
            form(
                "ev",
                "Steady",
                "with alpha 0.01, beta 0.02, indifference 0.0005",
                &event,
            ),
        ),
        (
            "indifference",
            form(
                "ev",
                "Steady",
                "with alpha 0.01, beta 0.01, indifference 0.0004",
                &event,
            ),
        ),
        ("no confidence", form("ev", "Steady", "", &event)),
        ("workload Burst", form("ev", "Burst", WITH, &event)),
        (
            "every scheduler",
            form("ev", "every scheduler", WITH, &event),
        ),
        (
            "weak fairness",
            form(
                "ev",
                "every scheduler fair weak Server::attempt",
                WITH,
                &event,
            ),
        ),
        (
            "strong fairness",
            form(
                "ev",
                "every scheduler fair strong Server::attempt",
                WITH,
                &event,
            ),
        ),
        (
            "each-granular fairness",
            form(
                "ev",
                "every scheduler fair weak each Server::attempt",
                WITH,
                &event,
            ),
        ),
        (
            "weaker threshold",
            form("ev", "Steady", WITH, &event.replace("0.999", "0.99")),
        ),
        (
            "at most",
            form("ev", "Steady", WITH, &event.replace(">=", "<=")),
        ),
        (
            "window",
            form("ev", "Steady", WITH, &event.replace("1000", "999")),
        ),
        (
            "predicate",
            form("ev", "Steady", WITH, &event.replace("Idle", "Busy")),
        ),
        (
            "another form",
            form(
                "ev",
                "Steady",
                WITH,
                &format!("long_run_fraction holds({IDLE}) >= 0.999"),
            ),
        ),
    ];
    for (name, found) in &variants {
        assert_ne!(*found, base, "{name} is another claim");
    }
    for (index, (first, one)) in variants.iter().enumerate() {
        for (second, other) in &variants[index + 1..] {
            assert_ne!(one, other, "{first} and {second} are distinct claims");
        }
    }
    // The profile is part of the normal form: the same long-run claim under
    // the event-position and the infinite-trace profile.
    let long_run = format!("long_run_fraction holds({IDLE}) >= 0.999");
    assert_ne!(
        form("ev", "Steady", WITH, &long_run),
        form("inf", "Steady", WITH, &long_run)
    );
    // The name, the spacing and a commuted equality bind nothing.
    let renamed = checked(&source(
        "Renamed",
        "ev",
        "Steady",
        WITH,
        "probability   >=  0.999 [ always[0,1000]   holds(Service::Phase::Idle = s.phase) ]",
    ));
    assert_eq!(
        facts_of(&renamed, "Renamed")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes(),
        &base[..]
    );
    // A commuted equality in a predicate that is no formula atom: the
    // predicate's own normal form is what is bound.
    let commuted = |predicate: &str| {
        let graph = checked(&service(
            None,
            &claim(&format!(
                "{{ long_run_fraction holds({predicate}) >= 0.999 }}"
            )),
        ));
        facts_of(&graph, "C")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes()
            .to_vec()
    };
    assert_eq!(commuted(IDLE), commuted("Service::Phase::Idle = s.phase"));
    assert_ne!(commuted(IDLE), commuted("s.phase = Service::Phase::Busy"));
    // The `over` binder's name is not content.
    let renamed_binder = checked(&service(
        None,
        "probabilistic C using ev on Service over (t: Service::Server) \
         under Steady on origin { long_run_fraction holds(t.phase = Service::Phase::Idle) \
         >= 0.999 }",
    ));
    assert_eq!(
        facts_of(&renamed_binder, "C")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes(),
        commuted(IDLE).as_slice()
    );
    // The order a workload's weights are written in is not content.
    let burst = |declaration: &str| {
        let graph = checked(&service(
            None,
            &format!(
                "{declaration}\nprobabilistic C using ev on Service {OVER} under Burst \
                 on origin {{ long_run_fraction holds({IDLE}) >= 0.999 }}"
            ),
        ));
        facts_of(&graph, "C")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes()
            .to_vec()
    };
    assert_eq!(burst(BURST), burst(BURST_REORDERED));
    assert_ne!(
        burst(BURST),
        burst(&BURST.replace("request = 3", "request = 4"))
    );
    // Only the subject differs, or only the `over` binding.
    let subject = |model: &str| {
        let selection = other_model();
        let declarations = service(
            None,
            &format!(
                "probabilistic C using ev on {model} under every scheduler on origin \
                 {{ probability >= 0.9 [ holds(true) ] }}"
            ),
        )
        .replace("random Server::", "random Service::Server::")
        .replace("on Server::attempt =", "on Service::Server::attempt =");
        let graph = checked(&format!("{selection}\n{declarations}"));
        facts_of(&graph, "C")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes()
            .to_vec()
    };
    assert_ne!(subject("Service"), subject("Other"));
    let over = |binding: &str| {
        let graph = checked(&service(
            None,
            &format!(
                "probabilistic C using ev on Service {binding} under Steady on origin \
                 {{ probability >= 0.9 [ holds(true) ] }}"
            ),
        ));
        facts_of(&graph, "C")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes()
            .to_vec()
    };
    assert_ne!(over(OVER), over(""));
}

/// FR-186-AC-4 (TC-621 step 4): a fairness set written in another order, a
/// reward declared on its operations in another order and two declarations of
/// equal content each keep one normal form; a claim that differs only in its
/// `over` type has another.
#[trace("TC-621", "FR-186-AC-4")]
#[test]
fn the_normal_form_ignores_declaration_order_and_binds_the_over_type() {
    let normal_form = |extra: &str, body: &str| {
        let graph = checked(&service(None, &format!("{extra}\n{body}")));
        facts_of(&graph, "C")
            .normal_form()
            .as_ref()
            .expect("source normal form")
            .as_bytes()
            .to_vec()
    };
    let fair = |fairness: &str| {
        normal_form(
            "",
            &format!(
                "probabilistic C using ev on Service {OVER} under every scheduler {fairness} \
                 on origin {{ probability >= 0.9 [ holds({IDLE}) ] }}"
            ),
        )
    };
    let forward = fair("fair weak Server::attempt fair strong each Server::reset");
    assert_eq!(
        forward,
        fair("fair strong each Server::reset fair weak Server::attempt")
    );
    assert_ne!(forward, fair("fair weak Server::attempt"));

    let accumulate = claim(&format!(
        "{{ quantile 0.5 of (accumulate latency from holds({IDLE}) until holds({IDLE}) \
         within 3) <= 4 ms }}"
    ));
    let rewards =
        |first: &str, second: &str| normal_form(&format!("{first}\n{second}"), &accumulate);
    let on_attempt = "reward latency on Server::attempt = 1 ms;";
    let on_request = "reward latency on Server::request = 2 ms;";
    assert_eq!(
        rewards(on_attempt, on_request),
        rewards(on_request, on_attempt)
    );
    assert_ne!(
        rewards(on_attempt, on_request),
        rewards(on_attempt, "reward other on Server::reset = 1;")
    );

    // Two declarations of equal content, in one unit.
    let graph = checked(&service(
        None,
        &format!(
            "{}\n{}",
            claim("{ probability >= 0.9 [ holds(true) ] }"),
            claim("{ probability >= 0.9 [ holds(true) ] }")
                .replace("probabilistic C", "probabilistic D"),
        ),
    ));
    let _model = graph.checked().probabilistic_model();
    assert_eq!(
        facts_of(&graph, "C").normal_form(),
        facts_of(&graph, "D").normal_form()
    );

    // Only the `over` type differs: `Server` and `Client` are two object
    // types of the one model.
    let over = |object: &str| {
        normal_form(
            "",
            &format!(
                "probabilistic C using ev on Service over (s: Service::{object}) \
                 under Steady on origin {{ probability >= 0.9 [ holds(true) ] }}"
            ),
        )
    };
    assert_ne!(over("Server"), over("Client"));
}

/// FR-186 "Events and measures": `accumulate R` names a reward of the
/// subject's own model: a reward only another model declares is
/// `missing-name`.
#[trace("TC-621")]
#[test]
fn a_reward_declared_only_by_another_model_is_not_the_subjects() {
    let selection = other_model();
    let weights =
        "{ weight Server::request = 1; weight Server::attempt = 1; weight Server::reset = 1; }";
    let declarations = service(
        None,
        &format!(
            "workload Calm on Other {weights}\n\
             probabilistic C using ev on Other over (s: Other::Server) under Calm on origin \
             {{ quantile 0.5 of (accumulate duration from holds(s.phase = Other::Phase::Idle) \
             until holds(s.phase = Other::Phase::Idle) within 3) <= 4 }}"
        ),
    )
    .replace("random Server::", "random Service::Server::")
    .replace("on Server::attempt =", "on Service::Server::attempt =");
    assert_eq!(
        located(&format!("{selection}\n{declarations}")),
        [(
            Code::MissingDeclaration,
            Some("missing-name"),
            "duration".to_owned()
        )]
    );
}

/// An event whose interval bounds sum past `u64` is refused with the limit
/// refusal, located at the operator whose interval overflowed the sum.
#[trace("TC-621", "FR-186-AC-5")]
#[test]
fn an_event_horizon_past_u64_is_refused_at_its_operator() {
    let huge = "9223372036854775808";
    let body = service(
        None,
        &claim(&format!(
            "{{ probability >= 0.9 [ eventually[0,{huge}] eventually[0,{huge}] holds({IDLE}) ] }}"
        )),
    );
    let found = located(&body);
    assert_eq!(
        found,
        [(
            Code::StageLimitExceeded,
            Some("work-budget-exceeded"),
            "eventually".to_owned()
        )]
    );
}

/// An `over` parameter must be of an object type of the model; a threshold
/// that is not a literal is refused as such.
#[trace("TC-621", "FR-186-AC-5")]
#[test]
fn an_over_type_and_a_threshold_have_their_required_shape() {
    let scalar = service(
        None,
        "probabilistic C using ev on Service over (n: Integer) under Steady on origin \
         { probability >= 0.5 [ holds(true) ] }",
    );
    assert_eq!(located(&scalar), [invalid("over-not-object-type", "n")]);
    let steps = "steps from holds(s.phase = Service::Phase::Busy) \
                 until holds(s.phase = Service::Phase::Done) within 5";
    let body = service(
        None,
        &claim(&format!("{{ probability >= 0.5 [ {steps} >= 1 + 2 ] }}")),
    );
    assert_eq!(
        located(&body),
        [(Code::IllTyped, Some("type-mismatch"), "1 + 2".to_owned())]
    );
    assert!(matches!(
        &causes(&body)[..],
        [ProbabilisticCause::ThresholdNotLiteral { .. }]
    ));
}

/// FR-186 "Thresholds": a probability threshold, quantile level, mean
/// threshold or long-run threshold of 0 or 1 refuses `qualitative-threshold`
/// at the threshold, in every notation an exact value is written in. That is
/// FR-186-AC-2's `probability >= 1 [E]` and `probability >= 0 [E]`.
#[trace("TC-621", "FR-186-AC-2")]
#[test]
fn a_threshold_of_zero_or_one_refuses_qualitative() {
    for (body, at) in [
        ("{ probability >= 1 [ holds(true) ] }", "1"),
        ("{ probability >= 0 [ holds(true) ] }", "0"),
        ("{ probability <= 1.0 [ holds(true) ] }", "1.0"),
        (
            "{ probability >= rational(3, 3) [ holds(true) ] }",
            "rational(3, 3)",
        ),
        (
            "{ probability >= decimal(10, 1) [ holds(true) ] }",
            "decimal(10, 1)",
        ),
        (
            "{ quantile 1 of (steps from holds(a) until holds(b) within 5) <= 3 }",
            "1",
        ),
        ("{ mean of (fraction holds(a) over [0, 5]) >= 0 }", "0"),
        ("{ long_run_fraction holds(a) >= 1 }", "1"),
    ] {
        let source = claim(body);
        assert_eq!(
            located(&service(None, &source)),
            [invalid("qualitative-threshold", at)],
            "{body}"
        );
    }
}

/// FR-186 "Confidence parameters": a clause that states one or two of the
/// three, or one twice, refuses `partial-confidence`; one that states none,
/// or all three once, is not refused for it (FR-186-AC-4).
#[trace("TC-621", "FR-186-AC-4")]
#[test]
fn a_confidence_clause_states_all_three_parameters_once_or_none() {
    let lone = claim("with alpha 0.01 { probability >= 0.999 [ holds(true) ] }");
    assert_eq!(
        located(&service(None, &lone)),
        [
            invalid("partial-confidence", "alpha 0.01"),
            invalid("partial-confidence", "alpha 0.01"),
        ]
    );
    let repeated = claim(
        "with alpha 0.01, alpha 0.05, beta 0.01, indifference 0.0005 \
         { probability >= 0.999 [ holds(true) ] }",
    );
    assert_eq!(
        located(&service(None, &repeated)),
        [invalid("partial-confidence", "alpha")]
    );
    let none = checked(&service(
        None,
        &claim("{ probability >= 0.999 [ holds(true) ] }"),
    ));
    assert_eq!(
        none.checked().probabilistic_model().claims()[0].confidence(),
        None
    );
    let reordered = checked(&service(
        None,
        &claim(
            "with indifference 0.0005, beta 0.01, alpha 0.01 { probability >= 0.999 [ holds(true) ] }",
        ),
    ));
    assert_eq!(
        reordered.checked().probabilistic_model().claims()[0].confidence(),
        Some(&confidence("1/100", "1/100", "1/2000"))
    );
}

/// FR-186 "Confidence parameters": a parameter that breaks its range, or an
/// indifference region outside `(0, 1)`, refuses `invalid-confidence`
/// (FR-186-AC-4: `indifference 0.002` makes `theta + iota` 1.001).
#[trace("TC-621", "FR-186-AC-4")]
#[test]
fn confidence_parameters_keep_their_ranges() {
    for (clause, at) in [
        ("alpha 0.01, beta 0.01, indifference 0.002", "indifference"),
        ("alpha 0.01, beta 0.01, indifference 0", "indifference"),
        ("alpha 1, beta 0.01, indifference 0.0005", "alpha"),
        ("alpha 0.01, beta 0, indifference 0.0005", "beta"),
    ] {
        let source = claim(&format!(
            "with {clause} {{ probability >= 0.999 [ holds(true) ] }}"
        ));
        assert_eq!(
            located(&service(None, &source)),
            [invalid("invalid-confidence", at)],
            "{clause}"
        );
    }
}

/// FR-186 "Events and measures": a `quantile` over a `fraction` measure
/// refuses `quantile-over-fraction` at the measure (FR-186-AC-2).
#[trace("TC-621", "FR-186-AC-2")]
#[test]
fn a_quantile_over_a_fraction_refuses() {
    let measure = "fraction holds(v.up) over [0, 10]";
    let source = claim(&format!(
        "{{ quantile 0.95 of ({measure}) <= rational(1, 2) }}"
    ));
    assert_eq!(
        located(&service(None, &source)),
        [invalid("quantile-over-fraction", measure)]
    );
}

/// FR-612-AC-1: a probability event whose whole condition reads a trace index
/// outside a `hyper` clause refuses `unsupported_construct`/`expression-form`
/// at the read.
#[trace("FR-612-AC-1")]
#[test]
fn an_indexed_read_in_a_probability_condition_refuses_as_hyper_only() {
    let source =
        claim("{ probability >= 0.5 [ always[0,10] holds(s.phase @ a = Service::Phase::Idle) ] }");
    assert_eq!(
        located(&service(None, &source)),
        [(
            Code::UnsupportedConstruct,
            Some("expression-form"),
            "s.phase @ a".to_owned()
        )]
    );
}

/// A second distribution or reward is a duplicate even when the first was
/// refused.
#[trace("TC-620")]
#[test]
fn a_duplicate_of_a_refused_declaration_is_still_a_duplicate() {
    let first = "random Server::attempt(d) ~ { 1: 0 };";
    let second = "random Server::attempt(d) ~ { 3: 1 };";
    let body = service(Some((D, first)), second);
    assert_eq!(
        located(&body),
        [
            invalid("invalid-weight", "0"),
            invalid("duplicate-distribution", second)
        ]
    );
    let second = "reward duration on Server::attempt = true;";
    let body = service(
        Some((DURATION, "reward duration on Server::attempt = outcome;")),
        second,
    );
    assert_eq!(
        located(&body),
        [
            invalid("reward-type", "outcome"),
            invalid("duplicate-reward", second)
        ]
    );
}

/// FR-185 "Exact values" applied to S3's own arithmetic: weights each within
/// the ceiling whose denominators are large and coprime would grow the
/// weight sum without bound, so the sum is bounded by the same ceiling and
/// the declaration refuses promptly with the limit refusal.
#[trace("TC-620")]
#[test]
fn a_weight_sum_past_the_ceiling_refuses_promptly() {
    let weights: Vec<String> = (0..12_u64)
        .map(|k| {
            let denominator = power_of_two_plus(65_534, 2 * k + 1);
            format!("rational(1, {denominator})")
        })
        .collect();
    let pairs: Vec<String> = weights
        .iter()
        .enumerate()
        .map(|(value, weight)| format!("{}: {weight}", value + 1))
        .collect();
    let random = format!("random Server::attempt(d) ~ {{ {} }};", pairs.join(", "));
    let started = std::time::Instant::now();
    let refusals = refusals_of(&service(Some((D, &random)), ""));
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
        panic!("a limit refusal: {:?}", refusal.cause);
    };
    assert_eq!(limit.limit, 65_536);
    // A wide margin over the one or two bounded additions it takes: the
    // unbounded sum took minutes.
    assert!(started.elapsed() < std::time::Duration::from_secs(60));
}

/// FR-185 "Workloads": an operation weighted twice refuses `duplicate-weight`
/// even when its first weight is invalid.
#[trace("TC-620")]
#[test]
fn a_second_weight_after_an_invalid_one_is_still_a_duplicate() {
    let workload = "workload Steady on Service { weight Server::request = rational(-1, 1); \
         weight Server::attempt = 1; weight Server::reset = 1; weight Server::request = 2; }";
    assert_eq!(
        located(&service(Some((STEADY, workload)), "")),
        [
            invalid("invalid-weight", "rational(-1, 1)"),
            invalid("duplicate-weight", "weight Server::request = 2;")
        ]
    );
}

/// FR-185 "Rewards": a reward that reads state still declares its name, so a
/// later reward of that name on that operation is a duplicate.
#[trace("TC-620")]
#[test]
fn a_reward_after_one_that_reads_state_is_still_a_duplicate() {
    let second = "reward duration on Server::attempt = d;";
    let body = service(
        Some((
            DURATION,
            "reward duration on Server::attempt = self.attempts;",
        )),
        second,
    );
    assert_eq!(
        located(&body),
        [
            invalid("state-read-in-reward", "self"),
            invalid("duplicate-reward", second)
        ]
    );
}

/// FR-185 "Random parameters": a precondition read of a random parameter
/// refuses even when the parameter's distribution was refused.
#[trace("TC-620")]
#[test]
fn a_precondition_read_of_a_refused_distribution_still_refuses() {
    let pre = "pre Busy using v on Service::Server::attempt \
               { self.phase = Service::Phase::Busy and d < 5 }";
    let body = service(Some((D, "random Server::attempt(d) ~ { 1: 0 };")), pre);
    assert_eq!(
        located(&body),
        [
            invalid("invalid-weight", "0"),
            invalid("random-read-in-precondition", "d")
        ]
    );
}

/// FR-186-AC-4 (TC-621 step 4): `alpha decimal(1, 4294967295)` is read
/// without expansion, measured as written and refused with the limit refusal
/// at the value (QSL-883 pending, as FR-185 states), whatever its range.
#[trace("TC-621", "FR-186-AC-4")]
#[test]
fn a_huge_written_confidence_value_is_refused_with_the_limit_refusal() {
    let source = claim(
        "with alpha decimal(1, 4294967295), beta 0.01, indifference 0.0005 \
         { probability >= 0.999 [ holds(true) ] }",
    );
    assert_eq!(
        located(&service(None, &source)),
        [limit("decimal(1, 4294967295)")]
    );
    let refusals = refusals_of(&service(None, &source));
    let [refusal] = &refusals[..] else {
        panic!("one refusal: {refusals:?}");
    };
    let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
        panic!("a limit refusal: {:?}", refusal.cause);
    };
    assert_eq!(limit.kind.setting().name(), "s3.rational_bits");
    assert_eq!(limit.limit, 65_536);
    assert!(limit.actual > 65_536);
}

/// The identity of [`other_document`]'s package.
const OTHER: &str = "example/other-service";

/// The `Service` document as a second domain package, `example/other-service`.
fn other_document() -> Vec<u8> {
    String::from_utf8(service_document())
        .expect("UTF-8")
        .replace(P, OTHER)
        .into_bytes()
}

/// The `model Other` selection of [`other_document`]: a second model of
/// the package.
fn other_model() -> String {
    format!("model Other = {OTHER:?};")
}

/// FR-185-AC-5 (TC-620 step 5): a second `workload Steady on Service`, and a
/// `workload Steady on Other` on a second model of the package, are each
/// refused `conflicting_declaration`/`duplicate-declaration` with `subject`
/// `Steady` and `related` both declarations' names in source order; the
/// first remains the package's `Steady`: `related[0]` is the first, earlier
/// in the source. A refused
/// unit has no graph to read `Steady` from, so the related regions are where
/// the clause is observable.
#[trace("TC-620", "FR-185-AC-5")]
#[test]
fn a_workload_name_is_package_wide() {
    let other = "workload Steady on Other { weight Server::request = 1; \
         weight Server::attempt = 1; weight Server::reset = 1; }";
    let selection = other_model();
    for (prefix, second) in [("", STEADY), (selection.as_str(), other)] {
        // With two models, a `random` or `reward` names its model.
        let declarations = service(None, second)
            .replace("random Server::", "random Service::Server::")
            .replace("on Server::attempt =", "on Service::Server::attempt =");
        let body = format!("{prefix}\n{declarations}");
        let declarations = assemble(&body);
        let regions = declarations.regions();
        let (text, _) = service_unit(&body);
        let refusals = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect_err("the unit refuses");
        let [refusal] = &refusals[..] else {
            panic!("{second}: one refusal: {refusals:?}");
        };
        let CheckCause::Probabilistic(cause) = refusal.cause.as_ref() else {
            panic!("a probabilistic cause: {refusal:?}");
        };
        assert!(matches!(
            cause.as_ref(),
            ProbabilisticCause::DuplicateWorkload { workload, .. } if workload == "Steady"
        ));
        assert_eq!(
            (refusal.cause.code(), refusal.cause.cause()),
            (Code::ConflictingDeclaration, Some("duplicate-declaration"))
        );
        let related: Vec<(u64, &str)> = regions
            .related_regions(refusal)
            .iter()
            .map(|region| {
                (
                    region.start(),
                    &text[region.start() as usize..region.end() as usize],
                )
            })
            .collect();
        assert_eq!(related.len(), 2);
        assert!(related[0].0 < related[1].0);
        assert_eq!(
            related.iter().map(|(_, text)| *text).collect::<Vec<_>>(),
            ["Steady", "Steady"]
        );
    }
}

/// FR-185-AC-6 (TC-620 step 6): the running total of a distribution's
/// weights is bounded by the 65,536-bit ceiling after each addition:
/// `1/3 + 1/(2^65534 + 1)` has a 65,536-bit denominator and checks;
/// `1/3 + 1/(2^65535 + 5)` has a 65,537-bit one and is refused with the
/// limit refusal at the parameter `d`.
#[trace("TC-620", "FR-185-AC-6")]
#[test]
fn a_distribution_total_is_bounded_after_each_addition() {
    let random = |offset: u64, shift: u64| {
        let denominator = power_of_two_plus(shift, offset);
        format!(
            "random Server::attempt(d) ~ {{ 1: rational(1, 3), 3: rational(1, {denominator}) }};"
        )
    };
    checked(&service(Some((D, &random(1, 65_534))), ""));
    let refused = service(Some((D, &random(5, 65_535))), "");
    assert_eq!(located(&refused), [limit("d")]);
    let refusals = refusals_of(&refused);
    let CheckCause::ResourceExhausted(limit) = refusals[0].cause.as_ref() else {
        panic!("a limit refusal: {refusals:?}");
    };
    assert_eq!((limit.limit, limit.actual), (65_536, 65_537));
}

/// FR-185-AC-6 (TC-620 step 6): a check of the 65,537-bit distribution,
/// which unhindered refuses with the 65,536-bit ceiling, ends cancelled when
/// its handle is tripped: before it starts, or at its first charge
/// once it runs. The check itself observes the cancellation (the handle's
/// `tripped` cause is `Requested`), and its refusals are the cancelled
/// work-budget refusal, never the ceiling.
#[trace("TC-620", "FR-185-AC-6")]
#[test]
fn a_cancelled_check_ends_cancelled() {
    let denominator = power_of_two_plus(65_535, 5);
    let refused = service(
        Some((
            D,
            &format!(
                "random Server::attempt(d) ~ {{ 1: rational(1, 3), 3: rational(1, {denominator}) }};"
            ),
        )),
        "",
    );
    let before = filament_exact::Cancel::new();
    before.cancel(filament_exact::CancelCause::Requested);
    for (when, cancel) in [("before", before)] {
        let refusals = assemble(&refused)
            .check_with_cancel(
                CheckMode::Linked,
                CheckingLimits::default(),
                &ZeroRewardEvaluator,
                &cancel,
            )
            .expect_err("a cancelled check refuses");
        assert_eq!(
            cancel.tripped(),
            Some(filament_exact::CancelCause::Requested),
            "{when}: the check observed the cancellation"
        );
        assert!(!refusals.is_empty(), "{when}");
        for refusal in &refusals {
            assert!(
                matches!(
                    refusal.cause.as_ref(),
                    CheckCause::Stopped(filament_exact::Stop::Cancelled {
                        cause: filament_exact::CancelCause::Requested
                    })
                ),
                "{when}: a cancelled refusal: {refusal:?}"
            );
        }
    }
}

/// [`service_document`] plus a process `Flow` declaring `go`.
fn service_document_with_flow() -> Vec<u8> {
    let mut envelope: Value =
        serde_json::from_slice(&service_document()).expect("the document is JSON");
    envelope["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(construct(
            "process",
            meaning::PROCESS,
            "record",
            json!({"identityFields": "required", "steps": "required"}),
        ));
    let go = id("Flow/go");
    let step = id("Flow/receive");
    envelope["types"]
        .as_array_mut()
        .expect("types")
        .push(definition(
            "Flow",
            "process",
            json!({
                "identityFields": [id("Flow/x")],
                "fields": [wire_field(&id("Flow/x"), "x", "ix://filament/native/Boolean", "required", 1)],
                "operations": [{
                    "identity": go, "name": "go", "params": [], "pre": [], "post": [],
                    "origin": generated("Flow/go"),
                    "frame": {"modifies": [], "creates": [], "deletes": []},
                }],
                "steps": [{
                    "identity": step, "name": "receive", "stepKind": "command",
                    "consumes": [], "emits": [], "origin": generated("Flow/receive"),
                }],
            }),
        ));
    envelope.to_string().into_bytes()
}

/// TC-620: a process in the domain package is not an object type of the
/// workload's model, so `Steady` over `Service`'s `Server` operations stays
/// complete and checks.
#[trace("TC-620")]
#[test]
fn a_process_in_the_package_does_not_make_a_workload_incomplete() {
    assemble_over(&service_document_with_flow(), &service(None, ""))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
}

/// FR-480 "Selections and imports" (QSL-1638): a probabilistic claim's
/// subject is the package its own unit binds the alias to. Unit `a`,
/// admitted first, binds `Service` to the copy `OTHER`; unit `b` binds it
/// to the service package and states a claim over it. The claim and the
/// declarations read no `Service::` enumeration, whose literal names both
/// packages would declare.
#[trace("FR-480")]
#[test]
fn a_claims_subject_is_its_own_units_package() {
    let claim = format!(
        "probabilistic C using ev on Service {OVER} under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.0005 \
         {{ probability >= 0.999 [ always[0,1000] holds(true) ] }}"
    );
    let (b, _) = service_unit(&service(Some((OUTCOME, "")), &claim));
    let b = b
        .strip_prefix("language \"ix:native\" edition \"1-draft\";\n")
        .expect("the unit's language line");
    let a = format!(
        "profile v = \"filament.model.complete/v1\";\nmodel Service = {OTHER:?};\n\
                     type Pad = Integer;"
    );
    let (service, other) = (service_document(), other_document());
    let graph = crate::model_operations::assemble_units(
        &[("a", &a), ("b", b)],
        &[service.as_slice(), other.as_slice()],
    )
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("b's claim checks: {refusals:?}"));
    let [claim] = graph.checked().probabilistic_model().claims() else {
        panic!(
            "one claim: {:?}",
            graph.checked().probabilistic_model().claims()
        );
    };
    assert_eq!(claim.subject().package.identity, P);
}

/// TC-2060 (FR-185-AC-10): zero and all-zero workload weights are admitted
/// and recorded with no diagnostic.
#[trace("TC-2060", "FR-185-AC-10")]
#[trace("FSpec-TC-1560", "FSpec-FR-405-AC-10")]
#[test]
fn workload_zero_weight_follows_spec() {
    let reset_zero = "workload Steady on Service { weight Server::request = 1; \
         weight Server::attempt = 1; weight Server::reset = 0; }";
    let graph = checked(&service(Some((STEADY, reset_zero)), ""));
    let steady = graph
        .checked()
        .probabilistic_model()
        .workload("Steady")
        .expect("Steady is recorded");
    let weights: Vec<(&str, &Rational)> = steady
        .operations()
        .iter()
        .map(|(operation, weight)| (operation.name(), weight))
        .collect();
    assert_eq!(
        weights,
        [
            ("request", &ratio(1, 1)),
            ("attempt", &ratio(1, 1)),
            ("reset", &ratio(0, 1))
        ]
    );

    let all_zero = "workload Steady on Service { weight Server::request = 0; \
         weight Server::attempt = 0; weight Server::reset = 0; }";
    let graph = checked(&service(Some((STEADY, all_zero)), ""));
    let steady = graph
        .checked()
        .probabilistic_model()
        .workload("Steady")
        .expect("all-zero Steady is recorded");
    assert_eq!(
        steady
            .operations()
            .iter()
            .map(|(_, weight)| weight)
            .collect::<Vec<_>>(),
        [&ratio(0, 1), &ratio(0, 1), &ratio(0, 1)]
    );
}

/// TC-2060 (FR-185-AC-10): omitting an operation remains a refusal and names
/// the workload and the omitted operation.
#[trace("TC-2060", "FR-185-AC-10")]
#[trace("FSpec-TC-1560", "FSpec-FR-405-AC-10")]
#[test]
fn workload_omitted_operation_follows_spec() {
    let without_reset =
        "workload Steady on Service { weight Server::request = 0; weight Server::attempt = 1; }";
    let body = service(Some((STEADY, without_reset)), "");
    assert_eq!(
        located(&body),
        [invalid("incomplete-workload", without_reset)]
    );
    assert!(names_workload_operation(
        &causes(&body)[0],
        ("Steady", "Server::reset")
    ));
}

/// TC-620 (FR-185-AC-3): a workload still refuses an operation outside its
/// model, naming the workload and the operation.
#[trace("TC-620", "FR-185-AC-3")]
#[test]
fn workload_unknown_operation_refused() {
    let unknown = "workload Steady on Service { weight Server::request = 1; \
         weight Server::attempt = 1; weight Server::reset = 1; weight Server::launch = 1; }";
    let body = service(Some((STEADY, unknown)), "");
    assert_eq!(
        located(&body),
        [invalid("unknown-operation", "Server::launch")]
    );
    assert!(names_workload_operation(
        &causes(&body)[0],
        ("Steady", "Server::launch")
    ));
}

/// TC-2060 (FR-185-AC-3): a negative workload weight, written as an exact
/// value, is still refused `invalid-weight` naming the workload and the
/// operation (negative stub for the weight ruling).
#[trace("TC-2060", "FR-185-AC-3")]
#[trace("FSpec-TC-350", "FSpec-FR-405-AC-5")]
#[test]
fn a_negative_workload_weight_is_refused() {
    let body = service(Some((STEADY, &steady_with_request("rational(-1, 1)"))), "");
    assert_eq!(
        located(&body),
        [invalid("invalid-weight", "rational(-1, 1)")]
    );
    assert!(names_workload_operation(
        &causes(&body)[0],
        ("Steady", "Server::request")
    ));
}

/// TC-3027: S3 preserves canonical vector order and stops when its evaluator
/// reports the first negative reward.
#[trace("TC-3027", "FR-185-AC-13")]
#[test]
fn s3_stops_at_the_first_negative_returned_by_the_evaluator() {
    let body = service(
        Some((DURATION, "reward refund on Server::attempt = d - 3;")),
        "",
    );
    let evaluator = NegativeRewardEvaluator(RefCell::new(Vec::new()));
    let refusals = assemble(&body)
        .check(CheckMode::Linked, CheckingLimits::default(), &evaluator)
        .expect_err("the recording evaluator reports a negative reward");
    let calls = evaluator.0.into_inner();
    assert_eq!(calls.len(), 2, "evaluation stops at the first negative");
    assert_eq!(
        calls
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["refund", "refund"],
        "the recording evaluator sees the intended reward"
    );
    assert!(matches!(
        &calls[0].1,
        KernelValue::Integer(value) if value == &Integer::from(1_i64)
    ));
    assert!(matches!(
        &calls[1].1,
        KernelValue::Integer(value) if value == &Integer::from(3_i64)
    ));
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.code(), Code::InvalidProbabilisticModel);
    assert_eq!(refusal.cause.cause(), Some("negative-reward"));
    let text = format!("{refusal:?}");
    assert!(text.contains("refund"), "{text}");
    assert!(text.contains("attempt"), "{text}");

    // The S6a-backed analyzer test verifies the actual expression result.
}

struct UndefinedRewardEvaluator(RefCell<Vec<String>>);

impl RewardEvaluator for UndefinedRewardEvaluator {
    fn evaluate(
        &self,
        _graph: &filament_checked::CheckedGraph,
        reward: &CheckedReward,
        _arguments: Vec<KernelValue>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Result<KernelValue, RewardEvaluationFailure>, filament_exact::StopRecord> {
        self.0.borrow_mut().push(reward.name().to_owned());
        Ok(Err(RewardEvaluationFailure {
            diagnostic_code: Code::UndefinedExpression,
            catalog: CatalogCode::new("undefined_expression", "unproved-nonzero"),
            fields: vec![("reason", "division-by-zero".to_owned())],
            semantic_incomplete: None,
        }))
    }
}

/// TC-3027: an undefined S6a result refuses the reward with its original
/// record and does not become a negative-reward classification.
#[trace("TC-3027", "FR-185-AC-13")]
#[test]
fn s3_preserves_an_undefined_reward_evaluation_record() {
    let body = service(
        Some((DURATION, "reward refund on Server::attempt = d - 3;")),
        "",
    );
    let evaluator = UndefinedRewardEvaluator(RefCell::new(Vec::new()));
    let refusals = assemble(&body)
        .check(CheckMode::Linked, CheckingLimits::default(), &evaluator)
        .expect_err("undefined reward evaluation refuses S3");
    assert_eq!(
        evaluator.0.into_inner(),
        ["refund"],
        "the recording evaluator sees the intended reward"
    );
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal")
    };
    assert_eq!(
        refusal.cause.catalog_code(),
        Some(CatalogCode::new("undefined_expression", "unproved-nonzero"))
    );
    assert!(!format!("{refusal:?}").contains("negative-reward"));
}

/// TC-2063 (FR-186-AC-7, FR-186-AC-3): under a bounded profile an
/// interval-less operator and a lower-bounded `[a,*]` interval in a
/// probabilistic event are refused by the profile's operator admission,
/// `unsupported_construct`/`expression-form`, never `unbounded-event`;
/// under the infinite-trace profile `[a,*]` stays `unbounded-event`.
#[trace("TC-2063", "FR-186-AC-7")]
#[trace("FSpec-TC-1562", "FSpec-FR-407-AC-16")]
#[trace("TC-2063", "FR-186-AC-3")]
#[trace("TC-2063", "FR-195-AC-1")]
#[test]
fn a_bounded_profile_refuses_unbounded_operators_by_operator_admission() {
    let holds = format!("holds({IDLE})");
    let refused = |profile: &str, formula: &str| {
        located(&exact_claim(
            profile,
            "Steady",
            CONFIDENT,
            &format!("probability >= 0.9 [ {formula} ]"),
        ))
    };
    let expression_form = |at: &str| {
        (
            Code::UnsupportedConstruct,
            Some("expression-form"),
            at.to_owned(),
        )
    };
    assert_eq!(
        refused("ev", &format!("always {holds}")),
        [expression_form("always")]
    );
    assert_eq!(
        refused("ev", &format!("eventually {holds}")),
        [expression_form("eventually")]
    );
    assert_eq!(
        refused("ev", &format!("eventually[2,*] {holds}")),
        [expression_form("[2,*]")]
    );
    assert_eq!(
        refused("inf", &format!("eventually[2,*] {holds}")),
        [invalid(
            "unbounded-event",
            &format!("eventually[2,*] {holds}")
        )]
    );
}

/// FR-194-AC-4 and FR-194-AC-7: an aggregate over a model subject is refused
/// as an unsupported expression at the aggregate term.
#[trace("FR-194-AC-4", "FR-194-AC-7")]
#[test]
fn a_window_aggregate_on_model_subject_refuses_at_the_aggregate_term() {
    let aggregate = "count where holds(c.phase = 1) over past[0 ms, 5 ms]";
    let claim = exact_claim(
        "ev",
        "Steady",
        CONFIDENT,
        &format!("probability >= 0.5 [ {aggregate} >= 1 ]"),
    );

    assert_eq!(
        located(&claim),
        [(
            Code::UnsupportedConstruct,
            Some("expression-form"),
            aggregate.to_owned()
        )]
    );
}

/// FR-764-AC-3: a bare decimal literal is checked exactly as the
/// `decimal(c, s)` it spells.
#[trace("TC-2162", "FR-764-AC-3")]
#[trace("FSpec-TC-1648", "FSpec-FR-662-AC-2")]
#[test]
fn a_bare_decimal_literal_is_typed_as_its_constructor() {
    let typed = "type D = Decimal[-1000, 1000; 0, 2; exact];";
    let checked_body = |literal: &str| {
        checked(&service(
            None,
            &format!("{typed}\nfunction f using v(): D pure {{ {literal} }}"),
        ))
    };
    let bare = checked_body("0.9");
    let constructor = checked_body("decimal(9, 1)");
    assert_eq!(
        semantic_nodes(&bare),
        semantic_nodes(&constructor),
        "the complete checked semantic graphs match"
    );
    for literal in ["0.9", "decimal(9, 1)"] {
        assert_eq!(
            located(&service(
                None,
                &format!("function g using v(n: Integer): Boolean pure {{ n < {literal} }}"),
            )),
            [(Code::IllTyped, Some("type-mismatch"), literal.to_owned())],
            "{literal}"
        );
        assert_eq!(
            located(&service(
                None,
                &format!(
                    "function h using v(): Boolean pure {{ let x = {literal} in x > decimal(1, 1) }}"
                ),
            )),
            [(Code::IllTyped, Some("ambiguous-literal"), literal.to_owned())],
            "{literal}"
        );
    }
}

/// FR-764-AC-5: a bare decimal threshold is checked as the exact rational it
/// spells, never as a binary floating-point value.
#[trace("TC-2163", "FR-764-AC-5")]
#[test]
fn bare_decimal_threshold_is_exact() {
    let target = format!("holds({IDLE} or {})", done());
    let graph = checked(&exact_claim(
        "ev",
        "Steady",
        "",
        &format!("expected accumulate duration until {target} <= 0.5"),
    ));
    let ProbForm::ExpectedReward { bound, .. } = &claim_of(&graph).form() else {
        panic!("an expected reward: {:?}", claim_of(&graph).form());
    };
    assert_eq!(*bound, Bound::AtMost(ratio(1, 2)));
}

/// FR-764-AC-5: equivalent exact threshold spellings yield one bound.
#[trace("TC-2163", "FR-764-AC-5")]
#[test]
fn decimal_forms_equivalent() {
    let target = format!("holds({IDLE} or {})", done());
    let normal_form = |threshold: &str| {
        let graph = checked(&exact_claim(
            "ev",
            "Steady",
            "",
            &format!("expected accumulate duration until {target} <= {threshold}"),
        ));
        facts_of(&graph, "C").normal_form().cloned()
    };
    let bare = normal_form("0.5");
    assert_eq!(bare, normal_form("decimal(5, 1)"));
    assert_eq!(bare, normal_form("rational(1, 2)"));
}

/// FR-764-AC-6: a bare decimal with an overlong written scale is refused at
/// the literal, as `decimal(c, s)` is.
#[trace("TC-2163", "FR-764-AC-6")]
#[test]
fn bare_decimal_threshold_overlong_refused() {
    let target = format!("holds({IDLE} or {})", done());
    let long = format!("0.{}", "1".repeat(65536));
    let body = exact_claim(
        "ev",
        "Steady",
        "",
        &format!("expected accumulate duration until {target} <= {long}"),
    );
    let declarations = assemble(&body);
    let regions = declarations.regions();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("a threshold beyond the decimal scale limit refuses");
    let [refusal] = refusals.as_slice() else {
        panic!("one threshold refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.code(), Code::StageLimitExceeded);
    assert_eq!(refusal.cause.cause(), Some("work-budget-exceeded"));
    let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
        panic!("a decimal scale limit refusal: {refusal:?}");
    };
    assert_eq!(limit.kind, CheckingLimitKind::DecimalLiteralScale);
    assert_eq!(limit.kind.setting().name(), "s3.decimal_literal_scale");
    assert_eq!(limit.limit, 65_535);
    assert_eq!(limit.actual, 65_536);
    let region = regions
        .refusal_region(refusal)
        .expect("the refusal names a region of the unit");
    let (text, _) = service_unit(&body);
    assert_eq!(
        &text[region.start() as usize..region.end() as usize],
        long,
        "the refusal names the whole literal"
    );
}

/// The service claim `C` with activation `activation`, `{LATENCY}` declared.
fn activated(activation: &str, body: &str) -> String {
    service(
        None,
        &format!(
            "{LATENCY}\nprobabilistic C using ev on Service {OVER} under Steady \
             {activation} {{ {body} }}"
        ),
    )
}

/// FR-186-AC-8 (TC-2166): an `on each` activation checks and is recorded in
/// the claim and its normal form, with its guard when written.
#[trace("TC-2166", "FR-186-AC-8")]
#[test]
fn probabilistic_on_each_checks() {
    let body = format!("probability >= 0.9 [ eventually[0,5] holds({IDLE}) ]");
    let plain = checked(&activated("on each (m: Service::Server)", &body));
    let guarded = checked(&activated(
        "on each (m: Service::Server) when (m.phase = Service::Phase::Idle)",
        &body,
    ));
    let plain_graph = plain;
    let plain = claim_of(&plain_graph);
    let guarded_graph = guarded;
    let guarded = claim_of(&guarded_graph);
    assert!(plain.activation().is_each(), "{plain:?}");
    assert!(guarded.activation().is_each(), "{guarded:?}");
    assert_ne!(
        format!("{:?}", facts_of(&plain_graph, "C").normal_form()),
        format!("{:?}", facts_of(&guarded_graph, "C").normal_form())
    );
}

/// FR-186-AC-9 (TC-2166): an `on each` over a type no population admits is
/// `over-not-object-type` at its name, and a non-Boolean guard is ill typed.
#[trace("TC-2166", "FR-186-AC-9")]
#[test]
fn probabilistic_on_each_non_object_type_refused() {
    let body = format!("probability >= 0.9 [ eventually[0,5] holds({IDLE}) ]");
    assert_eq!(
        located(&activated("on each (k: Integer)", &body)),
        [invalid("over-not-object-type", "k")]
    );
    assert_eq!(
        located(&activated("on each (m: Service::Server) when (1)", &body)),
        [(Code::IllTyped, Some("type-mismatch"), "1".to_owned())]
    );
}

/// FR-186 Activation: `on each` rejects an object type outside every subject
/// population at the activation binder.
#[trace("TC-2166", "FR-186-AC-9")]
#[test]
fn probabilistic_on_each_non_population_refused() {
    let body = format!("probability >= 0.9 [ eventually[0,5] holds({IDLE}) ]");
    assert_eq!(
        located(&activated("on each (m: Service::Orphan)", &body)),
        [invalid("over-not-object-type", "m")]
    );
}

/// FR-186-AC-11 (TC-2168): over the untimed service model the time forms are
/// ill typed at the form, never not-yet-implemented.
#[trace("TC-2168", "FR-186-AC-11")]
#[trace("TC-630", "FR-195-AC-2")]
#[trace("TC-630", "FR-195-AC-7")]
#[test]
fn time_forms_over_an_untimed_model_are_ill_typed() {
    let a = format!("holds({IDLE})");
    let measure = format!("elapsed from {a} until {a} within 5");
    for (body, at) in [
        (
            format!("{{ expected elapsed until {a} <= 3 ms }}"),
            "3 ms".to_owned(),
        ),
        (
            format!("{{ probability >= 0.5 [ {measure} >= 3 ] }}"),
            measure.clone(),
        ),
        (
            format!("{{ probability >= 0.5 [ steps from {a} until {a} within 5 ms >= 3 ] }}"),
            "5 ms".to_owned(),
        ),
    ] {
        assert_eq!(
            located(&service(None, &claim(&body))),
            [(Code::IllTyped, Some("type-mismatch"), at)],
            "{body}"
        );
    }
}

/// FR-186-AC-13 (TC-2170): under the timed profile over the untimed model the
/// claim is refused with the standard's clock cause at the alias.
#[trace("TC-2170", "FR-186-AC-13")]
#[trace("TC-621", "FR-186-AC-3")]
#[test]
fn probabilistic_claim_timed_profile_untimed_model() {
    let timed = service(
        None,
        &format!(
            "probabilistic C using tm on Service {OVER} under Steady on origin \
             {{ probability >= 0.99 [ eventually[0,5] holds({IDLE}) ] }}"
        ),
    );
    assert_eq!(
        located(&timed),
        [(
            Code::InvalidTimedModel,
            Some("model-time-on-untimed-model"),
            "tm".to_owned()
        )]
    );
}

/// FR-407-AC-11: the timed profile admits a probabilistic claim on a timed
/// subject, while a non-temporal profile keeps its standard diagnostic locus.
#[trace("TC-2169", "FR-186-AC-12")]
#[test]
fn probabilistic_claim_timed_profile_checks() {
    let timed = service(
        None,
        &format!(
            "time Service dense unit ms;\n\
             probabilistic C using tm on Service {OVER} under Steady on origin \
             {{ probability >= 0.99 [ eventually[0 ms, 4 ms] holds({IDLE}) ] }}"
        ),
    );
    checked_timed_service(&timed);

    let unadmitted = service(
        None,
        &format!(
            "probabilistic C using v on Service {OVER} under Steady on origin \
             {{ probability >= 0.99 [ holds({IDLE}) ] }}"
        ),
    );
    assert_eq!(
        located(&unadmitted),
        [(
            Code::InvalidProbabilisticModel,
            Some("not-temporal-profile"),
            "v".to_owned()
        )]
    );
}

/// QSL-2252 (FR-186-AC-7): the timed profile admits bounded windows and
/// refuses interval-less or open-window operators at operator admission.
#[trace("TC-2063", "FR-186-AC-7")]
#[test]
fn a_timed_profile_refuses_unbounded_event_operators() {
    let holds = format!("holds({IDLE})");
    let source = |formula: &str| {
        format!(
            "time Service dense unit ms;\n{STEADY}\n\
             probabilistic C using tm on Service {OVER} under Steady on origin \
             {{ probability >= 0.9 [ {formula} ] }}"
        )
    };
    let expression_form = |at: &str| {
        (
            Code::UnsupportedConstruct,
            Some("expression-form"),
            at.to_owned(),
        )
    };
    for (formula, at) in [
        (format!("eventually {holds}"), "eventually"),
        (format!("eventually[0 ms,*] {holds}"), "[0 ms,*]"),
    ] {
        assert_eq!(
            located_over(&timed_service_document(), &source(&formula)),
            [expression_form(at)],
            "{formula}"
        );
    }
    // The bounded timed-window case remains admitted.
    checked_timed_service(&source(&format!("eventually[0 ms,4 ms] {holds}")));
}

/// FR-498-AC-9 (TC-1288 step 3): an open-ended window, at the root or inside
/// a bounded one, is refused at S3 at its interval and nowhere else, so no
/// claim reaches EN-5.
#[trace("TC-1288", "FR-498-AC-9")]
#[test]
fn a_timed_profile_refuses_an_open_window_at_any_depth() {
    let holds = format!("holds({IDLE})");
    for formula in [
        format!("eventually[2 ms,*] {holds}"),
        format!("always[0 ms,4 ms] eventually[2 ms,*] {holds}"),
    ] {
        let source = format!(
            "time Service dense unit ms;\n{STEADY}\n\
             probabilistic C using tm on Service {OVER} under Steady on origin \
             {{ probability >= 0.99 [ {formula} ] }}"
        );
        assert_eq!(
            located_over(&timed_service_document(), &source),
            [(
                Code::UnsupportedConstruct,
                Some("expression-form"),
                "[2 ms,*]".to_owned()
            )],
            "{formula}"
        );
    }
}

/// FR-186-AC-14 (TC-2171): every quantity position of a claim is read: the
/// position's dimension checks, a length is a unit mismatch, and a
/// dimensionless position refuses a quantity as a type mismatch.
#[trace("TC-2171", "FR-186-AC-14")]
#[test]
fn quantity_literal_positions_check_and_refuse_by_dimension() {
    let a = format!("holds({IDLE})");
    let latency = format!("accumulate latency from {a} until {a} within 10");
    let with = |confidence: &str, form: &str| {
        service(
            None,
            &format!(
                "{LATENCY}\nprobabilistic C using ev on Service {OVER} under Steady \
                 on origin {confidence} {{ {form} }}"
            ),
        )
    };
    for template in [
        format!("probability >= 0.5 [ {latency} <= QTY ]"),
        format!("quantile 0.95 of ({latency}) <= QTY"),
        format!("expected accumulate latency until {a} <= QTY"),
    ] {
        checked(&with("", &template.replace("QTY", "5 ms")));
        assert_eq!(
            located(&with("", &template.replace("QTY", "5 m"))),
            [(Code::IllTyped, Some("unit-mismatch"), "5 m".to_owned())],
            "{template}"
        );
    }
    for (confidence, form, at) in [
        (
            "",
            format!("probability >= 0.5 [ fraction {a} over [0, 10] <= 5 ms ]"),
            "5 ms",
        ),
        (
            "",
            format!("probability >= 0.5 [ steps from {a} until {a} within 5 >= 5 ms ]"),
            "5 ms",
        ),
    ] {
        assert_eq!(
            located(&with(confidence, &form)),
            [(Code::IllTyped, Some("type-mismatch"), at.to_owned())],
            "{form}"
        );
    }
}

/// FR-186-AC-14: time-valued measure horizons and timed event intervals read
/// quantity literals, convert time units and reject length at the literal.
#[trace("TC-2171", "FR-186-AC-14")]
#[test]
fn quantity_literal_timed_positions_check_and_refuse_by_dimension() {
    let a = format!("holds({IDLE})");
    let timed = "time Service dense unit ms;";
    let source = |form: &str| {
        service(
            None,
            &format!(
                "{timed}\nprobabilistic C using tm on Service {OVER} under Steady \
                 on origin {{ {form} }}"
            ),
        )
    };
    for form in [
        format!("probability >= 0.5 [ steps from {a} until {a} within 5 ms >= 1 ]"),
        format!("probability >= 0.5 [ fraction {a} over [0, 5 ms] >= rational(1, 2) ]"),
    ] {
        checked_timed_service(&source(&form));
        let wrong = form.replace("5 ms", "5 m");
        assert_eq!(
            located_over(&timed_service_document(), &source(&wrong)),
            [(Code::IllTyped, Some("type-mismatch"), "m".to_owned())],
            "{wrong}"
        );
    }
    let event = format!("probability >= 0.5 [ eventually[0 ms, 4 ms] holds({IDLE}) ]");
    checked_timed_service(&source(&event));
    assert_eq!(
        located_over(
            &timed_service_document(),
            &source(&event.replace("4 ms", "4 m"))
        ),
        [(Code::IllTyped, Some("type-mismatch"), "m".to_owned())]
    );
}

/// FR-186-AC-14: quantity literals in dimensionless measure thresholds are
/// type errors rather than an unimplemented probabilistic cause.
#[trace("TC-2171", "FR-186-AC-14")]
#[test]
fn quantity_literal_non_quantity_position_refused() {
    let a = format!("holds({IDLE})");
    for form in [
        format!("probability >= 0.5 [ fraction {a} over [0, 10] <= 5 ms ]"),
        format!("probability >= 0.5 [ steps from {a} until {a} within 5 >= 5 ms ]"),
    ] {
        let at = "5 ms";
        assert_eq!(
            located(&service(None, &claim(&format!("{{ {form} }}")))),
            [(Code::IllTyped, Some("type-mismatch"), at.to_owned())],
            "{form}"
        );
    }
}

/// FR-764-AC-7 (TC-2186): a comparison operand that is not a literal gives a
/// bare decimal literal its type; two literal operands fix none.
#[trace("TC-2186", "FR-764-AC-7")]
#[trace("FSpec-TC-1648", "FSpec-FR-662-AC-2")]
#[test]
fn a_comparison_operand_types_a_bare_decimal_literal() {
    let typed = "type D = Decimal[-1000, 1000; 0, 2; exact];";
    let checked_parameter = |literal: &str| {
        checked(&service(
            None,
            &format!("{typed}\nfunction k using v(l: D): Boolean pure {{ l < {literal} }}"),
        ))
    };
    let bare_parameter = checked_parameter("0.9");
    let constructor_parameter = checked_parameter("decimal(9, 1)");
    assert_eq!(
        semantic_nodes(&bare_parameter),
        semantic_nodes(&constructor_parameter),
        "the parameter comparison's complete checked semantic graphs match"
    );
    let checked_field = |literal: &str| {
        checked(&service(
            None,
            &format!(
                "{typed}\nrecord Reading {{ level: D; }}\n\
                 function field_level using v(r: Reading): Boolean pure {{ r.level < {literal} }}"
            ),
        ))
    };
    let bare_field = checked_field("0.9");
    let constructor_field = checked_field("decimal(9, 1)");
    assert_eq!(
        semantic_nodes(&bare_field),
        semantic_nodes(&constructor_field),
        "the record-field comparison's complete checked semantic graphs match"
    );
    for literal in ["0.9", "decimal(9, 1)"] {
        assert_eq!(
            located(&service(
                None,
                &format!("function m using v(): Boolean pure {{ {literal} < decimal(1, 0) }}"),
            )),
            [(
                Code::IllTyped,
                Some("ambiguous-literal"),
                literal.to_owned()
            )],
            "{literal}"
        );
    }
}

/// The package spelling of `value`, as a `probabilistic` node carries it.
fn spelled(value: &filament_exact::Value) -> fsl_semantics::check::PackageLiteral {
    use filament_exact::Value;
    use fsl_semantics::check::PackageLiteral as Literal;
    match value {
        Value::Boolean(value) => Literal::Boolean(*value),
        Value::Integer(value) => Literal::Integer(copy_integer(value)),
        Value::Rational(value) => Literal::Rational(copy_rational(value)),
        Value::Quantity(value) => Literal::Quantity(copy_rational(value.magnitude())),
        Value::Text(value) => Literal::Text(value.retained().to_owned()),
        Value::Enum(member) => Literal::Enum(member.variant().case().to_owned()),
        other => panic!("a support value a package can spell: {other:?}"),
    }
}

/// FSL FR-740: the random parameters and workloads a package spells (their
/// model nodes, operation and parameter names, values and weights), joined to
/// the selected domain packages' views, rebuild the records S3 checked:
/// operations, positions, parameter types, support values with their
/// weights and probabilities (enum ranks, units and text profiles rebuilt
/// from the type), and workloads.
fn assert_rebuilds_s3(document: &[u8], body: &str) {
    use fsl_semantics::check::{
        PackageProbabilistic, PackageRandomParameter, PackageSupport, PackageWeight,
        PackageWorkload,
    };
    use fsl_semantics::model::key::object_type_node_key;
    use fsl_semantics::model::state::StateModel;

    let graph = assemble_over(document, body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    let (_, packages) = service_unit_over(document, body);
    let model = StateModel::new(
        graph.checked().model_selections(),
        crate::kernel::built(
            graph
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("the selected model");
    let checked = graph.checked().probabilistic_model();
    let package = PackageProbabilistic {
        random_parameters: checked
            .random_parameters()
            .iter()
            .map(|random| PackageRandomParameter {
                declaring: object_type_node_key(
                    random.operation().declaring_key().unwrap(),
                    &crate::kernel::bounds(),
                    &crate::kernel::storage(),
                )
                .unwrap(),
                operation: random.operation().name().to_owned(),
                parameter: random.parameter().to_owned(),
                support: random
                    .support()
                    .iter()
                    .map(|support| PackageSupport {
                        value: spelled(&support.value().0),
                        weight: copy_rational(support.weight()),
                    })
                    .collect(),
            })
            .collect(),
        workloads: checked
            .workloads()
            .iter()
            .map(|workload| PackageWorkload {
                name: workload.name().to_owned(),
                model: object_type_node_key(
                    workload.model_key().expect("a model type"),
                    &crate::kernel::bounds(),
                    &crate::kernel::storage(),
                )
                .unwrap(),
                weights: workload
                    .operations()
                    .iter()
                    .map(|(operation, weight)| PackageWeight {
                        declaring: object_type_node_key(
                            operation.declaring_key().unwrap(),
                            &crate::kernel::bounds(),
                            &crate::kernel::storage(),
                        )
                        .unwrap(),
                        operation: operation.name().to_owned(),
                        weight: copy_rational(weight),
                    })
                    .collect(),
            })
            .collect(),
        delays: Vec::new(),
        rewards: Vec::new(),
    };
    let (read, _) = package_probabilistic_model(
        &model,
        graph.scope().operations(),
        &package,
        Vec::new(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .unwrap_or_else(|refusal| panic!("{body}: the records rebuild: {refusal}"));
    let content = |operation: &ProbabilisticOperation| {
        (
            operation.key().clone(),
            operation.declaring().clone(),
            operation.declaring_key().cloned(),
            operation.name().to_owned(),
        )
    };
    assert_eq!(
        read.random_parameters().len(),
        checked.random_parameters().len()
    );
    for (read, checked) in read
        .random_parameters()
        .iter()
        .zip(checked.random_parameters())
    {
        assert_eq!(content(read.operation()), content(checked.operation()));
        assert_eq!(read.parameter(), checked.parameter());
        assert_eq!(read.position(), checked.position());
        assert_eq!(read.value_type(), checked.value_type());
        assert!(same_support(read.support(), checked.support()), "{read:?}");
    }
    assert_eq!(read.workloads().len(), checked.workloads().len());
    for (read, checked) in read.workloads().iter().zip(checked.workloads()) {
        assert_eq!(read.name(), checked.name());
        assert_eq!(read.model_key(), checked.model_key());
        let weights = |workload: &Workload| {
            workload
                .operations()
                .iter()
                .map(|(operation, weight)| (content(operation), copy_rational(weight)))
                .collect::<Vec<_>>()
        };
        assert_eq!(weights(read), weights(checked));
    }
}

/// FSL FR-740 (TC-2062): an integer-valued and an enum-valued random
/// parameter and a workload rebuild as S3 records, each enum case with the
/// rank its enumeration gives it.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn an_enum_valued_package_rebuilds_the_s3_records() {
    assert_rebuilds_s3(&service_document(), &service(None, ""));
}

/// The same alias can select two packages whose enum members have different
/// ranks. Rebuilding S3's random-parameter records must type each literal in
/// the package selected by the declaration's source unit.
#[trace("FR-740-AC-1")]
#[test]
fn enum_literals_rebuild_against_their_package_under_a_shared_alias() {
    use fsl_semantics::check::{PackageProbabilistic, PackageRandomParameter, PackageSupport};
    use fsl_semantics::model::key::object_type_node_key;
    use fsl_semantics::model::state::StateModel;

    let primary = service_document();
    let mut alternate: Value = serde_json::from_slice(&other_document()).expect("JSON document");
    let outcome = alternate["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["displayName"] == "Outcome")
        .expect("Outcome declaration");
    outcome["variants"]
        .as_array_mut()
        .expect("enum variants")
        .reverse();
    let alternate = serde_json::to_vec(&alternate).expect("serializes the alternate package");

    let unit = |package: &str| {
        format!(
            "profile v = \"filament.model.complete/v1\";\n\
             model Service = {package:?};\n{}",
            OUTCOME.replace("random Server::", "random Service::Server::")
        )
    };
    let first = unit(P);
    let second = unit(OTHER);
    let graph = crate::model_operations::assemble_units(
        &[("a", first.as_str()), ("b", second.as_str())],
        &[primary.as_slice(), alternate.as_slice()],
    )
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("both units check: {refusals:?}"));

    let expected = graph.checked().probabilistic_model();
    let package = PackageProbabilistic {
        random_parameters: expected
            .random_parameters()
            .iter()
            .map(|random| PackageRandomParameter {
                declaring: object_type_node_key(
                    random.operation().declaring_key().unwrap(),
                    &crate::kernel::bounds(),
                    &crate::kernel::storage(),
                )
                .unwrap(),
                operation: random.operation().name().to_owned(),
                parameter: random.parameter().to_owned(),
                support: random
                    .support()
                    .iter()
                    .map(|support| PackageSupport {
                        value: spelled(&support.value().0),
                        weight: copy_rational(support.weight()),
                    })
                    .collect(),
            })
            .collect(),
        workloads: Vec::new(),
        delays: Vec::new(),
        rewards: Vec::new(),
    };
    let packages =
        crate::package_input([primary.as_slice(), alternate.as_slice()]).expect("packages");
    let model = StateModel::new(
        graph.checked().model_selections(),
        crate::kernel::built(
            graph
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("both selected package models");
    let (rebuilt, _) = package_probabilistic_model(
        &model,
        graph.scope().operations(),
        &package,
        Vec::new(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("random parameters rebuild against their selected packages");

    let actual: Vec<_> = rebuilt
        .random_parameters()
        .iter()
        .map(|random| (random.operation().key().package.as_str(), random.support()))
        .collect();
    let checked: Vec<_> = expected
        .random_parameters()
        .iter()
        .map(|random| (random.operation().key().package.as_str(), random.support()))
        .collect();
    assert_eq!(actual.len(), checked.len());
    for ((package, support), (expected_package, expected)) in actual.iter().zip(&checked) {
        assert_eq!(package, expected_package);
        assert!(same_support(support, expected), "{support:?}");
    }
    let mut packages: Vec<&str> = actual.iter().map(|(package, _)| *package).collect();
    packages.sort_unstable();
    let mut expected_packages = [P, OTHER];
    expected_packages.sort_unstable();
    assert_eq!(packages, expected_packages);
}

/// FSL FR-740 (TC-2062): a quantity-valued random parameter rebuilds as the
/// S3 record, each value in the unit its parameter's type names.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn a_quantity_valued_package_rebuilds_the_s3_records() {
    assert_rebuilds_s3(
        &service_document_with_quantity_duration(),
        &service(
            Some((
                D,
                "random Server::attempt(d) ~ { 1 ms: 90, 3 ms: 7, 12 ms: 3 };",
            )),
            "",
        ),
    );
}

/// FR-400-AC-78: S3 passes the evaluator the checked graph whose identity the
/// returned record's graph carries.
#[trace("FR-400-AC-78")]
#[test]
fn s3_passes_the_evaluator_the_returned_graph_s_identity() {
    struct Recording(RefCell<Vec<filament_checked::GraphIdentity>>);
    impl RewardEvaluator for Recording {
        fn evaluate(
            &self,
            graph: &filament_checked::CheckedGraph,
            _reward: &CheckedReward,
            _arguments: Vec<KernelValue>,
            _bounds: &Bounds,
            _storage: &StorageBudget,
        ) -> Result<Result<KernelValue, RewardEvaluationFailure>, filament_exact::StopRecord>
        {
            self.0.borrow_mut().push(graph.identity().clone());
            Ok(Ok(KernelValue::Integer(Integer::from(0_i64))))
        }
    }
    let body = service(
        Some((DURATION, "reward refund on Server::attempt = d - 3;")),
        "",
    );
    let evaluator = Recording(RefCell::new(Vec::new()));
    let graph = assemble(&body)
        .check(CheckMode::Linked, CheckingLimits::default(), &evaluator)
        .expect("the unit checks");
    let seen = evaluator.0.into_inner();
    assert!(!seen.is_empty(), "the reward was evaluated");
    assert!(seen
        .iter()
        .all(|identity| identity.ptr_eq(graph.checked().identity())));
}
