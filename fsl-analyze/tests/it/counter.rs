// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-124-AC-1's `Counter` subject: the `test/counter` domain package
//! (population `counters` of `Counter`, field `value: Int[0, 3]`, operation
//! `inc` modifying `value`), a native unit that selects it as `M` with the
//! contract `pre CanInc { self.value < 3 }` and `post Inc { self.value =
//! pre(self.value) + 1 }`, and the snapshots, requests and letters the
//! model-check tests build from it.

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{Meter, ObjectId, ObjectReference, ScalarLimits, Value};
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters, ModelSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, PopulationUniverse,
};
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{CheckedTemporalClause, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{
    declared_type_universe_for, DocumentRef, ObservationLimits,
};
use serde_json::{json, Value as Json};

pub(crate) const PACKAGE: &str = "test/counter";

/// The unit's contract on `inc`.
pub(crate) const CONTRACT: &str = "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
     post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";

fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

pub(crate) fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn wire_type(identity: &str, kind: &str, extra: Json) -> Json {
    let mut node = json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": kind}, "roles": [],
        "origin": origin(identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
    });
    for (name, value) in extra.as_object().expect("extra members") {
        node[name] = value.clone();
    }
    node
}

fn level(upper: u64) -> Json {
    let identity = ident("Level");
    let constraint = |keyword: &str, value: String| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0".into()), constraint("max", upper.to_string())]}),
    )
}

/// `inc()`, or with `parameter` (name, type reference) an operation
/// `setTo` taking that one parameter.
fn operation(name: &str, parameter: Option<(&str, &str)>) -> Json {
    let identity = ident(&format!("Counter/{name}"));
    let params: Vec<Json> = parameter
        .into_iter()
        .map(|(parameter, type_ref)| {
            let parameter_identity = format!("{identity}/{parameter}");
            json!({
                "identity": parameter_identity, "name": parameter,
                "typeRef": type_ref,
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&parameter_identity),
            })
        })
        .collect();
    json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {"modifies": [ident("Counter/value")], "creates": [], "deletes": []},
    })
}

const NATIVE_INTEGER: &str = "ix://filament/native/Integer";

/// The domain package; with `unbounded`, `Counter` also has `setTo(n:
/// Integer)`.
pub(crate) fn document(unbounded: bool) -> Vec<u8> {
    document_with(unbounded.then_some(NATIVE_INTEGER.to_owned()))
}

/// The domain package whose `Counter` also has `setTo(n: Int[0, 3])`: the
/// parameter is bounded by its declared type.
pub(crate) fn document_with_ranged_parameter() -> Vec<u8> {
    document_with(Some(ident("Level")))
}

fn document_with(parameter_type: Option<String>) -> Vec<u8> {
    let counter = ident("Counter");
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    let value = ident("Counter/value");
    let mut operations = vec![operation("inc", None)];
    if let Some(type_ref) = &parameter_type {
        operations.push(operation("setTo", Some(("n", type_ref))));
    }
    let population = ident("counters");
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            level(3),
            wire_type(&counter, "object_type", json!({
                "supertypes": [],
                "fields": [{
                    "identity": value, "name": "value", "typeRef": ident("Level"),
                    "presence": "required", "nullable": false, "defaultKind": "none",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                    "origin": origin(&value),
                }],
                "operations": operations,
                "relationships": [],
            })),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [counter], "extent": "closed", "origin": origin(&population),
        }],
    })
    .to_string()
    .into_bytes()
}

/// The native unit selecting `document` as `M`, with `body` after the
/// header.
pub(crate) fn unit_text(body: &str) -> String {
    unit_text_in(PACKAGE, body)
}

/// The native unit selecting `document`, the domain package `identity`, as
/// `M`, with `body` after the header.
pub(crate) fn unit_text_in(identity: &str, body: &str) -> String {
    unit_text_with_profiles(identity, "", body)
}

/// [`unit_text_in`]'s unit with `profiles`, further header lines, declared
/// after its own.
pub(crate) fn unit_text_with_profiles(identity: &str, profiles: &str, body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t0 = \"filament.temporal.infinite-trace/v1\";\n{profiles}\
         model M = \"{identity}\";\n\
         function Noop using v(): Boolean pure {{ true }}\n{body}"
    )
}

fn declarations(document: &[u8], body: &str) -> PackageDeclarations {
    declarations_in(PACKAGE, document, body)
}

/// The S3 declarations of [`unit_text_in`]'s unit.
pub(crate) fn declarations_in(identity: &str, document: &[u8], body: &str) -> PackageDeclarations {
    declarations_from_text(document, unit_text_in(identity, body))
}

/// The native unit of [`unit_text_in`] with an explicit model profile in its
/// header, for tests of model-aware helper admission.
pub(crate) fn declarations_with_model_profile(
    identity: &str,
    document: &[u8],
    body: &str,
) -> PackageDeclarations {
    let text = unit_text_in(identity, body).replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.value.complete/v1\";\nprofile m = \"filament.model.complete/v1\";",
    );
    declarations_from_text(document, text)
}

fn declarations_from_text(document: &[u8], text: String) -> PackageDeclarations {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let packages = fsl_model_intake::package_input([document]).unwrap();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("agent-ix", "counter"),
        "counter.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_text(&qsl3309_parser_context, text, fsl_cst::Limits::default())
    })
    .expect("the operation clauses parse");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("the unit assembles")
}

/// The checked package of `body` over `document`.
pub(crate) fn package(document: &[u8], body: &str) -> CheckedPackage {
    package_with_mode(document, body, CheckMode::Linked)
}

/// [`package`] checked under `mode`.
pub(crate) fn package_with_mode(document: &[u8], body: &str, mode: CheckMode) -> CheckedPackage {
    let graph = declarations(document, body)
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// [`package`] of [`unit_text_with_profiles`]'s unit.
pub(crate) fn package_with_profiles(document: &[u8], profiles: &str, body: &str) -> CheckedPackage {
    let text = unit_text_with_profiles(PACKAGE, profiles, body);
    let graph = declarations_from_text(document, text)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// [`package`] with the temporal profile `filament.temporal.complete/v1`, which
/// admits a `time` member (FR-230).
pub(crate) fn timed_package(document: &[u8], body: &str) -> CheckedPackage {
    let text = unit_text(body).replace(
        "profile t0 = \"filament.temporal.infinite-trace/v1\";",
        "profile t0 = \"filament.temporal.complete/v1\";",
    );
    let graph = declarations_from_text(document, text)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// [`package_with_clauses`] under the bounded profile `filament.temporal.event-position.false-extension/v1`
/// in place of infinite-trace.
pub(crate) fn bounded_package_with_clauses(
    document: &[u8],
    declared: &[(&str, &str, &str)],
) -> CheckedPackage {
    let text = declared
        .iter()
        .fold(unit_text(""), |text, (name, fairness, formula)| {
            text + &clause_text(name, fairness, formula)
        })
        .replace(
            "filament.temporal.infinite-trace/v1",
            "filament.temporal.event-position.false-extension/v1",
        );
    let graph = declarations_from_text(document, text)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// A package declaring the event-position clauses `bounded` and the
/// infinite-trace clauses `infinite` together (name, fairness, formula).
pub(crate) fn mixed_package_with_clauses(
    document: &[u8],
    bounded: &[(&str, &str, &str)],
    infinite: &[(&str, &str, &str)],
) -> (CheckedPackage, fsl_foundation::Source) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let mut text = unit_text("").replace(
        "profile t0 = \"filament.temporal.infinite-trace/v1\";",
        "profile t0 = \"filament.temporal.infinite-trace/v1\";\nprofile t1 = \"filament.temporal.event-position.false-extension/v1\";",
    );
    for (name, fairness, formula) in infinite {
        text += &clause_text(name, fairness, formula);
    }
    for (name, fairness, formula) in bounded {
        text += &clause_text(name, fairness, formula).replace(" using t0 ", " using t1 ");
    }
    let source = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("agent-ix", "counter"),
        "counter.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 parses the unit")
    .source()
    .clone();
    let graph = declarations_from_text(document, text)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    (CheckedPackage::link(graph), source)
}

/// The text of the temporal clause `name` over `c: M::Counter`, `on origin`,
/// whose formula is `formula` under infinite-trace.
pub(crate) fn clause_text(name: &str, fairness: &str, formula: &str) -> String {
    format!(
        "temporal {name} using t0 over (c: M::Counter) clock \"model-steps\" on origin {{ {fairness} {formula} }}\n"
    )
}

/// [`clause_text`] activated by `activation`, such as `on each (q: M::Counter)`.
pub(crate) fn clause_text_on(name: &str, activation: &str, formula: &str) -> String {
    format!(
        "temporal {name} using t0 over (c: M::Counter) clock \"model-steps\" {activation} {{ {formula} }}\n"
    )
}

/// The checked package of `body` over `document` declaring the one clause
/// `name`, activated by `activation`, and that clause.
pub(crate) fn package_with_activated_clause(
    document: &[u8],
    body: &str,
    name: &str,
    activation: &str,
    formula: &str,
) -> (CheckedPackage, CheckedTemporalClause) {
    let body = body.to_owned() + &clause_text_on(name, activation, formula);
    let graph = declarations(document, &body)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    let clause = graph.temporal_clauses()[0].clause().clone();
    (CheckedPackage::link(graph), clause)
}

/// The checked package of `body` over `document` with the clauses `declared`
/// (name, fairness, formula) written after it, and each clause the package
/// declares, in declaration order.
pub(crate) fn package_with_clauses(
    document: &[u8],
    body: &str,
    declared: &[(&str, &str, &str)],
) -> (CheckedPackage, Vec<CheckedTemporalClause>) {
    package_with_clauses_mode(document, body, declared, CheckMode::Linked)
}

/// [`package_with_clauses`] checked under `mode`.
pub(crate) fn package_with_clauses_mode(
    document: &[u8],
    body: &str,
    declared: &[(&str, &str, &str)],
    mode: CheckMode,
) -> (CheckedPackage, Vec<CheckedTemporalClause>) {
    let body = declared
        .iter()
        .fold(body.to_owned(), |text, (name, fairness, formula)| {
            text + &clause_text(name, fairness, formula)
        });
    let graph = declarations(document, &body)
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    let clauses = graph
        .temporal_clauses()
        .iter()
        .map(|node| node.clause().clone())
        .collect::<Vec<_>>();
    assert_eq!(clauses.len(), declared.len(), "{body}");
    (CheckedPackage::link(graph), clauses)
}

/// A subject's documents: the domain package and the snapshots.
pub(crate) struct Documents {
    pub(crate) document: Vec<u8>,
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    pub(crate) snapshots: fsl_semantics::model::observation::DocumentProvision,
}

impl Documents {
    pub(crate) fn new(document: Vec<u8>) -> Self {
        Self {
            packages: fsl_model_intake::package_input([document.as_slice()]).unwrap(),
            document,
            snapshots: BTreeMap::new(),
        }
    }

    /// An initialization snapshot named `name` of the counters `objects`,
    /// each `(key, value)`, provisioned here.
    pub(crate) fn start(&mut self, name: &str, objects: &[(&str, i64)]) -> DocumentRef {
        let objects: Vec<Json> = objects
            .iter()
            .map(|(key, value)| {
                json!({"key": key, "type": ident("Counter"),
                    "fields": {"value": {"integer": value.to_string()}}})
            })
            .collect();
        let header = json!({"identity": PACKAGE});
        let document = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": name},
            "observation": "current", "model": header,
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": ident("counters"), "complete": true,
                "objects": objects}],
        });
        let bytes = document.to_string().into_bytes();
        self.snapshots.insert(
            fsl_semantics::model::observation::document_reference(&bytes)
                .expect("a document names itself"),
            bytes,
        );
        DocumentRef {
            authority: "test".to_owned(),
            identity: name.to_owned(),
        }
    }

    /// The bytes of each provisioned snapshot, by label.
    pub(crate) fn snapshot_bytes(
        &self,
    ) -> impl Iterator<Item = (&fsl_semantics::model::observation::DocumentRef, &Vec<u8>)> {
        self.snapshots.iter()
    }
}

/// The instance of the counter `key` of `counters`.
pub(crate) fn instance(key: &str) -> ModelInstance {
    ModelInstance {
        population: self::key("counters"),
        key: key.to_owned(),
    }
}

/// The universe `{keys}` of `counters`.
pub(crate) fn universe(keys: &[&str]) -> Vec<PopulationUniverse> {
    vec![PopulationUniverse {
        population: key("counters"),
        keys: keys.iter().map(|key| (*key).to_owned()).collect(),
    }]
}

pub(crate) const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
    work_units: 1 << 30,
    result_units: 1 << 30,
    projection_bytes: 1 << 30,
};

pub(crate) const ZERO: ScalarLimits = ScalarLimits {
    integer_bits: 0,
    decimal_digits: 0,
    scale_expansion: 0,
    text_input_bytes: 0,
    text_scalars: 0,
    normalized_scalars: 0,
    unit_edges: 0,
    value_occurrences: 0,
    work_units: 0,
    result_units: 0,
    projection_bytes: 0,
};

/// The subject over `package` from `initial` with universe `keys`.
pub(crate) fn subject<'a>(
    package: &'a CheckedPackage,
    documents: &'a Documents,
    initial: Vec<DocumentRef>,
    keys: &[&str],
    meter: ScalarLimits,
) -> ModelSubject<'a> {
    ModelSubject {
        simulation: ModelSimulationRequest {
            emit: fsl_package::EmitLimits::fixture(),
            input: fsl_eval::simulation::model::ModelCheckInput::source(package),
            packages: &documents.packages,
            normalization: ModelNormalizationLimits::default(),
            snapshots: &documents.snapshots,
            initial,
            universes: universe(keys),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter,
        },
        proof_bounds: Vec::new(),
    }
}

/// The reference of the counter `object` in `package`'s universe rule.
pub(crate) fn reference(
    package: &CheckedPackage,
    documents: &Documents,
    object: &str,
) -> ObjectReference {
    let (effective, universe) = declared_type_universe_for(
        package.graph().model_selections(),
        &documents.packages,
        ModelNormalizationLimits::default(),
        &key("Counter"),
    )
    .expect("the universe derives")
    .expect("Counter is declared");
    ObjectReference::new(universe, effective, ObjectId::new(object).expect("an id"))
}

/// The `value` of the counter `object` at `state`.
pub(crate) fn value(state: &ModelSimState, object: &str) -> i64 {
    match state.state().populations[&key("counters")][object]
        .fields
        .get(&key("Counter/value"))
    {
        Some(Value::Integer(value)) => value.to_string().parse().expect("a small value"),
        other => panic!("{object}.value is not an integer: {other:?}"),
    }
}

/// The one atom of a TP-1 clause over `c`, as the predicate `atom` of the
/// bound counter's `value`: `Some(truth)`, or `None` for an undefined
/// division by zero.
pub(crate) struct Letters {
    pub(crate) atom: fn(i64) -> Option<bool>,
}

impl ModelLetters for Letters {
    crate::letters::unguarded!();

    fn reads(
        &self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
    ) -> crate::letters::Reads {
        crate::letters::unread()
    }

    fn atom(
        &self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        Ok(match (self.atom)(value(state, &instance.key)) {
            Some(true) => AtomReading::True,
            Some(false) => AtomReading::False,
            None => AtomReading::Undefined(UndefinedCause::Kernel(
                filament_exact::Undefined::DivisionByZero,
            )),
        })
    }
}
/// The checked package of a full unit `text` over `document`, for a unit
/// whose header differs from [`unit_text`]'s.
pub(crate) fn package_from_text(document: &[u8], text: &str) -> CheckedPackage {
    package_from_text_with_mode(document, text, CheckMode::Linked)
}

/// [`package_from_text`] checked under the selected mode, for partial functions.
pub(crate) fn package_from_text_with_mode(
    document: &[u8],
    text: &str,
    mode: CheckMode,
) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let packages = fsl_model_intake::package_input([document]).unwrap();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("agent-ix", "counter"),
        "counter.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_text(&qsl3309_parser_context, text, fsl_cst::Limits::default())
    })
    .expect("the operation clauses parse");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("the unit assembles")
    .check(
        mode,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// [`document`] (bounded) with the `counters` population declared
/// `symmetric` (FR-150), the annotation a reduction selection of FR-623
/// reads.
pub(crate) fn symmetric_document() -> Vec<u8> {
    let mut envelope: Json = serde_json::from_slice(&document(false)).expect("valid JSON");
    for population in envelope["populations"].as_array_mut().expect("populations") {
        population["symmetric"] = json!(true);
    }
    serde_json::to_vec(&envelope).expect("valid JSON")
}
