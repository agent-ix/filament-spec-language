// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-464 to TC-468 (FR-106, FR-107, FR-109).
//!
//! The domain package below (`test/nodes`) is a single self-referencing
//! `Node` type: `next: Reference<Node>` (optional), one closed population
//! `all_nodes`. `NoCycle` (`on M::Node at current { not reaches(self, self,
//! next) }`) is the one state clause every test shares; `isPositive`,
//! `seven` and `hasNext` are FR-109's `Function`-selection fixtures.
//!
//! **Scope note** (disclosed simplification, not a TC-465/468 gap this file
//! silently narrows): every FR-106 document here is a `current` snapshot
//! for `NoCycle`, an invariant. FR-106 check 11 (frame and delta) applies
//! only to an invocation document: the ConfigVersion sections below build
//! them for TC-466, and the `frame` submodule (TC-514, FR-115) runs check 11
//! as the thing under test through the `Frame` selection.

use fsl_package::EmitLimits;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroU64;

use filament_eval::CallFailure;
use filament_eval::FamilyOutcome;
use filament_exact::{
    ChargePoint, EffectiveId, FieldValue, InjectedDenial, LimitKind, Meter, NodeKey, ObjectId,
    ObjectReference, Outcome, Value,
};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::value::{CheckedPackageEvaluation, QualifiedName};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmittedObservations, ClauseSelection, ClauseSelectionInput, DocumentRef, Observation,
    ObservationLimits, Provisions, SelectedAnchor, SelectedObject,
};
use ix_trace_rs::trace;
use serde_json::json;

use super::{
    admit_clause_observations, run_clause, run_program_batch_with_compile, ClauseArgument,
    ClauseArgumentValue, ClauseDisposition, ClauseRunRefusal, ClauseRunRequest, ClauseRunSelection,
    ClauseRunSource, ClauseRunStage, ProgramBatchItemResult, ProgramBatchSelection,
    ProgramCompilationRequest, ValueInvariantsBatchRequest,
};
use crate::spine::Call;
use crate::spine::{
    default_accounting, CompileRefusal, ComposedUnit, DependencyInput, SpineLimits, SuppliedLibrary,
};

// Keep the oracle where the private fixture's actual package input is owned.
// Original refusals remain typed refusals; only a successful public S4 emission
// reaches the strict formatted-package comparison.
fn compose(
    identity: fsl_foundation::SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::PackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
) -> Result<ComposedUnit, Box<crate::spine::CompileRefusal>> {
    let original = crate::spine::compose(
        identity.clone(),
        path,
        bytes,
        packages,
        dependencies,
        limits,
    )?;
    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        identity.clone(),
        path,
        bytes,
        limits.source,
    )
    .expect("the original fixture passed S1");
    let formatted = fsl_cst::format::format_with_limit(&parsed, usize::MAX)
        .expect("the admitted private fixture formats");
    let mut formatted_limits = limits;
    formatted_limits.source.source_bytes = limits.source.source_bytes.max(formatted.len());
    let formatted_identity = identity;
    let reparsed = fsl_cst::parse(
        &parser_context,
        formatted_identity.clone(),
        path,
        formatted.as_bytes(),
        formatted_limits.source,
    )
    .expect("formatted S1 retains the owning limits");
    assert_eq!(
        fsl_cst::format::format_with_limit(&reparsed, usize::MAX).unwrap(),
        formatted,
        "{path}: private fixture second-pass bytes",
    );
    crate::spine::compose(
        formatted_identity,
        path,
        formatted.as_bytes(),
        packages,
        dependencies,
        formatted_limits,
    )
    .unwrap_or_else(|refusal| panic!("{path}: formatted private fixture refuses: {refusal:?}"));
    Ok(original)
}

#[trace("FR-003-AC-9")]
#[test]
fn private_clause_source_generators_keep_format_identity() {
    for (path, (unit, packages)) in [
        ("nodes.native", unit_and_packages()),
        ("config.native", config_version_unit_and_packages()),
        ("step2.native", config_version_step2_unit_and_packages()),
        ("step3.native", config_version_step3_unit_and_packages()),
    ] {
        compose(
            source(),
            path,
            unit.as_bytes(),
            &packages,
            &DependencyInput::default(),
            SpineLimits::default(),
        )
        .unwrap_or_else(|refusal| panic!("{path}: original fixture refuses: {refusal:?}"));
    }
}

const PACKAGE_IDENTITY: &str = "test/nodes";

fn node_type() -> String {
    format!("ix://{PACKAGE_IDENTITY}/Node")
}

fn population_identity() -> String {
    format!("ix://{PACKAGE_IDENTITY}/all_nodes")
}

/// The `test/nodes` domain package (Semantic IR 2.0.0): one `Node` type
/// with an optional self-reference `next`, one closed population.
fn domain_document() -> Vec<u8> {
    let node = node_type();
    let field_identity = format!("{node}/next");
    let population = population_identity();
    let envelope = json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {
            "identity": format!("ix://{PACKAGE_IDENTITY}/spec"),
            "version": "1.0.0",
            "dialect": "spec-bundle",
        },
        "package": {
            "identity": PACKAGE_IDENTITY,
            "version": "1.0.0",
            "mappingVersions": [],
            "profileVersions": [],
        },
        "occurrences": [],
        "extensions": [],
        "constructs": [
            {
                "kind": {"module": PACKAGE_IDENTITY, "name": "object_type"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.object-type/v1",
                },
            },
            {
                "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.population/v1",
                },
            },
        ],
        "types": [
            {
                "identity": node,
                "displayName": node,
                "kind": {"module": PACKAGE_IDENTITY, "name": "object_type"},
                "roles": [],
                "origin": {
                    "generated": {
                        "generatorIdentity": node,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [node],
                    }
                },
                "constraints": [],
                "extensions": [],
                "unknownPolicy": "reject",
                "supertypes": [],
                "fields": [
                    {
                        "identity": field_identity,
                        "name": "next",
                        "typeRef": node,
                        "presence": "optional",
                        "nullable": false,
                        "defaultKind": "none",
                        // `lower: 1` (not 0), matching the already-passing
                        // `fsl-semantics` `ConfigVersion` fixture's own
                        // optional self-reference field exactly: FR-104's
                        // `reaches` admits an edge field only when its
                        // *declared* type is a bare `Reference<T>` (never
                        // `Option<Reference<T>>`) -- `next`'s wire
                        // `presence: "optional"` alone (not `multiplicity`)
                        // is what lets an object omit it, and FR-106's own
                        // admission (`document.rs`'s `admit_object_field`)
                        // reads that same `presence`, not `multiplicity`.
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        "origin": {
                            "generated": {
                                "generatorIdentity": field_identity,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [field_identity],
                            }
                        },
                    },
                ],
                "operations": [],
            },
        ],
        "populations": [
            {
                "identity": population,
                "displayName": population,
                "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
                "members": [node],
                "extent": "closed",
                "origin": {
                    "generated": {
                        "generatorIdentity": population,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [population],
                    }
                },
            },
        ],
    });
    envelope.to_string().into_bytes()
}

/// The unit text selecting [`domain_document`] as model alias `M`, plus
/// `NoCycle` and the `Function`-selection fixtures.
fn unit_and_packages() -> (String, fsl_semantics::model::intake::PackageInput) {
    let document = domain_document();
    let packages = fsl_semantics::model::intake::package_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {PACKAGE_IDENTITY:?};\n\
         invariant NoCycle using v on M::Node at current {{ not reaches(self, self, next) }}\n\
         function isPositive using v(n: Integer): Boolean pure {{ n > 0 }}\n\
         function seven using v(): Integer pure {{ 7 }}\n\
         function hasNext using v(n: M::Node): Boolean pure {{ present(deref(n).next) }}\n"
    );
    (unit, packages)
}

fn source() -> fsl_foundation::SourceIdentity {
    fsl_foundation::SourceIdentity::new("agent-ix", "clause-run-fixture")
}

fn compiled() -> ComposedUnit {
    let (unit, packages) = unit_and_packages();
    compose(
        source(),
        "clause-run.native",
        unit.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("compile refused: {refusal:?}"))
}

/// FR-868: the closed `model` header, `{"identity": I}`.
fn model_header_json() -> serde_json::Value {
    json!({ "identity": PACKAGE_IDENTITY })
}

fn document_identity_json(label: &DocumentRef) -> serde_json::Value {
    json!({
        "authority": label.authority,
        "identity": label.identity,
    })
}

/// A snapshot document naming `label`, admitting the given `next` chain in
/// population `all_nodes` (each entry a `(key, next_key)` pair; `None`
/// means `next` is absent), observed `current`.
fn snapshot_bytes(label: &DocumentRef, chain: &[(&str, Option<&str>)]) -> Vec<u8> {
    let population = population_identity();
    let node = node_type();
    let objects: Vec<_> = chain
        .iter()
        .map(|(key, next)| {
            let next_field = match next {
                Some(next_key) => {
                    json!({"present": {"reference": {"population": population, "key": next_key}}})
                }
                None => json!({"absent": {}}),
            };
            json!({
                "key": key,
                "type": node,
                "fields": {"next": next_field},
            })
        })
        .collect();
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": "current",
        "anchor": {"kind": "initialization", "name": "init"},
        "model": model_header_json(),
        "populations": [
            {"population": population, "complete": true, "objects": objects},
        ],
    });
    value.to_string().into_bytes()
}

/// A [`ClauseSelection`] naming `NoCycle` at `label`'s snapshot, self object
/// `self_key` in `all_nodes`.
fn no_cycle_selection(label: DocumentRef, self_key: &str) -> ClauseSelection {
    ClauseSelection {
        name: "NoCycle".to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: label,
            anchor: SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Initialization,
                name: "init".to_owned(),
            },
            self_object: Some(SelectedObject {
                population: population_identity(),
                key: self_key.to_owned(),
            }),
        },
    }
}

/// A `Node` object reference in a single hand-picked universe -- the
/// evaluator never resolves a universe by name, only by reference equality
/// (FR-107), so one arbitrary universe for the whole environment suffices.
fn node_reference(node_effective: EffectiveId, key: &str) -> ObjectReference {
    ObjectReference::new(
        crate::spine::fixture_ids::universe(7),
        node_effective,
        ObjectId::new(key.to_owned()).expect("non-empty key"),
    )
}

/// An [`ObjectEnvironment`] of `Node` objects along `chain`, each pointing
/// to the next; the last object's `next` is absent.
fn node_environment(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    node_effective: EffectiveId,
    chain: &[&str],
) -> ObjectEnvironment {
    let mut objects = Vec::with_capacity(chain.len());
    for (index, key) in chain.iter().enumerate() {
        let next = chain.get(index + 1).map(|next_key| {
            FieldValue::Present(Value::Reference(node_reference(
                node_effective.clone(),
                next_key,
            )))
        });
        objects.push((
            node_reference(node_effective.clone(), key),
            vec![("next", next.unwrap_or(FieldValue::Absent))],
        ));
    }
    ObjectEnvironment::new(
        ObjectClosure::new(types, objects, &[]).expect("the chain is internally closed"),
    )
}

fn no_cycle_observations(
    clause_identity: filament_exact::NodeKey,
    environment: ObjectEnvironment,
    self_object: ObjectReference,
) -> AdmittedObservations {
    AdmittedObservations {
        usage: fsl_semantics::model::observation::AdmissionUsage::default(),
        clause: clause_identity,
        current: Some(Observation {
            identity: DocumentRef {
                authority: "test".to_owned(),
                identity: "snap".to_owned(),
            },
            environment,
            populations: BTreeMap::from([(population_identity(), true)]),
            out_of_range: Vec::new(),
        }),
        pre: None,
        post: None,
        self_object,
        self_population: None,
        invocation: None,
        self_kind: fsl_semantics::model::observation::SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: Vec::new(),
        value_origins: Default::default(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    }
}

fn boolean_outcome(evaluation: filament_eval::Evaluation) -> bool {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => value,
        other => panic!("expected a completed Boolean outcome, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// FR-107: S6a `ProtocolClause` evaluation and the `reaches` charge log.
// ---------------------------------------------------------------------------

/// FR-107-AC-3 (TC-466 step 3): `NoCycle` over an acyclic chain `a -> b ->
/// c` completes `true` (`self` -- `a` -- never reaches itself), and the
/// `reaches` walk's own charges (filtered out of the full log, which also
/// carries the enclosing `not`'s own accounting, not this AC's concern) are
/// exactly `[graph.expand, graph.edge, graph.expand, graph.edge,
/// graph.expand, graph.result-retain]`: one expansion to enqueue `a`
/// itself, then one expand-and-edge pair per BFS step that discovers a new
/// object (`a` to `b`, `b` to `c`), then the walk exhausts the chain with
/// no match before the closing retain.
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn no_cycle_completes_true_with_the_expected_reaches_charge_log() {
    let compiled = compiled();
    let package = &compiled.package;
    let graph = package.graph();
    let clause = graph.state_clause("NoCycle").expect("NoCycle is declared");
    let node_effective = clause.context();
    let types = graph.scope().types();
    let environment = node_environment(types, node_effective.clone(), &["a", "b", "c"]);
    let observations = no_cycle_observations(
        clause.identity(),
        environment,
        node_reference(node_effective.clone(), "a"),
    );

    let mut meter = Meter::new(default_accounting(1_000_000));
    let name = QualifiedName::unqualified("NoCycle").unwrap();
    let evaluation = package
        .evaluate_clause(&name, &observations, &mut meter)
        .expect("NoCycle evaluates")
        .evaluation;
    assert!(boolean_outcome(evaluation), "a -> b -> c never reaches a");
    let graph_charges: Vec<_> = meter
        .admitted_charges()
        .iter()
        .map(|charge| charge.point)
        .filter(|point| {
            matches!(
                point,
                ChargePoint::GraphExpand | ChargePoint::GraphEdge | ChargePoint::GraphResultRetain
            )
        })
        .collect();
    assert_eq!(
        graph_charges,
        [
            ChargePoint::GraphExpand,
            ChargePoint::GraphEdge,
            ChargePoint::GraphExpand,
            ChargePoint::GraphEdge,
            ChargePoint::GraphExpand,
            ChargePoint::GraphResultRetain,
        ]
    );
}

/// FR-107-AC-3: over a cyclic chain `a -> b -> a`, `NoCycle` completes
/// `false` (`self` does reach itself).
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn no_cycle_completes_false_over_a_cycle() {
    let compiled = compiled();
    let package = &compiled.package;
    let graph = package.graph();
    let clause = graph.state_clause("NoCycle").expect("NoCycle is declared");
    let node_effective = clause.context();
    let types = graph.scope().types();
    // A two-node cycle: `a`'s `next` is `b`, `b`'s `next` is `a`.
    let environment = ObjectEnvironment::new(
        ObjectClosure::new(
            types,
            vec![
                (
                    node_reference(node_effective.clone(), "a"),
                    vec![(
                        "next",
                        FieldValue::Present(Value::Reference(node_reference(
                            node_effective.clone(),
                            "b",
                        ))),
                    )],
                ),
                (
                    node_reference(node_effective.clone(), "b"),
                    vec![(
                        "next",
                        FieldValue::Present(Value::Reference(node_reference(
                            node_effective.clone(),
                            "a",
                        ))),
                    )],
                ),
            ],
            &[],
        )
        .expect("the two-node cycle is internally closed"),
    );
    let observations = no_cycle_observations(
        clause.identity(),
        environment,
        node_reference(node_effective.clone(), "a"),
    );
    let mut meter = Meter::new(default_accounting(1_000_000));
    let name = QualifiedName::unqualified("NoCycle").unwrap();
    let evaluation = package
        .evaluate_clause(&name, &observations, &mut meter)
        .expect("NoCycle evaluates")
        .evaluation;
    assert!(!boolean_outcome(evaluation), "a -> b -> a reaches a");
}

/// FR-107 (`InputRefusal::UnknownClause`): a name resolving to no state
/// clause of the package refuses before any charge.
#[trace("TC-467", "FR-107-AC-5")]
#[test]
fn evaluate_clause_refuses_an_unknown_clause_name() {
    let compiled = compiled();
    let package = &compiled.package;
    let graph = package.graph();
    let clause = graph.state_clause("NoCycle").expect("NoCycle is declared");
    let node_effective = clause.context();
    let types = graph.scope().types();
    let environment = node_environment(types, node_effective.clone(), &["a"]);
    let observations = no_cycle_observations(
        clause.identity(),
        environment,
        node_reference(node_effective.clone(), "a"),
    );
    let mut meter = Meter::new(default_accounting(1_000_000));
    let name = QualifiedName::unqualified("NoSuchClause").unwrap();
    let failure = package
        .evaluate_clause(&name, &observations, &mut meter)
        .expect_err("no clause named NoSuchClause");
    assert!(matches!(
        failure,
        CallFailure::Input(InputRefusal::UnknownClause(_))
    ));
    assert!(
        meter.admitted_charges().is_empty(),
        "no charge before admission"
    );
}

/// FR-107 (`InputRefusal::ObservationsMismatch`): observations minted for
/// one clause's identity refuse when named against a different clause.
#[trace("TC-467", "FR-107-AC-5")]
#[test]
fn evaluate_clause_refuses_observations_admitted_for_another_clause() {
    let compiled = compiled();
    let package = &compiled.package;
    let graph = package.graph();
    let clause = graph.state_clause("NoCycle").expect("NoCycle is declared");
    let node_effective = clause.context();
    let types = graph.scope().types();
    let environment = node_environment(types, node_effective.clone(), &["a"]);
    // A clause identity that is not `NoCycle`'s own -- any other `NodeKey`
    // disagrees.
    assert_ne!(
        clause.identity(),
        filament_exact::NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("node".into())],
            9
        )
        .expect("a fixture key")
    );
    let wrong_identity = filament_exact::NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text("node".into())],
        9,
    )
    .expect("a fixture key");
    let observations = no_cycle_observations(
        wrong_identity,
        environment,
        node_reference(node_effective.clone(), "a"),
    );
    let mut meter = Meter::new(default_accounting(1_000_000));
    let name = QualifiedName::unqualified("NoCycle").unwrap();
    let failure = package
        .evaluate_clause(&name, &observations, &mut meter)
        .expect_err("the observations were admitted for a different identity");
    assert!(matches!(
        failure,
        CallFailure::Input(InputRefusal::ObservationsMismatch)
    ));
    assert!(
        meter.admitted_charges().is_empty(),
        "no charge before the identity check"
    );
}

/// FR-107 determinism: the same observations evaluate to the same outcome
/// and the same charge log on a second, independent run.
#[trace("TC-467", "FR-107-AC-6")]
#[test]
fn evaluate_clause_is_deterministic() {
    let compiled = compiled();
    let package = &compiled.package;
    let graph = package.graph();
    let clause = graph.state_clause("NoCycle").expect("NoCycle is declared");
    let node_effective = clause.context();
    let types = graph.scope().types();

    let run = |environment: ObjectEnvironment, self_key: &str| {
        let observations = no_cycle_observations(
            clause.identity(),
            environment,
            node_reference(node_effective.clone(), self_key),
        );
        let mut meter = Meter::new(default_accounting(1_000_000));
        let name = QualifiedName::unqualified("NoCycle").unwrap();
        let evaluation = package
            .evaluate_clause(&name, &observations, &mut meter)
            .unwrap()
            .evaluation;
        (
            boolean_outcome(evaluation),
            meter.admitted_charges().to_vec(),
        )
    };
    // Every `test/nodes` case that reaches S6a (TC-467 step 3): the
    // acyclic chain (`Completed(true)`) and a two-node cycle
    // (`Completed(false)`), each run twice, giving equal outcomes and equal
    // charge logs.
    assert_eq!(
        run(
            node_environment(types, node_effective.clone(), &["a", "b", "c"]),
            "a"
        ),
        run(
            node_environment(types, node_effective.clone(), &["a", "b", "c"]),
            "a"
        )
    );
    let cycle = || {
        ObjectEnvironment::new(
            ObjectClosure::new(
                types,
                vec![
                    (
                        node_reference(node_effective.clone(), "a"),
                        vec![(
                            "next",
                            FieldValue::Present(Value::Reference(node_reference(
                                node_effective.clone(),
                                "b",
                            ))),
                        )],
                    ),
                    (
                        node_reference(node_effective.clone(), "b"),
                        vec![(
                            "next",
                            FieldValue::Present(Value::Reference(node_reference(
                                node_effective.clone(),
                                "a",
                            ))),
                        )],
                    ),
                ],
                &[],
            )
            .expect("the two-node cycle is internally closed"),
        )
    };
    assert_eq!(run(cycle(), "a"), run(cycle(), "a"));
}

/// TC-467 step 1 (FR-107-AC-4): a zero-budget meter completes `Incomplete`
/// -- an S6a `Outcome::Incomplete` is, by FR-107's own Behavior section
/// (`FR-107-evaluate-state-clauses-at-s6a.md:95-100`), always catalog code
/// `resource_exhausted`/`insufficient-next-charge` with no truth value, the
/// same charge point the zero-budget meter first denies (`WorkUnits`, the
/// only limit `default_accounting` sets); the same call with the default
/// budget then completes `true`, never a fault or a silent truncation.
#[trace("TC-467", "FR-107-AC-4")]
#[test]
fn evaluate_clause_reports_incomplete_when_the_meter_is_exhausted() {
    let compiled = compiled();
    let package = &compiled.package;
    let graph = package.graph();
    let clause = graph.state_clause("NoCycle").expect("NoCycle is declared");
    let node_effective = clause.context();
    let types = graph.scope().types();
    let environment = node_environment(types, node_effective.clone(), &["a", "b", "c"]);
    let observations = no_cycle_observations(
        clause.identity(),
        environment,
        node_reference(node_effective, "a"),
    );
    let name = QualifiedName::unqualified("NoCycle").unwrap();

    let mut exhausted_meter = Meter::new(default_accounting(0));
    let exhausted = package
        .evaluate_clause(&name, &observations, &mut exhausted_meter)
        .expect("an exhausted meter is a kernel outcome, not a fault")
        .evaluation;
    match exhausted.outcome {
        FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
            assert_eq!(
                incomplete.limit_kind,
                filament_exact::LimitKind::WorkUnits,
                "a zero work_units budget denies the first work_units charge"
            );
        }
        other => panic!("expected Incomplete, got {other:?}"),
    }

    let mut default_meter = Meter::new(default_accounting(1_000_000));
    let completed = package
        .evaluate_clause(&name, &observations, &mut default_meter)
        .expect("the default budget evaluates cleanly")
        .evaluation;
    assert!(
        boolean_outcome(completed),
        "a -> b -> c never reaches a, with the default budget"
    );
}

// ---------------------------------------------------------------------------
// FR-109: `run_clause`.
// ---------------------------------------------------------------------------

fn request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = unit_and_packages();
    ClauseRunRequest {
        clocks: Default::default(),
        source: ClauseRunSource::Program {
            identity: source(),
            path: "clause-run.native".to_owned(),
            bytes: unit.into_bytes(),
        },
        packages,
        dependencies: DependencyInput::default(),
        snapshots: BTreeMap::new(),
        invocations: BTreeMap::new(),
        selection,
        package_name: "fixture".to_owned(),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: default_accounting(1_000_000),
    }
}

/// A healthy-parent (acyclic) or violating-parent (cyclic) `NoCycle`
/// request, for FR-109-AC-1 and FR-109-AC-5.
fn no_cycle_request(chain: &[(&str, Option<&str>)]) -> (ClauseRunRequest, DocumentRef) {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let bytes = snapshot_bytes(&label, chain);
    let selection = no_cycle_selection(label.clone(), "a");

    let mut request = request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    (request, label)
}

/// TC-468 (FR-109-AC-1): a `Clause` selection over a `current` snapshot of
/// an acyclic chain evaluates `NoCycle` to `Completed(Boolean(true))`, and
/// a cyclic chain to `Completed(Boolean(false))`; both carry the
/// usage
/// (`FR-109-run-a-state-clause-through-the-spine.md:149`).
#[trace("TC-468", "FR-109-AC-1", "FR-109-AC-6")]
#[test]
fn run_clause_evaluates_a_clause_selection() {
    let (request, _label) = no_cycle_request(&[("a", Some("b")), ("b", None)]);
    let report = run_clause(request).expect("a well-formed request always reports");
    match report.disposition {
        ClauseDisposition::Evaluate(super::CallOutcome::Completed(super::CallValue::Boolean(
            value,
        ))) => {
            assert!(value, "a -> b -> (nothing) never reaches a");
        }
        other => panic!("expected Evaluate(Completed(Boolean(true))), got {other:?}"),
    }
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Success
    );
    assert_eq!(report.disposition.truth(), Some(true));
    assert_eq!(report.disposition.category().exit_code(), 0);

    assert!(
        report.usage.evaluation_admissions > 0,
        "the evaluation meter's charges are reported"
    );
}

#[test]
#[trace("TC-792", "FR-100-AC-16")]
fn tc_792_native_argument_refusal_preserves_typed_fields() {
    let (request, _) = no_cycle_request(&[("a", Some("b")), ("b", None)]);
    let mut report = run_clause(request).expect("the fixture compiles");
    report.basis = crate::proof_result::SettlementBasis::Unavailable;
    report.disposition =
        ClauseDisposition::ArgumentRefusal(Box::new(crate::spine::RunRefusal::Admission {
            position: 2,
            refusal: fsl_semantics::model::normalize::ModelRefusal {
                code: fsl_foundation::diagnostic::Code::ForeignReference,
                cause: fsl_semantics::model::normalize::ModelRefusalCause::ForeignType {
                    member: "w".to_owned(),
                    type_name: filament_checked::key::DeclarationKey::fixture("foreign/W"),
                },
                detail: "foreign type".to_owned(),
            },
        }));
    let bytes = crate::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        value["disposition"]["refusal"]["fields"],
        serde_json::json!({
            "position": "2",
            "member": "w",
            "type": "test/orders/foreign/W"
        })
    );
}

/// TC-468 (FR-109-AC-1): the violating-parent case (a cycle) reports
/// `violation`, `truth: false`, exit 10.
#[trace("TC-468", "FR-109-AC-1")]
#[test]
fn run_clause_reports_a_violation_over_a_cyclic_chain() {
    let (request, _label) = no_cycle_request(&[("a", Some("b")), ("b", Some("a"))]);
    let report = run_clause(request).expect("a well-formed request always reports");
    match report.disposition {
        ClauseDisposition::Evaluate(super::CallOutcome::Completed(super::CallValue::Boolean(
            value,
        ))) => {
            assert!(!value, "a -> b -> a reaches a");
        }
        other => panic!("expected Evaluate(Completed(Boolean(false))), got {other:?}"),
    }
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(report.disposition.truth(), Some(false));
    assert_eq!(report.disposition.category().exit_code(), 10);
}

/// TC-468 (FR-109-AC-5): running one request twice gives equal reports,
/// including usage.
#[trace("TC-468", "FR-109-AC-5")]
#[test]
fn running_the_same_request_twice_gives_equal_reports_including_usage() {
    let (request_one, _) = no_cycle_request(&[("a", Some("b")), ("b", None)]);
    let (request_two, _) = no_cycle_request(&[("a", Some("b")), ("b", None)]);
    let report_one = run_clause(request_one).expect("a well-formed request always reports");
    let report_two = run_clause(request_two).expect("a well-formed request always reports");

    assert_eq!(
        report_one.disposition.truth(),
        report_two.disposition.truth()
    );
    assert_eq!(
        report_one.disposition.category(),
        report_two.disposition.category()
    );
    assert_eq!(
        report_one.disposition.category().exit_code(),
        report_two.disposition.category().exit_code()
    );
    assert_eq!(
        report_one.usage.evaluation_admissions,
        report_two.usage.evaluation_admissions
    );
    assert_eq!(
        report_one.usage.evaluation_consumed,
        report_two.usage.evaluation_consumed
    );
    assert!(
        report_one.usage.evaluation_admissions > 0,
        "evaluating NoCycle admits at least one charge"
    );
}

/// TC-468 (FR-109-AC-2): a `Clause` selection naming an undeclared clause
/// refuses at stage `select`, `missing_declaration`.
#[trace("TC-468", "FR-109-AC-2")]
#[test]
fn run_clause_reports_missing_name_for_an_unknown_clause() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[("a", None)]);
    let mut selection = no_cycle_selection(label, "a");
    selection.name = "NoSuchClause".to_owned();

    let mut request = request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    assert!(matches!(
        report.disposition,
        ClauseDisposition::MissingName { .. }
    ));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Select);
    assert_eq!(report.disposition.category().exit_code(), 20);
}

/// TC-468 (FR-109-AC-3): a `Function` selection over an `Integer` argument
/// evaluates `isPositive` to `Completed(Boolean(true))`.
#[trace("TC-468", "FR-109-AC-3")]
#[test]
fn run_clause_evaluates_a_function_selection_with_an_integer_argument() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[]);

    let mut request = request(ClauseRunSelection::Function {
        name: "isPositive".to_owned(),
        arguments: vec![ClauseArgument {
            parameter: "n".to_owned(),
            value: ClauseArgumentValue::Integer(5),
        }],
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    match report.disposition {
        ClauseDisposition::Evaluate(super::CallOutcome::Completed(super::CallValue::Boolean(
            value,
        ))) => {
            assert!(value);
        }
        other => panic!("expected Evaluate(Completed(Boolean(true))), got {other:?}"),
    }
}

/// TC-468 (FR-109-AC-4): a `Function` selection over a `Reference` argument
/// resolves it in the current snapshot (`ObjectClosure::find`,
/// `population_universe`) and evaluates `hasNext`.
#[trace("TC-468", "FR-109-AC-4")]
#[test]
fn run_clause_evaluates_a_function_selection_with_a_reference_argument() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[("a", Some("b")), ("b", None)]);

    let mut request = request(ClauseRunSelection::Function {
        name: "hasNext".to_owned(),
        arguments: vec![ClauseArgument {
            parameter: "n".to_owned(),
            value: ClauseArgumentValue::Reference {
                population: population_identity(),
                key: "a".to_owned(),
            },
        }],
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    match report.disposition {
        ClauseDisposition::Evaluate(super::CallOutcome::Completed(super::CallValue::Boolean(
            value,
        ))) => {
            assert!(value, "a has a next (b)");
        }
        other => panic!("expected Evaluate(Completed(Boolean(true))), got {other:?}"),
    }
}

/// FR-109-AC-4's own worked example: naming an object no admitted snapshot
/// holds refuses at stage `admit`, `invalid_runtime_input`/
/// `wrong-role-mapping`.
#[trace("TC-468", "FR-109-AC-4")]
#[test]
fn run_clause_refuses_an_unresolved_reference_argument() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[("a", None)]);

    let mut request = request(ClauseRunSelection::Function {
        name: "hasNext".to_owned(),
        arguments: vec![ClauseArgument {
            parameter: "n".to_owned(),
            value: ClauseArgumentValue::Reference {
                population: population_identity(),
                key: "ghost".to_owned(),
            },
        }],
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    assert_eq!(report.disposition.stage(), ClauseRunStage::Admit);
    match report.disposition {
        ClauseDisposition::Admit(fsl_semantics::model::observation::AdmissionFailure::Refused(
            ref record,
        )) => {
            assert_eq!(
                record.catalog.code(),
                fsl_foundation::diagnostic::Code::InvalidRuntimeInput.as_str()
            );
            assert_eq!(record.catalog.cause(), "wrong-role-mapping");
        }
        other => panic!("expected Admit(Refused(..)), got {other:?}"),
    }
}

/// TC-468 (FR-109-AC-5): a `Function` selection naming a non-`Boolean`
/// function refuses `NotAPredicate`, before any admission or evaluation.
#[trace("TC-468", "FR-109-AC-5")]
#[test]
fn run_clause_reports_not_a_predicate_for_an_integer_function() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[]);

    let mut request = request(ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    assert!(matches!(
        report.disposition,
        ClauseDisposition::NotAPredicate { .. }
    ));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Select);
}

/// TC-2951 / FR-867-AC-4: a selected integer function keeps its typed
/// diagnostic in the outcome item, and its native result is accepted by the
/// strict public reader.
#[trace("TC-2951", "FR-867-AC-4")]
#[test]
fn integer_function_claim_refusal_round_trips_with_typed_diagnostic() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "integer-claim-snapshot".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[]);
    let mut request = request(ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).expect("the claim selection is formed");

    let item = crate::OutcomeItem::from_clause_run(crate::RequestIndex::new(0), "seven", &report)
        .expect("a refusal is an outcome item");
    let item = serde_json::to_value(item).expect("the item serializes");
    assert_eq!(
        item["diagnostic"],
        json!({
            "code": "ill_typed",
            "cause": "type-mismatch",
            "detail": {
                "function": "seven",
                "expected": "Boolean",
                "actual": "Integer",
            },
        })
    );

    let native = crate::spine::write_clause_run_result(&report).expect("the refusal serializes");
    let value: serde_json::Value = serde_json::from_slice(&native).expect("valid result JSON");
    assert_eq!(
        value["disposition"]["refusal"]["fields"],
        json!({"name": "seven"})
    );
    assert!(
        value["disposition"]["refusal"]["message"]
            .as_str()
            .is_some_and(|message| message.contains("seven") && message.contains("Integer")),
        "the refusal message names the selection and its type: {value}"
    );
    assert!(
        matches!(
            crate::spine::read_native_run_result(&native),
            Ok(crate::spine::NativeRunResult::Clause(_))
        ),
        "the strict reader accepts the typed selection refusal"
    );
}

/// TC-2951 / FR-867-AC-4: an unknown function selection round-trips through
/// the strict native result reader with its catalog name intact.
#[trace("TC-2951", "FR-867-AC-4")]
#[test]
fn unknown_function_claim_refusal_round_trips_with_name() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "unknown-claim-snapshot".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[]);
    let mut request = request(ClauseRunSelection::Function {
        name: "nope".to_owned(),
        arguments: Vec::new(),
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).expect("the claim selection is formed");

    let native = crate::spine::write_clause_run_result(&report).expect("the refusal serializes");
    let value: serde_json::Value = serde_json::from_slice(&native).expect("valid result JSON");
    assert_eq!(
        value["disposition"]["refusal"]["fields"],
        json!({"name": "nope"})
    );
    assert!(
        matches!(
            crate::spine::read_native_run_result(&native),
            Ok(crate::spine::NativeRunResult::Clause(_))
        ),
        "the strict reader accepts the unknown function selection"
    );
}

/// TC-2951 / FR-867-AC-4: a Boolean function selection remains a tested item.
#[trace("TC-2951", "FR-867-AC-4")]
#[test]
fn boolean_function_claim_round_trips_as_tested() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "boolean-claim-snapshot".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[]);
    let mut request = request(ClauseRunSelection::Function {
        name: "isPositive".to_owned(),
        arguments: vec![ClauseArgument {
            parameter: "n".to_owned(),
            value: ClauseArgumentValue::Integer(5),
        }],
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).expect("the claim selection is formed");

    let item =
        crate::OutcomeItem::from_clause_run(crate::RequestIndex::new(0), "isPositive", &report)
            .expect("a successful claim is an outcome item");
    assert_eq!(item.result(), crate::ItemLabel::Tested);
    let item = serde_json::to_value(item).expect("the tested item serializes");
    assert!(item.get("diagnostic").is_none());

    let native = crate::spine::write_clause_run_result(&report).expect("the result serializes");
    assert!(matches!(
        crate::spine::read_native_run_result(&native),
        Ok(crate::spine::NativeRunResult::Clause(_))
    ));
}

/// [`ClauseRunRefusal::EmptySource`]: an empty unit refuses before any
/// stage runs. Not one of FR-109's own AC rows (`ClauseRunRefusal` is only
/// for a request that cannot be formed, distinct from every `ClauseRunReport`
/// the AC table describes), so tagged by TC-468 alone.
#[trace("TC-468")]
#[test]
fn run_clause_refuses_an_empty_source() {
    let mut request = request(ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: DocumentRef {
            authority: "test".to_owned(),
            identity: "snap".to_owned(),
        },
        snapshot_path: None,
    });
    request.source = ClauseRunSource::Program {
        identity: source(),
        path: "clause-run.native".to_owned(),
        bytes: Vec::new(),
    };
    assert!(matches!(
        run_clause(request),
        Err(ClauseRunRefusal::EmptySource)
    ));
}

/// TC-468 step 2 (FR-109-AC-2): no domain package bytes supplied for the
/// unit's `model` declaration refuses at stage `compile`,
/// `missing_import`/`missing-selection`, exit 20.
#[trace("TC-468", "FR-109-AC-2")]
#[test]
fn run_clause_reports_missing_import_when_no_package_bytes_are_supplied() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let mut request = request(ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: label,
        snapshot_path: None,
    });
    // No snapshot bytes are inserted either: the request never gets past
    // compile, so nothing would be read even if a snapshot were named.
    request.packages = fsl_semantics::model::intake::PackageInput::new();
    let report = run_clause(request).unwrap();
    match &report.disposition {
        ClauseDisposition::Compile(refusal) => {
            assert_eq!(
                refusal.code(),
                fsl_foundation::diagnostic::Code::MissingImport
            );
            assert!(
                matches!(refusal.as_ref(), super::CompileRefusal::Intake { .. }),
                "expected an Intake refusal, got {refusal:?}"
            );
        }
        other => panic!("expected Compile(Intake(..)), got {other:?}"),
    }
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    assert_eq!(report.disposition.category().exit_code(), 20);
}

/// FR-255-AC-1 (QSL-745): a model-normalization ceiling and the intake byte
/// limit reached while a clause run compiles are written to the native run
/// result as `resource_exhausted` refusals with FR-255 Behavior 1's typed
/// fields: the retained charge for the denied charge, and `kind`, `bound`,
/// `actual`, `setting` for intake's size ceiling.
#[trace("TC-720", "FR-255-AC-1")]
#[test]
fn run_clause_writes_the_caller_budget_fields_of_a_compile_ceiling() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let selection = || ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: label.clone(),
        snapshot_path: None,
    };
    let refusal_of = |request: ClauseRunRequest| {
        let report = run_clause(request).unwrap();
        let bytes = crate::spine::write_clause_run_result(&report).unwrap();
        let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(value["disposition"]["stage"], "compile");
        value["disposition"]["refusal"].clone()
    };

    let mut starved = request(selection());
    starved.limits.model.work_units = 1;
    let refusal = refusal_of(starved);
    assert_eq!(refusal["code"], "resource_exhausted");
    assert_eq!(refusal["cause"], "insufficient-next-charge");
    let fields = &refusal["fields"];
    assert_eq!(fields["setting"], "model.work_units");
    assert_eq!(fields["limit"], "1");
    assert_eq!(fields["stage"], "model-normalization");
    assert_eq!(fields["accounting_contract"], "ModelNormalizationLimitsV1");
    assert_eq!(fields["limit_kind"], "work_units");
    for name in ["actual", "consumed", "next_charge", "charge_point"] {
        assert!(fields.get(name).is_some(), "`{name}` is retained");
    }

    let mut oversize = request(selection());
    oversize.limits.model.intake = fsl_foundation::IntakeLimits::default().with_input_bytes(1);
    let refusal = refusal_of(oversize);
    assert_eq!(refusal["code"], "resource_exhausted");
    assert_eq!(refusal["cause"], "intake-limit-exceeded");
    assert_eq!(refusal["fields"]["kind"], "input-bytes-exceeded");
    assert_eq!(refusal["fields"]["bound"], "1");
    assert_eq!(refusal["fields"]["setting"], "intake.input_bytes");
    assert!(refusal["fields"]["actual"]
        .as_str()
        .is_some_and(|actual| actual != "1"));
}

// ---------------------------------------------------------------------------
// FR-106 check 1.6: unknown top-level members report document order, not
// alphabetical order.
// ---------------------------------------------------------------------------

/// TC-465 (FR-106-AC-2): a snapshot document with two unknown top-level
/// members, "zzz_unknown" then "aaa_unknown" in the document's own text
/// order -- the reverse of their alphabetical order -- refuses naming
/// "zzz_unknown", the document-order-first one, never "aaa_unknown", the
/// alphabetically-first one. Before `OrderedJson` (this ticket's own fix,
/// `fsl-semantics/src/model/observation/ordered_json.rs`), `read_document`
/// walked a `serde_json::Value`'s `BTreeMap`-backed object and would have
/// named "aaa_unknown" instead.
#[trace("TC-465", "FR-106-AC-2")]
#[test]
fn run_clause_reports_the_document_order_first_unknown_member_not_the_alphabetical_one() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    // Hand-written text, not `serde_json::json!` + `.to_string()`: without
    // the crate-wide `preserve_order` feature (deliberately off, see
    // `ordered_json.rs`'s own module doc), `json!`'s `Map` is `BTreeMap`-
    // backed and would serialize its members alphabetically regardless of
    // insertion order, destroying the very ordering this test exercises.
    let bytes = r#"{
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "snap"},
            "observation": "current",
            "model": {"identity": "test/nodes"},
            "populations": [],
            "zzz_unknown": true,
            "aaa_unknown": true
        }"#
    .to_string()
    .into_bytes();
    let selection = no_cycle_selection(label, "a");

    let mut request = request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).expect("a well-formed request always reports");
    match report.disposition {
        ClauseDisposition::SnapshotAdmission {
            failure: super::AdmissionFailure::Refused(ref record),
            ..
        } => {
            assert_eq!(record.catalog.cause(), "unknown-member");
            assert_eq!(
                record.fields.get("field").map(String::as_str),
                Some("zzz_unknown")
            );
        }
        other => panic!("expected snapshot-admission Refused(unknown-member), got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// ADR-013 ruling (QSL-278 r6): `population_universe_for` must resolve the
// real `UniverseId` `crate::model::normalize` assigns an object's type, not
// an approximation over the population name -- a wrong universe gives a
// wrong `foreign_reference` result.
// ---------------------------------------------------------------------------

/// `population_universe_for` (admission's own sanctioned entry point) and a
/// direct, independent call to `crate::model::normalize::normalize` on the
/// same package must assign the `Node` type the same `UniverseId`. This
/// calls `normalize` itself, not `population_universe_for`'s internals, so
/// it is not circular: it is the coordinator-required proof that admission
/// and normalization agree over the same object type.
#[trace("TC-465", "FR-106-AC-1")]
#[test]
fn population_universe_for_agrees_with_normalize_s_own_universe_assignment() {
    let document = domain_document();
    let packages = fsl_semantics::model::intake::package_input([document.as_slice()]).unwrap();
    let model_selection = filament_checked::model::domain_package::DomainPackageRef {
        identity: PACKAGE_IDENTITY.to_owned(),
    };

    // Admit and normalize the same package directly -- independent of
    // `population_universe_for`'s own internal re-derivation -- to learn
    // the `Node` type's real `EffectiveId` and the real `UniverseId`
    // normalization assigns its universe.
    let admitted = fsl_semantics::model::intake::admit_selections(
        std::slice::from_ref(&model_selection.identity),
        &packages,
        fsl_foundation::IntakeLimits::default(),
    )
    .expect("the fixture package admits cleanly");
    let (package_ref, package_document) =
        admitted.into_iter().next().expect("one admitted package");
    let records =
        fsl_semantics::model::intake::read_records(&package_ref.identity, &package_document)
            .expect("the fixture package reads cleanly");
    let domain_package =
        fsl_semantics::model::domain_package::DomainPackage::new(package_ref, records);
    let limits = fsl_semantics::model::accounting::ModelNormalizationLimits::default();
    let view = match fsl_semantics::model::normalize::normalize(&domain_package, limits) {
        fsl_semantics::model::normalize::NormalizeOutcome::Completed(view) => view,
        other => panic!("expected the fixture package to normalize cleanly, got {other:?}"),
    };
    let node_key = filament_checked::key::DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: node_type(),
    };
    let node_effective = view
        .type_identities()
        .get(&node_key)
        .expect("Node is a declared object type")
        .clone();
    let expected_universe = view
        .object_universe_of(&node_key)
        .expect("Node has a universe")
        .identity();

    let admitted_universe = fsl_semantics::model::observation::population_universe_for(
        std::slice::from_ref(&model_selection),
        &packages,
        limits,
        node_effective.clone(),
    )
    .expect("population_universe_for resolves the same object type's universe");

    assert_eq!(
        admitted_universe,
        expected_universe.expect("a universe identity"),
        "admission's own universe resolution must agree with normalize's"
    );
}

// ---------------------------------------------------------------------------
// FR-106 check 4: the `model` member's own reader (`document::read_model`)
// refuses a missing or malformed member rather than silently defaulting to
// an empty string.
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// TC-466 (FR-107-AC-1, AC-2, AC-3; SR-751 FND-003): S6a evaluates state
// clauses over their observations, `pre` reads and `reaches`, run through
// `run_clause` end to end -- genuine FR-106 admission (not a hand-built
// `AdmittedObservations`), over a `ConfigVersion` package distinct from this
// file's own `test/nodes`/`NoCycle` fixture (this crate has no path back
// into `fsl-semantics`' own `tests/it` integration binary, so TC-465's
// ConfigVersion fixture there cannot be reused here; this is a smaller,
// independently authored equivalent, in this file's own JSON idiom).
// ---------------------------------------------------------------------------

const CONFIG_VERSION_PACKAGE_IDENTITY: &str = "test/config-version";

fn config_version_type() -> String {
    format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/ConfigVersion")
}

fn config_version_population_identity() -> String {
    format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/config_history")
}

/// FR-108's own bound: `versionNumber` is `Int[0, 1000]`, a package-declared
/// `VersionNumber` value type (FR-056's `value-type/v1` scalar reader),
/// not the native `Integer` this fixture formerly used --
/// the below-range and above-range corpus cases need a real domain bound to
/// refuse against.
fn version_number_type() -> String {
    format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/VersionNumber")
}

/// The `test/config-version` domain package: `ConfigVersion` (`versionNumber:
/// VersionNumber` (`Int[0, 1000]`), `parent: Reference<ConfigVersion>?`),
/// one operation `attemptUpdate` (FR-105-AC-1's own frame, `modifies
/// [versionNumber]` only, no parameters, returns `Boolean`), one closed
/// population `config_history`.
fn config_version_domain_document() -> Vec<u8> {
    config_version_domain_document_with_operations(Vec::new())
}

/// [`config_version_domain_document`], with `extra_operations` appended
/// after `attemptUpdate` (TC-466 step 3): the one fact "what
/// `ConfigVersion` operations exist" stays in this one builder rather than
/// a second, hand-duplicated envelope for step 3's `probe`.
fn config_version_domain_document_with_operations(
    extra_operations: Vec<serde_json::Value>,
) -> Vec<u8> {
    let config_version = config_version_type();
    let version_number = version_number_type();
    let version_number_identity = format!("{config_version}/versionNumber");
    let parent_identity = format!("{config_version}/parent");
    let operation_identity = format!("{config_version}/attemptUpdate");
    let population = config_version_population_identity();
    let bound = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{version_number}/constraints/{keyword}"),
            "keyword": keyword,
            "operands": {"value": value},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"),
            "origin": {
                "generated": {
                    "generatorIdentity": version_number.clone(),
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [version_number.clone()],
                }
            },
        })
    };
    let mut operations = vec![json!({
        "identity": operation_identity,
        "name": "attemptUpdate",
        "params": [],
        "returns": {
            "typeRef": "ix://filament/native/Boolean",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        },
        "pre": [],
        "post": [],
        "origin": {
            "source": {
                "sourceIdentity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec"),
                "path": "spec.fspec",
                "startLine": 1,
                "startColumn": 1,
            },
        },
        // FR-105-AC-1: `attemptUpdate`'s frame modifies exactly
        // `versionNumber`, never `parent`.
        "frame": {
            "modifies": [version_number_identity],
            "creates": [],
            "deletes": [],
        },
    })];
    operations.extend(extra_operations);
    let envelope = json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {
            "identity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec"),
            "version": "1.0.0",
            "dialect": "spec-bundle",
        },
        "package": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
            "version": "1.0.0",
            "mappingVersions": [],
            "profileVersions": [],
        },
        "occurrences": [],
        "extensions": [],
        "constructs": [
            {
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "object_type"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.object-type/v1",
                },
            },
            {
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "population"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.population/v1",
                },
            },
            {
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "value_type"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.value-type/v1",
                },
            },
        ],
        "types": [
            {
                "identity": version_number.clone(),
                "displayName": version_number.clone(),
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "value_type"},
                "roles": [],
                "origin": {
                    "generated": {
                        "generatorIdentity": version_number.clone(),
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [version_number.clone()],
                    }
                },
                "extensions": [],
                "unknownPolicy": "reject",
                "scalar": "integer",
                "constraints": [bound("min", "0"), bound("max", "1000")],
            },
            {
                "identity": config_version,
                "displayName": config_version,
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "object_type"},
                "roles": [],
                "origin": {
                    "generated": {
                        "generatorIdentity": config_version,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [config_version],
                    }
                },
                "constraints": [],
                "extensions": [],
                "unknownPolicy": "reject",
                "supertypes": [],
                "fields": [
                    {
                        "identity": version_number_identity,
                        "name": "versionNumber",
                        "typeRef": version_number,
                        "presence": "required",
                        "nullable": false,
                        "defaultKind": "none",
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        "origin": {
                            "generated": {
                                "generatorIdentity": version_number_identity,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [version_number_identity],
                            }
                        },
                    },
                    {
                        "identity": parent_identity,
                        "name": "parent",
                        "typeRef": config_version,
                        "presence": "optional",
                        "nullable": false,
                        "defaultKind": "none",
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        "origin": {
                            "generated": {
                                "generatorIdentity": parent_identity,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [parent_identity],
                            }
                        },
                    },
                ],
                "operations": operations,
            },
        ],
        "populations": [
            {
                "identity": population,
                "displayName": population,
                "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "population"},
                "members": [config_version],
                "extent": "closed",
                "origin": {
                    "generated": {
                        "generatorIdentity": population,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [population],
                    }
                },
            },
        ],
    });
    envelope.to_string().into_bytes()
}

/// The unit text selecting [`config_version_domain_document`] as model alias
/// `Config`: FR-108's own `ParentOrder`, `NoCycle` and `VersionUnchanged`
/// clauses, plus `sameIdentity` and `n`.
///
/// FR-105 implements the `state`/`state_clause`,
/// `state`/`operation_anchor` and `state`/`frame` emission a postcondition
/// of `attemptUpdate` needs to reach S5: before it, any clause naming the
/// operation refused `EmitRefusal::UnlocatedOccurrence` at S5
/// (`fsl_package::emit::emit_checked`), because S4 emitted no `state` node
/// at all ("Today FSL emits no `state` node",
/// `spec/functional/FR-105-emit-state-nodes.md`). `VersionUnchanged` below
/// is that postcondition, now reachable through `run_clause` end to end.
pub(crate) fn config_version_unit_and_packages(
) -> (String, fsl_semantics::model::intake::PackageInput) {
    config_version_unit_and_packages_for(config_version_domain_document())
}

/// [`config_version_unit_and_packages`]'s unit, selecting `document` (a
/// variant of [`config_version_domain_document`]) as model `Config`.
fn config_version_unit_and_packages_for(
    document: Vec<u8>,
) -> (String, fsl_semantics::model::intake::PackageInput) {
    let packages = fsl_semantics::model::intake::package_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n\
         invariant NoCycle using v on Config::ConfigVersion at current {{ \
         not reaches(self, self, parent) }}\n\
         post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = pre(self.versionNumber) }}\n\
         function sameIdentity using v(a: Config::ConfigVersion, b: Config::ConfigVersion): \
         Boolean pure {{ a = b }}\n\
         function n using v(a: Config::ConfigVersion): Integer pure {{ 1 }}\n"
    );
    (unit, packages)
}

/// The shared `ClauseRunRequest` shape for a config-version unit: `unit` and
/// `packages` (either the base unit or a unit extending it) supply the
/// program, `path` names it for diagnostics, and every other member is the
/// same across every config-version test.
fn config_version_request_for(
    unit: String,
    packages: fsl_semantics::model::intake::PackageInput,
    path: &str,
    selection: ClauseRunSelection,
) -> ClauseRunRequest {
    ClauseRunRequest {
        clocks: Default::default(),
        source: ClauseRunSource::Program {
            identity: source(),
            path: path.to_owned(),
            bytes: unit.into_bytes(),
        },
        packages,
        dependencies: DependencyInput::default(),
        snapshots: BTreeMap::new(),
        invocations: BTreeMap::new(),
        selection,
        package_name: "fixture".to_owned(),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: default_accounting(1_000_000),
    }
}

fn config_version_request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = config_version_unit_and_packages();
    config_version_request_for(
        unit,
        packages,
        "clause-run-config-version.native",
        selection,
    )
}

/// FR-651-AC-1: the replay batch boundary invokes its compiler once for a
/// mixed call/value-invariant request.
#[trace("TC-1708", "FR-651-AC-1", "FR-652-AC-3")]
#[test]
fn mixed_program_batch_compiles_once_for_call_and_value_invariants() {
    let (mut unit, packages) = config_version_unit_and_packages();
    unit.push_str("function seven using v(): Integer pure { 7 }\n");
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "mixed-batch-snapshot".to_owned(),
    };
    let snapshot = config_version_snapshot(&label, 2, Some(3));
    let reference = fsl_semantics::model::observation::document_reference(&snapshot).unwrap();
    let mut snapshots = BTreeMap::new();
    snapshots.insert(reference.clone(), snapshot);
    let mut call = Call::new(
        "seven".to_owned(),
        Vec::new(),
        default_accounting(1_000_000),
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
    );
    call.clocks = Default::default();
    let compilation = ProgramCompilationRequest {
        source: source(),
        path: "mixed-items.native".to_owned(),
        bytes: unit.into_bytes(),
        package_name: "fixture".to_owned(),
        packages,
        dependencies: DependencyInput::default(),
        limits: SpineLimits::default(),
        clocks: Default::default(),
    };
    let selections = vec![
        ProgramBatchSelection::Call {
            call: Box::new(call),
            include_requirements: false,
        },
        ProgramBatchSelection::ValueInvariants(Box::new(ValueInvariantsBatchRequest {
            snapshots,
            invocations: BTreeMap::new(),
            snapshot: reference,
            invocation: None,
            observation_limits: ObservationLimits::default(),
            accounting: default_accounting(1_000_000),
            cancel: filament_exact::Cancel::new(),
        })),
    ];
    let compilations = Cell::new(0);
    let results = run_program_batch_with_compile(compilation, selections, |request, temporal| {
        compilations.set(compilations.get() + 1);
        super::compile_program_context(request, temporal)
    })
    .expect("the mixed batch shares one valid compilation");
    assert_eq!(compilations.get(), 1);
    assert_eq!(results.items.len(), 2);
    assert!(matches!(
        results.items[0],
        ProgramBatchItemResult::Call(Ok(_))
    ));
    assert!(matches!(
        results.items[1],
        ProgramBatchItemResult::ValueInvariants(Ok(_))
    ));
}

fn config_version_document_ref(identity: &str) -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
    }
}

/// The `root`/`child` population objects shared by every config-version
/// snapshot: `root` at `root_version` (no parent), and, when `child_version`
/// is `Some`, `child` at that version naming `root`. `child_version` is
/// `None` for the absent-parent case (a single `root` object).
fn config_version_objects(root_version: i64, child_version: Option<i64>) -> Vec<serde_json::Value> {
    let population = config_version_population_identity();
    let config_version = config_version_type();
    let mut objects = vec![json!({
        "key": "root", "type": config_version,
        "fields": {"versionNumber": {"integer": root_version.to_string()}, "parent": {"absent": {}}},
    })];
    if let Some(child_version) = child_version {
        objects.push(json!({
            "key": "child", "type": config_version,
            "fields": {
                "versionNumber": {"integer": child_version.to_string()},
                "parent": {"present": {"reference": {"population": population, "key": "root"}}},
            },
        }));
    }
    objects
}

/// A current snapshot: `root` at `root_version` (no parent), `child` at
/// `child_version` naming `root` (or, when `root_version` is `None`, a
/// single `root` object with no parent -- the absent-parent case).
fn config_version_snapshot(
    label: &DocumentRef,
    root_version: i64,
    child_version: Option<i64>,
) -> Vec<u8> {
    let population = config_version_population_identity();
    let objects = config_version_objects(root_version, child_version);
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{"population": population, "complete": true, "objects": objects}],
    });
    value.to_string().into_bytes()
}

/// A `ClauseSelection` naming `clause_name` at `label`'s current snapshot,
/// self object `self_key`.
fn config_version_current_selection(
    clause_name: &str,
    label: DocumentRef,
    self_key: &str,
) -> ClauseSelection {
    ClauseSelection {
        name: clause_name.to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: label,
            anchor: SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(SelectedObject {
                population: config_version_population_identity(),
                key: self_key.to_owned(),
            }),
        },
    }
}

/// Runs `clause_name` (an invariant) over one current snapshot, through
/// `run_clause` end to end (genuine FR-106 admission, then S6a).
fn run_config_version_current(
    clause_name: &str,
    root_version: i64,
    child_version: Option<i64>,
    self_key: &str,
) -> ClauseDisposition {
    let label = config_version_document_ref("current-snap");
    let bytes = config_version_snapshot(&label, root_version, child_version);
    let selection = config_version_current_selection(clause_name, label, self_key);

    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    run_clause(request)
        .expect("a well-formed request always reports")
        .disposition
}

fn boolean_disposition(disposition: &ClauseDisposition) -> bool {
    match disposition {
        ClauseDisposition::Evaluate(super::CallOutcome::Completed(super::CallValue::Boolean(
            value,
        ))) => *value,
        other => panic!("expected Evaluate(Completed(Boolean(_))), got {other:?}"),
    }
}

/// A `ClauseRunRequest` selecting `Function { name, arguments, snapshot }`
/// over `config_version_snapshot`'s distinct-identities case (`root` at
/// version 1, `child` at version 2).
fn config_version_function_request(name: &str, arguments: Vec<ClauseArgument>) -> ClauseRunRequest {
    let label = config_version_document_ref("distinct-identities");
    let bytes = config_version_snapshot(&label, 1, Some(2));

    let mut request = config_version_request(ClauseRunSelection::Function {
        name: name.to_owned(),
        arguments,
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    request
}

fn config_version_reference(key: &str) -> ClauseArgumentValue {
    ClauseArgumentValue::Reference {
        population: config_version_population_identity(),
        key: key.to_owned(),
    }
}

/// TC-468 step 2 (FR-109-AC-2): a `Clause` selection naming `Absent` (no
/// such clause is declared) refuses `select`, `missing_declaration`/
/// `missing-name`.
#[trace("TC-468", "FR-109-AC-2")]
#[test]
fn run_clause_reports_missing_name_selecting_absent_clause() {
    let label = config_version_document_ref("current-snap");
    let bytes = config_version_snapshot(&label, 1, None);
    let selection = config_version_current_selection("Absent", label, "root");

    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    assert!(matches!(
        report.disposition,
        ClauseDisposition::MissingName { .. }
    ));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Select);
}

/// TC-468 step 2 (FR-109-AC-2): a `Clause` selection naming the function
/// `sameIdentity` (declared `function`, not `invariant`/`protocol`) refuses
/// `select`, `missing_declaration`/`missing-name`: no state clause named
/// `sameIdentity` is declared, only a function.
#[trace("TC-468", "FR-109-AC-2")]
#[test]
fn run_clause_reports_missing_name_for_a_clause_selection_naming_a_function() {
    let label = config_version_document_ref("current-snap");
    let bytes = config_version_snapshot(&label, 1, None);
    let selection = config_version_current_selection("sameIdentity", label, "root");

    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    assert!(matches!(
        report.disposition,
        ClauseDisposition::MissingName { .. }
    ));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Select);
}

/// TC-468 step 3 (FR-109-AC-2): a dangling `parent` reference (naming a key
/// no admitted population holds) refuses `admit`, `refusal`,
/// `dangling_reference`, exit 20.
#[trace("TC-468", "FR-109-AC-2")]
#[test]
fn run_clause_refuses_a_dangling_parent_reference() {
    let label = config_version_document_ref("dangling-parent");
    let population = config_version_population_identity();
    let config_version = config_version_type();
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": label.authority, "identity": label.identity,
        },
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{
            "population": population,
            "complete": true,
            "objects": [{
                "key": "child", "type": config_version,
                "fields": {
                    "versionNumber": {"integer": "2"},
                    "parent": {"present": {"reference": {"population": population, "key": "ghost"}}},
                },
            }],
        }],
    });
    let bytes = value.to_string().into_bytes();
    let selection = config_version_current_selection("ParentOrder", label, "child");

    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    assert_eq!(report.disposition.stage(), ClauseRunStage::Admit);
    match &report.disposition {
        ClauseDisposition::SnapshotAdmission {
            failure: fsl_semantics::model::observation::AdmissionFailure::Refused(record),
            ..
        } => {
            assert_eq!(
                record.catalog.code(),
                fsl_foundation::diagnostic::Code::DanglingReference.as_str()
            );
        }
        other => panic!("expected snapshot-admission Refused(dangling_reference), got {other:?}"),
    }
    assert_eq!(report.disposition.category().exit_code(), 20);
}

/// TC-468 step 3 (FR-109-AC-2): an incomplete population (`complete:
/// false`, missing the referenced `root` member) refuses `admit`,
/// `incomplete`, `incomplete_population`, exit 22.
#[trace("TC-468", "FR-109-AC-2")]
#[test]
fn run_clause_reports_incomplete_for_an_incomplete_population() {
    let label = config_version_document_ref("incomplete-population");
    let population = config_version_population_identity();
    let config_version = config_version_type();
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": label.authority, "identity": label.identity,
        },
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{
            "population": population,
            "complete": false,
            "objects": [{
                "key": "child", "type": config_version,
                "fields": {
                    "versionNumber": {"integer": "2"},
                    "parent": {"present": {"reference": {"population": population, "key": "root"}}},
                },
            }],
        }],
    });
    let bytes = value.to_string().into_bytes();
    let selection = config_version_current_selection("ParentOrder", label, "child");

    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).unwrap();
    assert_eq!(report.disposition.stage(), ClauseRunStage::Admit);
    match &report.disposition {
        ClauseDisposition::SnapshotAdmission {
            failure: fsl_semantics::model::observation::AdmissionFailure::Incomplete(record),
            ..
        } => {
            assert_eq!(
                record.catalog.code(),
                fsl_foundation::diagnostic::Code::IncompletePopulation.as_str()
            );
        }
        other => {
            panic!("expected snapshot-admission Incomplete(incomplete_population), got {other:?}")
        }
    }
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    assert_eq!(report.disposition.category().exit_code(), 22);
}

/// TC-468 step 3 (FR-109-AC-2): a `work_units` budget of 0 exhausts before
/// `ParentOrder` completes: `evaluate`, `incomplete`, limit `work_units`,
/// exit 22, no `truth`.
#[trace("TC-468", "FR-109-AC-2")]
#[test]
fn run_clause_reports_incomplete_when_work_units_are_exhausted() {
    let label = config_version_document_ref("current-snap");
    let bytes = config_version_snapshot(&label, 1, Some(2));
    let selection = config_version_current_selection("ParentOrder", label, "child");

    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    request.accounting = default_accounting(0);
    let report = run_clause(request).unwrap();
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    match &report.disposition {
        ClauseDisposition::Evaluate(super::CallOutcome::Incomplete(incomplete)) => {
            assert_eq!(
                incomplete.limits_field(),
                filament_exact::LimitKind::WorkUnits.as_str()
            );
        }
        other => panic!("expected Evaluate(Incomplete {{ .. }}), got {other:?}"),
    }
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    assert_eq!(report.disposition.truth(), None);
    assert_eq!(report.disposition.category().exit_code(), 22);
}

/// TC-468 step 4 (FR-109-AC-4): the `sameIdentity` family over
/// distinct-identities (`root` v1, `child` v2, arguments given
/// out-of-declaration-order, `b` before `a`, matched by name).
#[trace("TC-468", "FR-109-AC-4")]
#[test]
fn run_clause_evaluates_the_same_identity_family() {
    // b: child, a: root -- distinct objects, violation.
    let request = config_version_function_request(
        "sameIdentity",
        vec![
            ClauseArgument {
                parameter: "b".to_owned(),
                value: config_version_reference("child"),
            },
            ClauseArgument {
                parameter: "a".to_owned(),
                value: config_version_reference("root"),
            },
        ],
    );
    let report = run_clause(request).expect("well-formed request reports");
    assert!(!boolean_disposition(&report.disposition), "root != child");
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );

    // a = b = child -- same object, success.
    let request = config_version_function_request(
        "sameIdentity",
        vec![
            ClauseArgument {
                parameter: "b".to_owned(),
                value: config_version_reference("child"),
            },
            ClauseArgument {
                parameter: "a".to_owned(),
                value: config_version_reference("child"),
            },
        ],
    );
    let report = run_clause(request).expect("well-formed request reports");
    assert!(boolean_disposition(&report.disposition), "child = child");
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Success
    );

    // b names `ghost`, no admitted object -- admit refusal, wrong-role-mapping.
    let request = config_version_function_request(
        "sameIdentity",
        vec![
            ClauseArgument {
                parameter: "b".to_owned(),
                value: config_version_reference("ghost"),
            },
            ClauseArgument {
                parameter: "a".to_owned(),
                value: config_version_reference("root"),
            },
        ],
    );
    let report = run_clause(request).expect("well-formed request reports");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Admit);
    match &report.disposition {
        ClauseDisposition::Admit(fsl_semantics::model::observation::AdmissionFailure::Refused(
            record,
        )) => {
            assert_eq!(
                record.catalog.code(),
                fsl_foundation::diagnostic::Code::InvalidRuntimeInput.as_str()
            );
            assert_eq!(record.catalog.cause(), "wrong-role-mapping");
        }
        other => panic!("expected Admit(Refused(wrong-role-mapping)), got {other:?}"),
    }

    // An extra argument `c` -- FR-100's refusal for an unknown parameter,
    // stage admit.
    let request = config_version_function_request(
        "sameIdentity",
        vec![
            ClauseArgument {
                parameter: "b".to_owned(),
                value: config_version_reference("child"),
            },
            ClauseArgument {
                parameter: "a".to_owned(),
                value: config_version_reference("root"),
            },
            ClauseArgument {
                parameter: "c".to_owned(),
                value: config_version_reference("root"),
            },
        ],
    );
    let report = run_clause(request).expect("well-formed request reports");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Admit);
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Refusal
    );

    // `n(a: Config::ConfigVersion): Integer`, selected the same way, is not
    // a predicate -- stage select, ill_typed/type-mismatch, uncharged meter.
    let request = config_version_function_request(
        "n",
        vec![ClauseArgument {
            parameter: "a".to_owned(),
            value: config_version_reference("root"),
        }],
    );
    let report = run_clause(request).expect("well-formed request reports");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Select);
    assert!(matches!(
        report.disposition,
        ClauseDisposition::NotAPredicate { .. }
    ));
    assert_eq!(report.usage.evaluation_admissions, 0, "meter never charged");
}

/// TC-468 step 5 (FR-109-AC-5): `FR-100`'s outcome mapping
/// ([`super::call::convert_outcome`]) maps the kernel `CheckedInvariant`
/// refusal to `Err(RunRefusal::Fault(InternalFault { stage: "S6a",
/// invariant: "checked-program-invariant", .. }))`
/// (`fsl-replay/src/spine/call.rs:526-528`); `run_clause`'s own further
/// wrapping (`clause.rs`'s `EvaluateFault` arm) reports stage `evaluate`,
/// category `internal-failure`, no `outcome` member, and FR-100's
/// internal-failure exit status (30) for both this kernel invariant and a
/// `CallFailure::Fault` reaching the same arm
/// (`clause.rs:523-524`) -- confirmed directly against the mapping
/// functions themselves, since `CheckedInvariant` is deliberately
/// unreachable through any legitimate evaluation
/// (`fsl-eval/src/value/expression/evaluate.rs:623`, "reserved for a broken
/// evaluator invariant, never actually reachable in production").
#[trace("TC-468", "FR-109-AC-5")]
#[test]
fn checked_invariant_and_call_fault_both_report_the_same_internal_failure_shape() {
    let compiled = compiled();
    let sources = std::slice::from_ref(&compiled.source);

    let checked_invariant_evaluation = filament_eval::Evaluation {
        outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Refused(
            filament_exact::Refusal::CheckedInvariant {
                cause: filament_exact::CheckedInvariantCause::EqualityOperandSourceNotAdmitted,
            },
        )),
        location: None,
        losses: Vec::new(),
        frame_depth: 0,
        peak_live_occurrences: 0,
    };
    let mapped = super::super::call::convert_outcome(
        checked_invariant_evaluation,
        compiled.package.graph(),
        sources,
        &mut filament_exact::Meter::new(filament_exact::ScalarLimits::default()),
    );
    let fault = match mapped {
        Err(fault) => match *fault {
            super::super::RunRefusal::Fault(fault) => fault,
            other => panic!("expected RunRefusal::Fault, got {other:?}"),
        },
        Ok(outcome) => panic!("expected Err(Fault(..)), got {outcome:?}"),
    };
    assert_eq!(fault.stage(), "S6a");
    assert_eq!(fault.invariant(), "checked-program-invariant");

    let disposition = ClauseDisposition::EvaluateFault(fault);
    assert_eq!(disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        disposition.category(),
        filament_semantic_value::catalog::Category::InternalFailure
    );
    assert_eq!(disposition.truth(), None);
    assert_eq!(disposition.category().exit_code(), 30);

    // A `CallFailure::Fault` reaches `run_clause`'s own `EvaluateFault` arm
    // the same way (`clause.rs:523-524`), with the same reported shape --
    // constructed directly here, not run through `package.evaluate_clause`
    // (SR-751 FND-008 round 2, disclosed, not attempted): every
    // `CallFailure::Fault` `evaluate_clause` can itself construct
    // (`fsl-eval/src/value/expression/mod.rs:456,475,486`,
    // "clause-observations-missing-the-clause-observation"/
    // "postcondition-result-missing"/"clause-parameter-not-admitted") is
    // unreachable once admission has actually succeeded: FR-106 always
    // admits the observation the clause kind reads -- `current` for an
    // invariant, `pre` and `post` for an invocation, and `pre` for a
    // pre-call precondition, which leaves `current` and `post` both `None`
    // and is read through `pre` -- always
    // admits a `result` for an operation `binds_result()` declares
    // (refusing at admission otherwise, never reaching evaluate), and
    // always admits every one of the clause's own declared parameters
    // (check 10) -- the same "broken invariant, not a document defect"
    // shape `CheckedInvariant` above already is. This test's own fixture
    // (`compiled()`, `unit_and_packages()`) still has no precondition or
    // postcondition to attempt it against -- `test/nodes` declares only
    // `NoCycle`, an invariant. FR-105 lifted the compile-time blocker this
    // comment used to describe (SR-751 FND-003): `post VersionUnchanged` on
    // `attemptUpdate` now compiles through the spine, in
    // `config_version_compiled()` below, in this same file. Constructing
    // `CallFailure::Fault` directly here rather than through
    // `package.evaluate_clause` against that fixture is still the
    // deliberate choice this test makes (disclosed above), not one forced
    // by a compile-time gap any more.
    let call_failure_fault =
        filament_semantic_value::catalog::InternalFault::new("call", "fault-kind");
    let disposition_from_call_failure = ClauseDisposition::EvaluateFault(call_failure_fault);
    assert_eq!(
        disposition_from_call_failure.stage(),
        ClauseRunStage::Evaluate
    );
    assert_eq!(
        disposition_from_call_failure.category(),
        filament_semantic_value::catalog::Category::InternalFailure
    );
    assert_eq!(disposition_from_call_failure.truth(), None);
    assert_eq!(disposition_from_call_failure.category().exit_code(), 30);
}

/// SR-751 FND-005 round 2: the internal-failure comparison above covers
/// only two of FR-100-AC-9's enumerated outcome kinds. This covers four
/// more of the general (non-internal-failure) kinds `convert_outcome`
/// maps -- `Completed(true)`, `Completed(false)`, a kernel `Undefined`
/// and a kernel `Incomplete` -- each built as a real
/// `filament_eval::Evaluation`, run through `super::super::
/// call::convert_outcome` itself (never a hand-copied expected
/// `CallOutcome`), and only then checked against
/// `ClauseDisposition::category`/`truth`/`exit_code`: a typed undefined
/// evaluates as a refuted claim under FR-301, with the same exit 10 as the
/// value run; incomplete remains exit 22.
#[trace("TC-468", "FR-109-AC-5")]
#[test]
fn convert_outcome_drives_the_disposition_for_every_general_outcome_kind() {
    let compiled = compiled();
    let sources = std::slice::from_ref(&compiled.source);
    let graph = compiled.package.graph();

    let evaluation = |outcome| filament_eval::Evaluation {
        outcome,
        location: None,
        losses: Vec::new(),
        frame_depth: 0,
        peak_live_occurrences: 0,
    };

    // Completed(true): success, exit 0.
    let mapped = super::super::call::convert_outcome(
        evaluation(FamilyOutcome::Evaluated(
            filament_exact::Outcome::Completed(filament_exact::Value::Boolean(true)),
        )),
        graph,
        sources,
        &mut filament_exact::Meter::new(filament_exact::ScalarLimits::default()),
    )
    .expect("Completed(true) maps to Ok");
    let disposition = ClauseDisposition::Evaluate(mapped);
    assert_eq!(
        disposition.category(),
        filament_semantic_value::catalog::Category::Success
    );
    assert_eq!(disposition.truth(), Some(true));
    assert_eq!(disposition.category().exit_code(), 0);

    // Completed(false): violation, exit 10.
    let mapped = super::super::call::convert_outcome(
        evaluation(FamilyOutcome::Evaluated(
            filament_exact::Outcome::Completed(filament_exact::Value::Boolean(false)),
        )),
        graph,
        sources,
        &mut filament_exact::Meter::new(filament_exact::ScalarLimits::default()),
    )
    .expect("Completed(false) maps to Ok");
    let disposition = ClauseDisposition::Evaluate(mapped);
    assert_eq!(
        disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(disposition.truth(), Some(false));
    assert_eq!(disposition.category().exit_code(), 10);

    // A kernel `Undefined` is a refuted claim in the clause-run domain.
    let mapped = super::super::call::convert_outcome(
        evaluation(FamilyOutcome::Evaluated(
            filament_exact::Outcome::Undefined(filament_exact::Undefined::DivisionByZero),
        )),
        graph,
        sources,
        &mut filament_exact::Meter::new(filament_exact::ScalarLimits::default()),
    )
    .expect("Undefined maps to Ok");
    let disposition = ClauseDisposition::Evaluate(mapped);
    assert_eq!(
        disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(disposition.truth(), Some(false));
    assert_eq!(disposition.category().exit_code(), 10);

    // A kernel `Incomplete`: incomplete, exit 22.
    let mapped = super::super::call::convert_outcome(
        evaluation(FamilyOutcome::Evaluated(
            filament_exact::Outcome::Incomplete(filament_exact::Incomplete {
                limit_kind: filament_exact::LimitKind::WorkUnits,
                limit: 1,
                consumed: 1,
                next_charge: 1_i64.into(),
                charge_point: filament_exact::ChargePoint::DecimalOperands,
            }),
        )),
        graph,
        sources,
        &mut filament_exact::Meter::new(filament_exact::ScalarLimits::default()),
    )
    .expect("Incomplete maps to Ok");
    let disposition = ClauseDisposition::Evaluate(mapped);
    assert_eq!(
        disposition.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    assert_eq!(disposition.truth(), None);
    assert_eq!(disposition.category().exit_code(), 22);
}

/// FR-285: an admission refusal exits by its record code's category, so
/// `unknown_required_feature` (FR-106 check 6.2) exits 21; an admission
/// `Incomplete` exits 22 whatever its code.
#[test]
fn admission_failure_exits_by_its_record_code_category() {
    use fsl_foundation::diagnostic::Code;
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
    let record = |code: Code| AdmissionRecord {
        catalog: filament_semantic_value::catalog::CatalogCode::new(code.as_str(), "any-cause"),
        fields: BTreeMap::new(),
        path: Vec::new(),
        kernel: None,
    };
    let refused =
        |code| ClauseDisposition::Admit(AdmissionFailure::Refused(Box::new(record(code))));
    assert_eq!(
        refused(Code::UnknownRequiredFeature).category().exit_code(),
        21
    );
    assert_eq!(
        refused(Code::InvalidRuntimeInput).category().exit_code(),
        20
    );
    for code in Code::all() {
        assert_eq!(
            refused(*code).category().exit_code(),
            code.category().exit_code(),
            "{code}"
        );
        let incomplete =
            ClauseDisposition::Admit(AdmissionFailure::Incomplete(Box::new(record(*code))));
        assert_eq!(incomplete.category().exit_code(), 22, "{code}");
    }
}

/// TC-466 step 1 (FR-107-AC-1): `ParentOrder` over admitted current
/// snapshots -- `Completed(true)` for healthy-parent and absent-parent,
/// `Completed(false)` for violating-parent.
#[trace("TC-466", "FR-107-AC-1")]
#[test]
fn tc466_step1_parent_order_over_admitted_snapshots() {
    assert!(
        boolean_disposition(&run_config_version_current(
            "ParentOrder",
            1,
            Some(2),
            "child"
        )),
        "healthy-parent: root 1, child 2 -- child.versionNumber > root's"
    );
    assert!(
        boolean_disposition(&run_config_version_current("ParentOrder", 1, None, "root")),
        "absent-parent: root alone, present(self.parent) is false"
    );
    assert!(
        !boolean_disposition(&run_config_version_current(
            "ParentOrder",
            5,
            Some(2),
            "child"
        )),
        "violating-parent: root 5, child 2 -- child.versionNumber is not > root's"
    );
}

// ---------------------------------------------------------------------------
// TC-466 step 1's `VersionUnchanged` sub-case and step 2's three
// postcondition terms (FR-107-AC-1, AC-2): both need a real
// `attemptUpdate` invocation (pre and post snapshots plus an invocation
// document), unlike step 1's `ParentOrder`/`NoCycle` invariants above,
// which run over one `current` snapshot.
// ---------------------------------------------------------------------------

/// A pre/post snapshot for an `attemptUpdate` invocation: the same
/// `root`/`child` shape [`config_version_snapshot`] builds for `current`,
/// tagged `observation` (`"pre"`/`"post"`) instead of always `"current"`,
/// and with no `anchor` member -- FR-106's own Snapshot member set makes
/// `anchor` optional, and only a `current` snapshot carries one.
fn config_version_invocation_snapshot(
    label: &DocumentRef,
    observation: &str,
    root_version: i64,
    child_version: i64,
) -> Vec<u8> {
    let population = config_version_population_identity();
    let objects = config_version_objects(root_version, Some(child_version));
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": observation,
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{"population": population, "complete": true, "objects": objects}],
    });
    value.to_string().into_bytes()
}

/// An invocation document naming `attemptUpdate` on `ConfigVersion`, self
/// `self_key`, `pre_ref`/`post_ref` as its pre/post snapshots, no
/// parameters, boolean `result`, and an empty `created`/`deleted` -- FR-105's
/// own frame modifies only `versionNumber`, never creates or deletes.
fn config_version_invocation_bytes(
    label: &DocumentRef,
    pre_ref: &DocumentRef,
    post_ref: &DocumentRef,
    self_key: &str,
) -> Vec<u8> {
    let population = config_version_population_identity();
    let value = json!({
        "format": "filament.state.invocation/v1",
        "identity": document_identity_json(label),
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "context": config_version_type(),
        "operation": "attemptUpdate",
        "self": {"population": population, "key": self_key},
        "pre": {
            "identity": document_identity_json(pre_ref),
        },
        "post": {
            "identity": document_identity_json(post_ref),
        },
        "parameters": {},
        "result": {"boolean": true},
        "created": [],
        "deleted": [],
    });
    value.to_string().into_bytes()
}

/// A `ClauseSelection` naming `clause_name` (a precondition/postcondition)
/// over the invocation at `label`.
fn config_version_invocation_selection(clause_name: &str, label: DocumentRef) -> ClauseSelection {
    ClauseSelection {
        name: clause_name.to_owned(),
        input: ClauseSelectionInput::Invocation { invocation: label },
    }
}

/// `root` and `child`'s versions across an `attemptUpdate` invocation's pre
/// and post snapshots. `root` need not be the same in both: a clause that
/// derefs `self.parent` (naming `root`) must read the observation its `pre`/
/// (no-`pre`) wrapper selects, so a fixture that gives `root` the same
/// version in pre and post cannot tell a correct pre-scoped read from a
/// wrong post-scoped one.
#[derive(Clone, Copy)]
struct InvocationVersions {
    root_pre: i64,
    root_post: i64,
    child_pre: i64,
    child_post: i64,
}

impl InvocationVersions {
    /// `root`'s version does not change across the invocation -- the
    /// ordinary case for a clause that only reads `child`.
    fn root_unchanged(root_version: i64, child_pre: i64, child_post: i64) -> Self {
        Self {
            root_pre: root_version,
            root_post: root_version,
            child_pre,
            child_post,
        }
    }
}

/// Builds `name`'s `DocumentRef`, calls `build` with it to produce the
/// document's bytes (a document's own identity fields, but never its digest,
/// are named inside its bytes), then relabels with the real digest computed
/// over those bytes.
fn document_ref_and_bytes(
    name: &str,
    build: impl FnOnce(&DocumentRef) -> Vec<u8>,
) -> (DocumentRef, Vec<u8>) {
    let label = config_version_document_ref(name);
    let bytes = build(&label);
    (label, bytes)
}

/// Runs `clause_name` (a precondition/postcondition of `attemptUpdate`),
/// built by `request_builder`, over one invocation: `root` and `child` at
/// `versions`' pre/post versions, self `self_key`, through `run_clause` end
/// to end (genuine FR-106 admission, then S6a).
fn run_config_version_invocation(
    request_builder: fn(ClauseRunSelection) -> ClauseRunRequest,
    clause_name: &str,
    versions: InvocationVersions,
    self_key: &str,
) -> ClauseDisposition {
    run_config_version_invocation_report(request_builder, clause_name, versions, self_key)
        .disposition
}

/// [`run_config_version_invocation`]'s whole report.
fn run_config_version_invocation_report(
    request_builder: fn(ClauseRunSelection) -> ClauseRunRequest,
    clause_name: &str,
    versions: InvocationVersions,
    self_key: &str,
) -> super::ClauseRunReport {
    let (pre_label, pre_bytes) = document_ref_and_bytes("invocation-pre", |label| {
        config_version_invocation_snapshot(label, "pre", versions.root_pre, versions.child_pre)
    });
    let (post_label, post_bytes) = document_ref_and_bytes("invocation-post", |label| {
        config_version_invocation_snapshot(label, "post", versions.root_post, versions.child_post)
    });
    let (invocation_label, invocation_bytes) = document_ref_and_bytes("invocation", |label| {
        config_version_invocation_bytes(label, &pre_label, &post_label, self_key)
    });

    let selection = config_version_invocation_selection(clause_name, invocation_label.clone());
    let mut request = request_builder(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(pre_label.clone(), pre_bytes);
    request.snapshots.insert(post_label.clone(), post_bytes);
    request
        .invocations
        .insert(invocation_label.clone(), invocation_bytes);
    run_clause(request).expect("a well-formed request always reports")
}

/// TC-466 step 1 (FR-107-AC-1): `VersionUnchanged` over an `attemptUpdate`
/// invocation -- `Completed(true)` when `self.versionNumber` does not
/// change across pre and post (unchanged-version), `Completed(false)` when
/// it does (changed-version).
#[trace("TC-466", "FR-107-AC-1")]
#[test]
fn tc466_step1_version_unchanged_over_an_invocation() {
    assert!(
        boolean_disposition(&run_config_version_invocation(
            config_version_request,
            "VersionUnchanged",
            InvocationVersions::root_unchanged(1, 2, 2),
            "child",
        )),
        "unchanged-version: child.versionNumber is 2 in both pre and post"
    );
    assert!(
        !boolean_disposition(&run_config_version_invocation(
            config_version_request,
            "VersionUnchanged",
            InvocationVersions::root_unchanged(1, 2, 3),
            "child",
        )),
        "changed-version: child.versionNumber moves from 2 (pre) to 3 (post)"
    );
}

/// `config_version_unit_and_packages`'s domain package, with a distinct
/// unit adding the three FR-107-AC-2 postcondition clauses over
/// `attemptUpdate` -- a separate unit rather than extra clauses on that
/// other one, because `s4_emits_exactly_the_fr_105_state_nodes` (TC-462,
/// below) counts that other unit's own emitted `state_clause` nodes
/// exactly.
fn config_version_step2_unit_and_packages() -> (String, fsl_semantics::model::intake::PackageInput)
{
    let (base_unit, packages) = config_version_unit_and_packages();
    let unit = format!(
        "{base_unit}\
         post PreVersionIsTwo using v on Config::ConfigVersion::attemptUpdate {{ \
         pre(self.versionNumber) = 2 }}\n\
         post PostVersionIsThree using v on Config::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = 3 }}\n\
         post PreParentVersionIsOne using v on Config::ConfigVersion::attemptUpdate {{ \
         pre(present(self.parent) implies deref(value(self.parent)).versionNumber = 1) }}\n"
    );
    (unit, packages)
}

fn config_version_step2_request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = config_version_step2_unit_and_packages();
    config_version_request_for(
        unit,
        packages,
        "clause-run-config-version-step2.native",
        selection,
    )
}

/// TC-466 step 2 (FR-107-AC-2): over changed-version, `pre(self.versionNumber)`
/// evaluates to 2.
#[trace("TC-466", "FR-107-AC-2")]
#[test]
fn tc466_step2_pre_version_number_is_two() {
    assert!(
        boolean_disposition(&run_config_version_invocation(
            config_version_step2_request,
            "PreVersionIsTwo",
            InvocationVersions::root_unchanged(1, 2, 3),
            "child",
        )),
        "pre(self.versionNumber) = 2 over the changed-version invocation"
    );
}

/// TC-466 step 2 (FR-107-AC-2): over changed-version, `self.versionNumber`
/// evaluates to 3 in the post state.
#[trace("TC-466", "FR-107-AC-2")]
#[test]
fn tc466_step2_post_version_number_is_three() {
    assert!(
        boolean_disposition(&run_config_version_invocation(
            config_version_step2_request,
            "PostVersionIsThree",
            InvocationVersions::root_unchanged(1, 2, 3),
            "child",
        )),
        "self.versionNumber = 3 over the changed-version invocation"
    );
}

/// TC-466 step 2 (FR-107-AC-2): `pre(present(self.parent) implies
/// deref(value(self.parent)).versionNumber = 1)` is `Completed(true)` when
/// `root` (named by `child.parent`) is version 1 in *pre* -- here 1 in pre,
/// 5 in post, so an evaluator that wrongly derefed through the post
/// observation would compute `5 = 1` and give `false`; FR-107's own
/// contract ("A reference keeps the observation it was read in, so a deref
/// of it reads that observation") is what the correct pre-scoped read
/// depends on. [`tc466_step2_pre_parent_implies_version_one_false_when_pre_root_is_not_one`]
/// is the paired control: swapping which observation carries version 1
/// flips the clause to `Completed(false)`, so neither case can pass
/// vacuously.
#[trace("TC-466", "FR-107-AC-2")]
#[test]
fn tc466_step2_pre_parent_implies_version_one() {
    assert!(
        boolean_disposition(&run_config_version_invocation(
            config_version_step2_request,
            "PreParentVersionIsOne",
            InvocationVersions {
                root_pre: 1,
                root_post: 5,
                child_pre: 2,
                child_post: 3,
            },
            "child",
        )),
        "pre(present(self.parent) implies deref(value(self.parent)).versionNumber = 1); root is 1 in pre, 5 in post"
    );
}

/// TC-466 step 2 (FR-107-AC-2), the control for the case above: `root` is
/// version 5 in pre and 1 in post, so the pre-scoped deref reads 5 and the
/// clause is `Completed(false)`. Together with the case above, this pins
/// that the evaluator reads the deref through the `pre` observation the
/// clause names, not through post.
#[trace("TC-466", "FR-107-AC-2")]
#[test]
fn tc466_step2_pre_parent_implies_version_one_false_when_pre_root_is_not_one() {
    assert!(
        !boolean_disposition(&run_config_version_invocation(
            config_version_step2_request,
            "PreParentVersionIsOne",
            InvocationVersions {
                root_pre: 5,
                root_post: 1,
                child_pre: 2,
                child_post: 3,
            },
            "child",
        )),
        "pre(present(self.parent) implies deref(value(self.parent)).versionNumber = 1); root is 5 in pre, 1 in post"
    );
}

// ---------------------------------------------------------------------------
// TC-466 step 3 (FR-107-AC-3): `ReachesTarget` over a `probe`
// invocation -- a variant of the `config-version` fixture package above
// that adds one operation, `probe(target: ConfigVersion)`, with no result
// and an empty frame (TC-466's own step 3 wording), and one precondition,
// `pre ReachesTarget using v on Config::ConfigVersion::probe { reaches(self,
// target, parent) }`. A distinct unit/package pair from step 1/2's (a
// different domain document, since `probe` is a new operation, not a new
// clause over `attemptUpdate`), so this section builds its own digest,
// request builder and snapshot/invocation shapes rather than reusing
// `config_version_unit_and_packages`/`config_version_request`.
// ---------------------------------------------------------------------------

/// The `probe` operation entry TC-466 step 3 adds to the `config-version`
/// package: one parameter `target: ConfigVersion`, no `returns` (the JSON
/// envelope's `operations[].returns` member is entirely absent for a
/// no-result operation -- `fsl-semantics`' own `model::intake` reads
/// `returns` as `Option`), and an empty frame (`modifies`/`creates`/
/// `deletes` all empty: `probe` reads, it never writes).
fn config_version_probe_operation() -> serde_json::Value {
    let config_version = config_version_type();
    let operation_identity = format!("{config_version}/probe");
    let target_identity = format!("{operation_identity}/target");
    json!({
        "identity": operation_identity,
        "name": "probe",
        "params": [
            {
                "identity": target_identity,
                "name": "target",
                "typeRef": config_version,
                "presence": "required",
                "nullable": false,
                "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": {
                    "generated": {
                        "generatorIdentity": target_identity,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [target_identity],
                    }
                },
            },
        ],
        "pre": [],
        "post": [],
        "origin": {
            "source": {
                "sourceIdentity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec"),
                "path": "spec.fspec",
                "startLine": 1,
                "startColumn": 1,
            },
        },
        "frame": {"modifies": [], "creates": [], "deletes": []},
    })
}

/// [`config_version_domain_document`] plus [`config_version_probe_operation`].
fn config_version_step3_domain_document() -> Vec<u8> {
    config_version_domain_document_with_operations(vec![config_version_probe_operation()])
}

/// The package provision holding [`config_version_step3_domain_document`]
/// and nothing else.
fn config_version_step3_packages() -> fsl_semantics::model::intake::PackageInput {
    fsl_semantics::model::intake::package_input([config_version_step3_domain_document().as_slice()])
        .unwrap()
}

/// The unit text selecting [`config_version_step3_domain_document`] as
/// model alias `Config`, with one precondition: `ReachesTarget`.
fn config_version_step3_unit_and_packages() -> (String, fsl_semantics::model::intake::PackageInput)
{
    let packages = config_version_step3_packages();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n\
         pre ReachesTarget using v on Config::ConfigVersion::probe {{ \
         reaches(self, target, parent) }}\n"
    );
    (unit, packages)
}

fn config_version_step3_request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = config_version_step3_unit_and_packages();
    config_version_request_for(
        unit,
        packages,
        "clause-run-config-version-step3.native",
        selection,
    )
}

/// A `ConfigVersion` snapshot for a `probe` invocation's `pre`/`post`
/// observation (no `anchor`, matching [`config_version_invocation_snapshot`]'s
/// own shape) over an arbitrary object graph, rather than the fixed
/// `root`/`child` pair invocation snapshots elsewhere in this file use --
/// step 3's `chain`/`loop` graphs need more than two objects and a
/// self-loop, which `config_version_objects` cannot express.
fn config_version_step3_snapshot(
    label: &DocumentRef,
    observation: &str,
    objects: &[serde_json::Value],
) -> Vec<u8> {
    let population = config_version_population_identity();
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": observation,
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [
            {"population": population, "complete": true, "objects": objects},
        ],
    });
    value.to_string().into_bytes()
}

/// One `ConfigVersion` object at `key`, `versionNumber` `1` (the shape
/// TC-466 step 3 needs cares only about `parent`, never `versionNumber`),
/// `parent` naming `parent_key` when `Some`, absent when `None`.
fn config_version_step3_object(key: &str, parent_key: Option<&str>) -> serde_json::Value {
    let population = config_version_population_identity();
    let config_version = config_version_type();
    let parent = match parent_key {
        Some(parent_key) => {
            json!({"present": {"reference": {"population": population, "key": parent_key}}})
        }
        None => json!({"absent": {}}),
    };
    json!({
        "key": key,
        "type": config_version,
        "fields": {"versionNumber": {"integer": "1"}, "parent": parent},
    })
}

/// The acyclic chain `a -> b -> c` (`a.parent = b`, `b.parent = c`,
/// `c.parent` absent) TC-466 step 3 (a)-(c) evaluates `ReachesTarget` over.
fn config_version_step3_chain_objects() -> Vec<serde_json::Value> {
    vec![
        config_version_step3_object("a", Some("b")),
        config_version_step3_object("b", Some("c")),
        config_version_step3_object("c", None),
    ]
}

/// The self-loop `a -> a` (`a.parent = a`) TC-466 step 3 (d) evaluates
/// `ReachesTarget` over.
fn config_version_step3_loop_objects() -> Vec<serde_json::Value> {
    vec![config_version_step3_object("a", Some("a"))]
}

/// A `probe` invocation naming `self_key`/`target_key`, `pre`/`post` both
/// `pre_ref`/`post_ref` (TC-466 step 3: "each invocation uses the same
/// snapshot as pre and post"), no result (`probe` has none): `parameters`
/// carries `target` as a bare `{"reference": {...}}`, not the `present`/
/// `absent`-wrapped shape an optional *field* value uses, because an
/// operation parameter's `(name, ValueType)` signature carries no separate
/// presence of its own (`fsl-semantics`' own `document::field_kind_matches`
/// doc comment).
fn config_version_probe_invocation_bytes(
    label: &DocumentRef,
    pre_ref: &DocumentRef,
    post_ref: &DocumentRef,
    self_key: &str,
    target_key: &str,
) -> Vec<u8> {
    let population = config_version_population_identity();
    let value = json!({
        "format": "filament.state.invocation/v1",
        "identity": document_identity_json(label),
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "context": config_version_type(),
        "operation": "probe",
        "self": {"population": population, "key": self_key},
        "pre": {
            "identity": document_identity_json(pre_ref),
        },
        "post": {
            "identity": document_identity_json(post_ref),
        },
        "parameters": {"target": {"reference": {"population": population, "key": target_key}}},
        "result": serde_json::Value::Null,
        "created": [],
        "deleted": [],
    });
    value.to_string().into_bytes()
}

/// One `probe` invocation's provisioned documents: the invocation's own
/// label (what a `ReachesTarget` selection names), and the snapshot and
/// invocation provisions keyed by label, ready for a `ClauseRunRequest`
/// or a hand-built `Provisions`.
struct ProbeDocuments {
    invocation: DocumentRef,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
}

/// Builds a `probe` invocation over `objects` (chain or loop), naming
/// `self_key`/`target_key` as the probe's `self` and `target`, with the same
/// graph snapshot as both `pre` and `post` (TC-466 step 3).
fn probe_documents(
    objects: &[serde_json::Value],
    self_key: &str,
    target_key: &str,
) -> ProbeDocuments {
    let (pre_label, pre_bytes) = document_ref_and_bytes("probe-pre", |label| {
        config_version_step3_snapshot(label, "pre", objects)
    });
    let (post_label, post_bytes) = document_ref_and_bytes("probe-post", |label| {
        config_version_step3_snapshot(label, "post", objects)
    });
    let (invocation_label, invocation_bytes) =
        document_ref_and_bytes("probe-invocation", |label| {
            config_version_probe_invocation_bytes(
                label,
                &pre_label,
                &post_label,
                self_key,
                target_key,
            )
        });

    ProbeDocuments {
        snapshots: BTreeMap::from([
            (pre_label.clone(), pre_bytes),
            (post_label.clone(), post_bytes),
        ]),
        invocations: BTreeMap::from([(invocation_label.clone(), invocation_bytes)]),
        invocation: invocation_label,
    }
}

/// Runs `ReachesTarget` over a `probe` invocation through `run_clause` end
/// to end (genuine FR-106 admission, then S6a), over
/// [`probe_documents`]`(objects, self_key, target_key)`.
fn run_config_version_probe(
    objects: &[serde_json::Value],
    self_key: &str,
    target_key: &str,
) -> ClauseDisposition {
    let documents = probe_documents(objects, self_key, target_key);
    let selection = config_version_invocation_selection("ReachesTarget", documents.invocation);
    let mut request = config_version_step3_request(ClauseRunSelection::Clause(selection));
    request.snapshots.extend(documents.snapshots);
    request.invocations.extend(documents.invocations);
    run_clause(request)
        .expect("a well-formed request always reports")
        .disposition
}

/// TC-466 step 3(a) (FR-107-AC-3): `self` `a`, `target` `c`, over the chain
/// `a -> b -> c` -- `a` reaches `c` through `parent`.
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_reaches_target_true_self_a_target_c_over_the_chain() {
    assert!(
        boolean_disposition(&run_config_version_probe(
            &config_version_step3_chain_objects(),
            "a",
            "c",
        )),
        "a -> b -> c: a reaches c through parent"
    );
}

/// TC-466 step 3(a)'s own charge-log assertion: `Completed(true)`, and the
/// `reaches` walk's own charges (filtered out of the full log, which also
/// carries the enclosing precondition's own accounting) are exactly
/// `[graph.expand, graph.edge, graph.expand, graph.edge,
/// graph.result-retain]` -- one expansion to enqueue `a` itself, then one
/// expand-and-edge pair per BFS step (`a` to `b`, `b` to `c`), and `c` (the
/// target) is found on that second edge, so the walk never expands `c`
/// itself before the closing retain. Uses [`evaluate_step3_case_a_with_meter`]
/// (below, TC-466 step 3(e)'s own seam) with a fresh, undenied meter, so
/// this is the one test in the file that names step 3(a)'s exact charge
/// log over a real `probe` invocation, distinct from the `NoCycle`
/// charge-log test above (a different clause, over a "never reaches"
/// exhaustive walk that ends in a third expansion, not a result found
/// early).
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_reaches_target_charge_log_over_the_chain() {
    let mut meter = Meter::new(default_accounting(1_000_000));
    let evaluation = evaluate_step3_case_a_with_meter(&mut meter);
    assert!(
        boolean_outcome(evaluation),
        "a -> b -> c: a reaches c through parent"
    );
    assert_eq!(step3_graph_charges(&meter), STEP3_CASE_A_GRAPH_CHARGES);
}

/// TC-466 step 3(b): `self` `a`, `target` `a`, over the chain -- `a` never
/// reaches itself (the chain is acyclic).
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_reaches_target_false_self_a_target_a_over_the_chain() {
    assert!(
        !boolean_disposition(&run_config_version_probe(
            &config_version_step3_chain_objects(),
            "a",
            "a",
        )),
        "a -> b -> c: a does not reach itself"
    );
}

/// TC-466 step 3(c): `self` `c`, `target` `a`, over the chain -- `c` has no
/// `parent`, so it reaches nothing.
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_reaches_target_false_self_c_target_a_over_the_chain() {
    assert!(
        !boolean_disposition(&run_config_version_probe(
            &config_version_step3_chain_objects(),
            "c",
            "a",
        )),
        "a -> b -> c: c has no parent, so c never reaches a"
    );
}

/// TC-466 step 3(d): `self` `a`, `target` `a`, over the self-loop `a -> a`
/// -- `a` reaches itself through its own `parent`.
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_reaches_target_true_self_a_target_a_over_the_loop() {
    assert!(
        boolean_disposition(&run_config_version_probe(
            &config_version_step3_loop_objects(),
            "a",
            "a",
        )),
        "a -> a: a reaches itself through its own parent"
    );
}

// ---------------------------------------------------------------------------
// TC-466 step 3(e) (FR-107-AC-3): a charge-denial `Meter` over
// step 3(a)'s own chain/self/target shape, denying the `reaches` walk's
// 1st through 5th charge in turn. `ClauseRunRequest` builds its own
// `Meter::new(request.accounting)` internally (`fsl-replay/src/spine/
// clause.rs`'s own `run_clause`) with no seam for a caller-supplied one, so
// this section calls the same two functions `run_clause` calls --
// `super::admit_clause_observations` (FR-106, `run_clause`'s own admission
// step) and `CheckedPackage::evaluate_clause` (S6a) -- directly, as the
// existing `no_cycle_completes_true_with_the_expected_reaches_charge_log`
// charge-log test above (this file's established seam for a hand-supplied
// `Meter`) does for `NoCycle`, but over a real FR-106-admitted `probe`
// invocation instead of a hand-built `AdmittedObservations`.
//
// Step 3(a)'s own chain (`self` `a`, `target` `c`) charges the `reaches`
// walk exactly `[graph.expand, graph.edge, graph.expand, graph.edge,
// graph.result-retain]` (TC-466's own Expected Results for step 3(a)):
// expand `a`, edge `a` to `b`, expand `b`, edge `b` to `c` -- which finds
// `target`, so the walk never expands `c` itself -- then the closing
// result retain. Its five charges are, in order: `graph.expand` occurrence
// 1, `graph.edge` occurrence 1, `graph.expand` occurrence 2, `graph.edge`
// occurrence 2, `graph.result-retain` occurrence 1 -- exactly what
// `filament_exact::InjectedDenial { point, occurrence: NonZeroU64::new(occurrence).expect("nonzero occurrence") }` denies.
// ---------------------------------------------------------------------------

/// Evaluates TC-466 step 3(a)'s `ReachesTarget` (`self` `a`, `target` `c`,
/// over the chain) through real FR-106 admission, charging `meter` instead
/// of a fresh one -- the seam sub-case (e) needs.
fn evaluate_step3_case_a_with_meter(meter: &mut Meter) -> filament_eval::Evaluation {
    let documents = probe_documents(&config_version_step3_chain_objects(), "a", "c");
    let (unit, packages) = config_version_step3_unit_and_packages();
    let compiled = compose(
        source(),
        "clause-run-config-version-step3-denial.native",
        unit.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("compile refused: {refusal:?}"));
    let package = &compiled.package;
    let clause = package
        .graph()
        .state_clause("ReachesTarget")
        .expect("ReachesTarget is declared");

    let provisions = Provisions {
        snapshots: &documents.snapshots,
        invocations: &documents.invocations,
    };
    let selection = config_version_invocation_selection("ReachesTarget", documents.invocation);
    let observations = admit_clause_observations(
        package.graph(),
        clause,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &provisions,
        &selection,
        ObservationLimits::default(),
    )
    .expect("step 3(a)'s own invocation is well-formed");

    let name = QualifiedName::unqualified("ReachesTarget").unwrap();
    package
        .evaluate_clause(&name, &observations, meter)
        .expect("ReachesTarget evaluates")
        .evaluation
}

/// FR-107: a clause reads its own observation by its kind -- `current`
/// for an invariant, `post` for a postcondition -- and never another one in
/// its place. `VersionUnchanged` over observations that lost their post
/// snapshot faults naming the missing clause observation rather than
/// evaluating over `pre`.
#[trace("TC-466")]
#[test]
fn a_postcondition_with_only_a_pre_observation_faults() {
    let compiled = config_version_compiled();
    let (_, packages) = config_version_unit_and_packages();
    let package = &compiled.package;
    let (pre, pre_bytes) = document_ref_and_bytes("only-pre", |label| {
        config_version_invocation_snapshot(label, "pre", 1, 2)
    });
    let (post, post_bytes) = document_ref_and_bytes("only-post", |label| {
        config_version_invocation_snapshot(label, "post", 1, 3)
    });
    let (invocation, invocation_bytes) = document_ref_and_bytes("only-invocation", |label| {
        config_version_invocation_bytes(label, &pre, &post, "child")
    });
    let snapshots = BTreeMap::from([(pre.clone(), pre_bytes), (post.clone(), post_bytes)]);
    let invocations = BTreeMap::from([(invocation.clone(), invocation_bytes)]);
    let clause = package
        .graph()
        .state_clause("VersionUnchanged")
        .expect("VersionUnchanged is declared");
    let mut observations = admit_clause_observations(
        package.graph(),
        clause,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &Provisions {
            snapshots: &snapshots,
            invocations: &invocations,
        },
        &config_version_invocation_selection("VersionUnchanged", invocation),
        ObservationLimits::default(),
    )
    .expect("changed-version admits");
    observations.post = None;
    let name = QualifiedName::unqualified("VersionUnchanged").unwrap();
    let mut meter = Meter::new(default_accounting(1_000_000));
    match package.evaluate_clause(&name, &observations, &mut meter) {
        Err(CallFailure::Fault(fault)) => {
            assert_eq!(fault.stage(), "S6a");
            assert_eq!(
                fault.invariant(),
                "clause-observations-missing-the-clause-observation"
            );
        }
        other => panic!("expected an S6a fault, got {other:?}"),
    }
}

/// Step 3(a)'s exact `reaches` charge log (TC-466's own Expected Results).
const STEP3_CASE_A_GRAPH_CHARGES: [ChargePoint; 5] = [
    ChargePoint::GraphExpand,
    ChargePoint::GraphEdge,
    ChargePoint::GraphExpand,
    ChargePoint::GraphEdge,
    ChargePoint::GraphResultRetain,
];

/// The `reaches` walk's own charges out of `meter`'s full admitted log,
/// which also carries the enclosing precondition's own accounting.
fn step3_graph_charges(meter: &Meter) -> Vec<ChargePoint> {
    meter
        .admitted_charges()
        .iter()
        .map(|charge| charge.point)
        .filter(|point| {
            matches!(
                point,
                ChargePoint::GraphExpand | ChargePoint::GraphEdge | ChargePoint::GraphResultRetain
            )
        })
        .collect()
}

/// Asserts that denying `point`'s `occurrence`th admission -- the walk's
/// `nth` charge (1-based) -- makes step 3(a) `Incomplete` at exactly that
/// charge: `charge_point` is `point`, the exhausted counter is
/// `work_units`, `nth - 1` work units were consumed before it, and the
/// admitted walk charges are exactly the first `nth - 1` entries of
/// [`STEP3_CASE_A_GRAPH_CHARGES`]. One of TC-466 step 3(e)'s five sub-cases;
/// each asserts a different prefix and point, so no two pass for the same
/// reason.
fn assert_step3_denial_is_incomplete(point: ChargePoint, occurrence: u64, nth: usize) {
    assert_eq!(
        STEP3_CASE_A_GRAPH_CHARGES[nth - 1],
        point,
        "the walk's charge {nth} is {:?}, not {point:?}",
        STEP3_CASE_A_GRAPH_CHARGES[nth - 1]
    );
    let mut meter =
        Meter::new(default_accounting(1_000_000)).with_injected_denial(InjectedDenial {
            point,
            occurrence: NonZeroU64::new(occurrence).expect("nonzero occurrence"),
        });
    let evaluation = evaluate_step3_case_a_with_meter(&mut meter);
    let FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) = evaluation.outcome else {
        panic!(
            "denying {point:?} occurrence {occurrence} (the reaches walk's charge {nth}) \
             should make ReachesTarget Incomplete, got {:?}",
            evaluation.outcome
        );
    };
    assert_eq!(incomplete.charge_point, point);
    assert_eq!(incomplete.limit_kind, LimitKind::WorkUnits);
    assert_eq!(incomplete.consumed, u64::try_from(nth - 1).unwrap());
    assert_eq!(
        step3_graph_charges(&meter),
        STEP3_CASE_A_GRAPH_CHARGES[..nth - 1],
        "only the walk's first {} charges are admitted before the denial",
        nth - 1
    );
}

/// TC-466 step 3(e), sub-case 1: deny the `reaches` walk's 1st charge
/// (`graph.expand` occurrence 1, the enqueue of `a` itself).
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_incomplete_when_the_first_reaches_charge_is_denied() {
    assert_step3_denial_is_incomplete(ChargePoint::GraphExpand, 1, 1);
}

/// TC-466 step 3(e), sub-case 2: deny the `reaches` walk's 2nd charge
/// (`graph.edge` occurrence 1, the edge from `a` to `b`).
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_incomplete_when_the_second_reaches_charge_is_denied() {
    assert_step3_denial_is_incomplete(ChargePoint::GraphEdge, 1, 2);
}

/// TC-466 step 3(e), sub-case 3: deny the `reaches` walk's 3rd charge
/// (`graph.expand` occurrence 2, the enqueue of `b`).
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_incomplete_when_the_third_reaches_charge_is_denied() {
    assert_step3_denial_is_incomplete(ChargePoint::GraphExpand, 2, 3);
}

/// TC-466 step 3(e), sub-case 4: deny the `reaches` walk's 4th charge
/// (`graph.edge` occurrence 2, the edge from `b` to `c`).
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_incomplete_when_the_fourth_reaches_charge_is_denied() {
    assert_step3_denial_is_incomplete(ChargePoint::GraphEdge, 2, 4);
}

/// TC-466 step 3(e), sub-case 5: deny the `reaches` walk's 5th and final
/// charge (`graph.result-retain` occurrence 1). Step 3(a)'s own charge log
/// is exactly `[graph.expand, graph.edge, graph.expand, graph.edge,
/// graph.result-retain]` -- unlike the `NoCycle` "never reaches" charge-log
/// test above, `target` (`c`) is found on the second edge (`b` to `c`), so
/// the walk never expands `c` itself; it goes straight to the closing
/// retain.
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_incomplete_when_the_fifth_reaches_charge_is_denied() {
    assert_step3_denial_is_incomplete(ChargePoint::GraphResultRetain, 1, 5);
}

/// TC-466 step 3(e) control: denying `graph.expand` occurrence 3 -- a
/// charge step 3(a)'s walk never makes, because it finds `c` on the second
/// edge -- never fires, so `ReachesTarget` still completes `true` with the
/// full five-charge log. This is what makes the five sub-cases above
/// discriminating: a denial that missed its charge would complete `true`
/// here rather than go `Incomplete`.
#[trace("TC-466", "FR-107-AC-3")]
#[test]
fn tc466_step3_completes_true_when_the_denied_charge_is_never_made() {
    let mut meter =
        Meter::new(default_accounting(1_000_000)).with_injected_denial(InjectedDenial {
            point: ChargePoint::GraphExpand,
            occurrence: NonZeroU64::new(3).expect("nonzero occurrence"),
        });
    let evaluation = evaluate_step3_case_a_with_meter(&mut meter);
    assert!(
        boolean_outcome(evaluation),
        "a -> b -> c: a reaches c, the third expansion is never charged"
    );
    assert_eq!(step3_graph_charges(&meter), STEP3_CASE_A_GRAPH_CHARGES);
}

// ---------------------------------------------------------------------------
// FR-109-AC-6: an I3 extracted source.
// ---------------------------------------------------------------------------

#[cfg(feature = "filament-extraction")]
mod extracted {
    use super::*;
    use fsl_foundation::{Source, SourceIdentity};

    const FILAMENT_PACKAGE: &str = "example/clause-run";

    pub(super) fn original_identity() -> SourceIdentity {
        SourceIdentity::new("agent-ix", "ix://example/clause-run/spec")
    }

    pub(super) fn body_identity() -> SourceIdentity {
        SourceIdentity::new("agent-ix", "clause-run-body")
    }

    /// The authored Markdown document whose one fence under the `no_cycle`
    /// heading, tagged `language`, is the `NoCycle` unit, plus an
    /// unselected fence.
    pub(super) fn original_text_in(language: &str) -> String {
        let (unit, _) = unit_and_packages();
        let indented = unit
            .lines()
            .map(|line| format!("  {line}\n"))
            .collect::<String>();
        format!(
            "# Ω Clause run document\n\n## Invariants\n\n### no_cycle\n  ```{language}\n{indented}  ```\n\n\
             ### unselected\n```ix:native\nopaque body remains unparsed\n```\n\n## Notes\nλ authored source.\n"
        )
        .replace('\n', "\r\n")
    }

    /// `fsl_source::extract`'s verified body of the `ix:native` `no_cycle`
    /// fence.
    fn extracted() -> fsl_source::ExtractedSource {
        extracted_in("ix:native")
    }

    /// The `no_cycle` fence of a document holding `unit`, extracted.
    fn extracted_unit(unit: &str) -> fsl_source::ExtractedSource {
        let text = format!("# Doc\n\n## Invariants\n\n### no_cycle\n```ix:native\n{unit}```\n");
        let original = Source::read(original_identity(), "rules.md", text.as_bytes(), text.len())
            .expect("the fixture document reads");
        let context = fsl_source::clause_context(FILAMENT_PACKAGE, &original)
            .expect("the clause-only Quire context validates");
        fsl_source::extract(
            original,
            &context,
            fsl_source::Selection {
                clause_id: "no_cycle".to_owned(),
                package: FILAMENT_PACKAGE.to_owned(),
                body: body_identity(),
            },
            fsl_source::Limits::default(),
        )
        .expect("the no_cycle fence extracts")
    }

    /// The healthy `NoCycle` unit plus a second invariant.
    pub(super) fn two_clause_body() -> fsl_source::ExtractedSource {
        let (unit, _) = unit_and_packages();
        extracted_unit(&format!(
            "{unit}invariant Other using v on M::Node at current {{ true }}\n"
        ))
    }

    pub(super) fn syntax_error_body() -> fsl_source::ExtractedSource {
        extracted_unit("this is not an FSL unit\n")
    }

    /// `fsl_source::extract`'s verified body of the `no_cycle` fence tagged
    /// `language`.
    pub(super) fn extracted_in(language: &str) -> fsl_source::ExtractedSource {
        let text = original_text_in(language);
        let original = Source::read(original_identity(), "rules.md", text.as_bytes(), text.len())
            .expect("the fixture document reads");
        let context = fsl_source::clause_context(FILAMENT_PACKAGE, &original)
            .expect("the clause-only Quire context validates");
        fsl_source::extract(
            original,
            &context,
            fsl_source::Selection {
                clause_id: "no_cycle".to_owned(),
                package: FILAMENT_PACKAGE.to_owned(),
                body: body_identity(),
            },
            fsl_source::Limits::default(),
        )
        .expect("the no_cycle fence extracts")
    }

    /// TC-468 step 6 (FR-109-AC-6): the healthy-parent request whose unit
    /// is an I3 extracted source compiles the extracted body and reports
    /// `success` as the program source does.
    #[trace("TC-468", "FR-109-AC-6", "FR-030-AC-1", "FR-030-AC-2")]
    #[test]
    fn run_clause_compiles_an_extracted_body() {
        let (mut request, _label) = no_cycle_request(&[("a", Some("b")), ("b", None)]);
        let (unit, _packages) = unit_and_packages();
        let extracted = extracted();
        let body = extracted.map().body();
        let expected_body = unit
            .lines()
            .map(|line| format!("  {line}\r\n"))
            .collect::<String>();
        assert_eq!(
            body.text(),
            expected_body.trim_end_matches("\r\n"),
            "the extracted body is the fenced unit"
        );
        assert_eq!(extracted.map().original().identity(), &original_identity());
        assert_eq!(extracted.map().body().identity(), &body_identity());
        request.source = ClauseRunSource::Extracted(extracted);
        let report = run_clause(request).expect("a well-formed request always reports");

        assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
        assert_eq!(report.disposition.truth(), Some(true));
        assert_eq!(report.disposition.category().exit_code(), 0);
    }

    /// TC-468 step 6 (FR-109-AC-6): a violating-parent I3 request reports
    /// `violation`, and a compile refusal over an I3 source (no domain
    /// package supplied) reports stage `compile`.
    #[trace("TC-468", "FR-109-AC-6", "FR-030-AC-1", "FR-030-AC-2", "FR-031-AC-2")]
    #[test]
    fn run_clause_reports_a_violation_and_a_compile_refusal_over_an_extracted_body() {
        let (mut violating, _) = no_cycle_request(&[("a", Some("b")), ("b", Some("a"))]);
        violating.source = ClauseRunSource::Extracted(extracted());
        let report = run_clause(violating).expect("a well-formed request always reports");
        assert_eq!(report.disposition.truth(), Some(false));
        assert_eq!(report.disposition.category().exit_code(), 10);

        let (mut missing, _) = no_cycle_request(&[("a", None)]);
        missing.source = ClauseRunSource::Extracted(extracted());
        missing.packages = fsl_semantics::model::intake::PackageInput::new();
        let report = run_clause(missing).expect("a well-formed request always reports");
        assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    }
}

/// TC-468 step 6 (FR-109-AC-6): an I3 extracted source whose fence declares
/// a language other than `ix:native` reports stage `compile`, `refusal`,
/// `unknown_language`, exit 20.
#[cfg(feature = "filament-extraction")]
#[trace("TC-468", "FR-109-AC-6", "FR-031-AC-2")]
#[test]
fn run_clause_refuses_an_extracted_fence_that_is_not_ix_native() {
    use extracted::extracted_in;
    let (mut request, _) = no_cycle_request(&[("a", None)]);
    let source = extracted_in("ix:formal");
    assert_eq!(source.language(), "ix:formal");
    request.source = ClauseRunSource::Extracted(source);
    let report = run_clause(request).expect("a well-formed request always reports");
    match &report.disposition {
        ClauseDisposition::UnknownLanguage { language } => assert_eq!(language, "ix:formal"),
        other => panic!("expected UnknownLanguage, got {other:?}"),
    }
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Refusal
    );
    assert_eq!(report.disposition.truth(), None);
    assert_eq!(
        report.disposition.category().exit_code(),
        fsl_foundation::diagnostic::Code::UnknownLanguage
            .category()
            .exit_code()
    );
    assert_eq!(report.disposition.category().exit_code(), 20);
}

/// FR-031-AC-9 (TC-109): an extracted body declaring two clauses refuses at
/// compile with `extraction-clause-count` and the actual count, on the
/// single-run route.
#[cfg(feature = "filament-extraction")]
#[trace("TC-109", "FR-031-AC-9")]
#[test]
fn run_clause_refuses_an_extracted_body_declaring_two_clauses() {
    let (mut request, _) = no_cycle_request(&[("a", None)]);
    request.source = ClauseRunSource::Extracted(extracted::two_clause_body());
    let report = run_clause(request).expect("a well-formed request always reports");
    assert!(matches!(
        report.disposition,
        ClauseDisposition::ExtractionClauseCount { actual: 2 }
    ));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    assert_eq!(report.disposition.truth(), None);
}

/// FR-031-AC-9 (TC-109): the same refusal on the batch route.
#[cfg(feature = "filament-extraction")]
#[trace("TC-109", "FR-031-AC-9")]
#[test]
fn run_clause_batch_refuses_an_extracted_body_declaring_two_clauses() {
    let (mut request, _) = no_cycle_request(&[("a", None)]);
    request.source = ClauseRunSource::Extracted(extracted::two_clause_body());
    match crate::spine::run_clause_batch(vec![request]).expect("one compilation") {
        crate::spine::ClauseRunBatchOutcome::CompileRefusal(report) => assert!(matches!(
            report.disposition,
            ClauseDisposition::ExtractionClauseCount { actual: 2 }
        )),
        crate::spine::ClauseRunBatchOutcome::Reports(_) => {
            panic!("the batch must refuse at compile")
        }
    }
}

/// FR-031-AC-9 (TC-109): the same refusal on the trace-subject route.
#[cfg(feature = "filament-extraction")]
#[trace("TC-109", "FR-031-AC-9")]
#[test]
fn run_trace_subject_clause_refuses_an_extracted_body_declaring_two_clauses() {
    let (_, packages) = unit_and_packages();
    let report = crate::spine::run_trace_subject_clause(crate::spine::TraceSubjectClauseRequest {
        source: ClauseRunSource::Extracted(extracted::two_clause_body()),
        package_name: "fixture".to_owned(),
        packages,
        dependencies: DependencyInput::default(),
        name: "NoCycle".to_owned(),
        subject: filament_exact::ValueType::Boolean,
        samples: Vec::new(),
        limits: SpineLimits::default(),
        accounting: default_accounting(1_000_000),
    })
    .expect("a well-formed request always reports");
    assert!(matches!(
        report.disposition,
        ClauseDisposition::ExtractionClauseCount { actual: 2 }
    ));
}

/// FR-031-AC-9 (TC-109): an extracted body with a syntax error refuses at
/// compile with FR-109's source refusal, not the clause-count refusal.
#[cfg(feature = "filament-extraction")]
#[trace("TC-109", "FR-031-AC-9")]
#[test]
fn run_clause_refuses_an_extracted_body_with_a_syntax_error_at_the_source() {
    let (mut request, _) = no_cycle_request(&[("a", None)]);
    request.source = ClauseRunSource::Extracted(extracted::syntax_error_body());
    let report = run_clause(request).expect("a well-formed request always reports");
    let ClauseDisposition::Compile(refusal) = &report.disposition else {
        panic!("expected a compile refusal, got {:?}", report.disposition);
    };
    assert_eq!(
        refusal.code(),
        fsl_foundation::diagnostic::Code::InvalidSyntax
    );
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    assert_eq!(report.disposition.truth(), None);
}
// ---------------------------------------------------------------------------
// FR-105: S4 state-node emission (TC-462, TC-463).
// ---------------------------------------------------------------------------

fn config_version_compiled() -> ComposedUnit {
    let (unit, packages) = config_version_unit_and_packages();
    compose(
        source(),
        "clause-run-config-version.native",
        unit.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("compile refused: {refusal:?}"))
}

/// `node`'s body, expecting a `filament.op.state.clause` application, and the
/// `clause` its `state_clause` member names.
fn state_clause_kind(node: &fsl_semantics::check::SemanticNode) -> &'static str {
    let fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm {
        operator,
        operation,
        ..
    }) = node.body()
    else {
        panic!(
            "state_clause body must be an application, got {:?}",
            node.body()
        );
    };
    assert_eq!(*operator, fsl_semantics::check::Operator::StateClause);
    assert_eq!(operation.identity(), "filament.op.state.clause");
    match operation.member() {
        Some(fsl_semantics::value::Member::StateClause { clause, .. }) => match clause {
            filament_semantic_value::temporal::StateClauseKind::Invariant => "invariant",
            filament_semantic_value::temporal::StateClauseKind::Constraint => "constraint",
            filament_semantic_value::temporal::StateClauseKind::Precondition => "precondition",
            filament_semantic_value::temporal::StateClauseKind::Postcondition => "postcondition",
        },
        other => panic!("state_clause member must be StateClause, got {other:?}"),
    }
}

/// TC-462 (FR-105-AC-1, FR-105-AC-2): S4 emits exactly the `state` nodes
/// FR-105's Outputs table describes for FR-108's unit: three `state_clause`
/// nodes (`invariant`, `invariant`, `postcondition`), one `operation_anchor`
/// (context `ConfigVersion`, operation `"attemptUpdate"`) and one `frame`
/// (`modifies` exactly `versionNumber`, `creates`/`deletes` empty) -- and no
/// `model`/`field_declaration`, `model`/`operation_declaration`,
/// `state`/`snapshot` or `state`/`transition` node. Also FSpec FR-341-AC-10:
/// every `value`/`parameter` node this compile builds (the clauses' `self`
/// and `result`; this fixture's `attemptUpdate` binds no operation
/// parameters, but they go through the same `parameter()` call) has an
/// occurrence with role `expression`.
#[trace("TC-462", "FR-105-AC-1")]
#[trace("TC-462", "FR-105-AC-2")]
#[trace("TC-462", "FSpec-FR-341-AC-10")]
#[test]
fn s4_emits_exactly_the_fr_105_state_nodes() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let state_nodes: Vec<&fsl_semantics::check::SemanticNode> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| node.node_tag() == fsl_semantics::check::NodeTag::State)
        .collect();

    let mut clause_kinds: Vec<&str> = state_nodes
        .iter()
        .filter(|node| node.semantic_form() == "state_clause")
        .map(|node| state_clause_kind(node))
        .collect();
    clause_kinds.sort_unstable();
    assert_eq!(clause_kinds, ["invariant", "invariant", "postcondition"]);

    let anchors: Vec<_> = state_nodes
        .iter()
        .filter(|node| node.semantic_form() == "operation_anchor")
        .collect();
    assert_eq!(anchors.len(), 1, "{anchors:?}");
    let fsl_semantics::check::BodyTerm::Aggregate(fsl_semantics::check::AggregateTerm {
        members,
        ..
    }) = anchors[0].body()
    else {
        panic!("operation_anchor body must be an aggregate");
    };
    let [context, operation, frame_ref] = members.as_slice() else {
        panic!("operation_anchor has exactly 3 bindings, got {members:?}");
    };
    let fsl_semantics::check::MemberTerm::Binding(fsl_semantics::check::Binding {
        name,
        value,
        ..
    }) = operation
    else {
        panic!("operation_anchor's second member is a binding");
    };
    assert_eq!(name, "operation");
    let fsl_semantics::check::BindingValue::Leaf(fsl_semantics::check::LeafTerm::Literal {
        value: fsl_semantics::check::LiteralValue::Text(text),
        ..
    }) = value
    else {
        panic!("operation's own value is a text literal");
    };
    assert_eq!(text, "attemptUpdate");
    let fsl_semantics::check::MemberTerm::Binding(fsl_semantics::check::Binding {
        name: context_name,
        value: context_value,
        binder: _,
    }) = context
    else {
        panic!("operation_anchor's first member is a binding");
    };
    assert_eq!(context_name, "context");
    let fsl_semantics::check::BindingValue::Leaf(fsl_semantics::check::LeafTerm::Reference {
        target: context_ref,
    }) = context_value
    else {
        panic!("context's value is a reference");
    };

    // FND-005: find ConfigVersion's own `model`/`object_type` node
    // independently of the anchor/frame chain above, through
    // `resolve_declaration` -- the model correspondence FR-088-AC-2 built
    // during checking, not a value this test derived from the emission
    // path it is checking. If `context_ref`/`only.declaration()` above
    // consistently named the wrong node (say, the population node), this
    // lookup would still find the real one and the comparison below would
    // catch the mismatch.
    let expected_declaration = filament_checked::key::DeclarationKey {
        package: CONFIG_VERSION_PACKAGE_IDENTITY.to_owned(),
        node: config_version_type(),
    };
    let config_version_node = graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::Model
                && node.semantic_form() == "object_type"
                && graph.resolve_declaration(node.key()) == Some(&expected_declaration)
        })
        .expect("ConfigVersion's own object_type node is in the graph")
        .key();
    assert_eq!(
        crate::adm(context_ref),
        config_version_node,
        "operation_anchor's context is ConfigVersion's own node, verified via resolve_declaration"
    );

    // TC-462 step 2: each invariant's own anchor argument (state_clause's
    // second application argument) also names ConfigVersion directly --
    // an invariant has no operation to anchor at, so lowering anchors it
    // at its own context object type (`Lowering::state_clause`, the `None`
    // arm).
    for node in state_nodes
        .iter()
        .filter(|node| node.semantic_form() == "state_clause")
        .filter(|node| state_clause_kind(node) == "invariant")
    {
        let fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm {
            arguments,
            ..
        }) = node.body()
        else {
            panic!("state_clause body must be an application");
        };
        let [_, anchor_argument, _] = arguments.as_slice() else {
            panic!("state_clause has exactly 3 arguments, got {arguments:?}");
        };
        let fsl_semantics::check::MemberTerm::Leaf(fsl_semantics::check::LeafTerm::Reference {
            target,
        }) = anchor_argument
        else {
            panic!("state_clause's anchor argument is a reference");
        };
        assert_eq!(
            crate::adm(target),
            config_version_node,
            "an invariant's anchor argument names ConfigVersion's own node"
        );
    }

    let frames: Vec<_> = state_nodes
        .iter()
        .filter(|node| node.semantic_form() == "frame")
        .collect();
    assert_eq!(frames.len(), 1, "{frames:?}");
    let fsl_semantics::check::BodyTerm::Frame(fsl_semantics::check::FrameTerm {
        modifies,
        creates,
        deletes,
        deletes_scoped,
    }) = frames[0].body()
    else {
        panic!(
            "frame body must be BodyTerm::Frame, got {:?}",
            frames[0].body()
        );
    };
    assert!(creates.is_empty(), "{creates:?}");
    assert!(deletes.is_empty(), "{deletes:?}");
    assert!(deletes_scoped.is_empty(), "{deletes_scoped:?}");
    let [only] = modifies.as_slice() else {
        panic!("exactly one modifies entry, got {modifies:?}");
    };
    assert_eq!(only.field_name(), Some("versionNumber"));
    assert_eq!(
        crate::adm(&only.declaration()),
        crate::adm(context_ref),
        "modifies names ConfigVersion's own node"
    );
    assert_eq!(
        frames[0].semantic_type(),
        Some(crate::adm(context_ref)),
        "the frame's own semantic_type is the declaring object type"
    );
    let fsl_semantics::check::MemberTerm::Binding(fsl_semantics::check::Binding {
        name: frame_name,
        value: frame_value,
        binder: _,
    }) = frame_ref
    else {
        panic!("operation_anchor's third member is a binding");
    };
    assert_eq!(frame_name, "frame");
    let fsl_semantics::check::BindingValue::Leaf(fsl_semantics::check::LeafTerm::Reference {
        target: frame_target,
    }) = frame_value
    else {
        panic!("frame's value is a reference");
    };
    assert_eq!(
        crate::adm(frame_target),
        frames[0].key(),
        "the anchor's frame binding names the frame node"
    );

    // No model/field_declaration, model/operation_declaration,
    // state/snapshot or state/transition node (ADR-012 §15.3/§15.4).
    for node in graph.semantic_graph().nodes() {
        assert_ne!(
            (node.node_tag(), node.semantic_form()),
            (fsl_semantics::check::NodeTag::Model, "field_declaration")
        );
        assert_ne!(
            (node.node_tag(), node.semantic_form()),
            (
                fsl_semantics::check::NodeTag::Model,
                "operation_declaration"
            )
        );
        assert_ne!(
            (node.node_tag(), node.semantic_form()),
            (fsl_semantics::check::NodeTag::State, "snapshot")
        );
        assert_ne!(
            (node.node_tag(), node.semantic_form()),
            (fsl_semantics::check::NodeTag::State, "transition")
        );
    }

    // FSpec FR-341-AC-10: a state clause's own `self`, `result`
    // and operation-parameter nodes are `value`/`parameter` nodes like any
    // other binder, so their own occurrence also carries role `expression`,
    // not `anchor` -- the function-parameter case is covered by
    // `fsl-package`'s `source_text_compiles_through_the_spine_and_reads_back_verified`;
    // this is the state-clause side of the same requirement.
    let parameter_nodes: Vec<_> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::Value
                && node.semantic_form() == "parameter"
        })
        .collect();
    assert!(
        !parameter_nodes.is_empty(),
        "ConfigVersion's clauses bind self, result and operation parameters"
    );
    for node in &parameter_nodes {
        let key = node.key();
        let mut placed = 0;
        for (_, origin, _) in graph.occurrences().filter(|(id, _, _)| *id == key) {
            assert_eq!(
                origin.role().as_str(),
                "expression",
                "FR-341-AC-10: {key:?}'s occurrence has role expression"
            );
            placed += 1;
        }
        assert!(placed > 0, "{key:?} has at least one recorded occurrence");
    }
}

/// TC-463 step 4 (FR-105-AC-6): a fault injected at the ConfigVersion state
/// clause's own `frame` node refuses the whole compile and emits no `state`
/// node and no package bytes -- AC-6's own frame-node claim. `fsl-package`'s
/// generic mid-list fault test
/// (`a_fault_injected_partway_through_node_emission_writes_nothing`) proves
/// the same all-or-nothing mechanism, but only over three plain function
/// nodes with no `state`/`frame` node; this test drives it over the real
/// `frame` node of a compiled state-clause package. It reaches
/// `fsl-package`'s `test-support`-gated seam
/// (`emit_checked_with_fault`/`checked_node_id_of`) across the crate
/// boundary, enabled only by this crate's own `[dev-dependencies]` edge
/// (`fsl-replay/Cargo.toml`; `no_shipped_dependency_enables_test_support`
/// checks no shipped dependency ever enables it).
#[trace("TC-463", "FR-105-AC-6")]
#[test]
fn a_fault_on_the_frame_node_refuses_the_whole_config_version_package() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let frame_key = graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::State
                && node.semantic_form() == "frame"
        })
        .expect("exactly one frame node (asserted by s4_emits_exactly_the_fr_105_state_nodes)")
        .key();
    let frame_id = fsl_package::checked_node_id_of(&frame_key);
    let fault_reason = "fault injection (test): forced encoding failure at the frame node";

    let refusal = fsl_package::emit_checked_with_fault(
        &compiled.package,
        |id| {
            if *id == frame_id {
                Some(fsl_package::EmitRefusal::Encoding {
                    reason: fault_reason.to_owned(),
                })
            } else {
                None
            }
        },
        EmitLimits::fixture(),
    )
    .expect_err("a fault at the frame node refuses the whole package");

    // The fault actually fired at the frame node, not some earlier,
    // unrelated refusal the fixture happened to trip.
    assert!(
        matches!(&refusal, fsl_package::EmitRefusal::Encoding { reason } if reason == fault_reason),
        "{refusal:?}"
    );
    // `EmitRefusal::Encoding` carries no package: every path from here to a
    // built `Emission` (and therefore to an emitted `state` node or wire
    // bytes) runs only after `emit_package_inner`'s `nodes` step has fully
    // collected, which this fault stops before completing
    // (`collect::<Result<Vec<_>, _>>()?` drops the partial `Vec` on the
    // first `Err`). There is no partial `Emission`, no emitted `state` node
    // and no package bytes for a caller to observe -- the all-or-nothing
    // violation AC-6 guards against is unrepresentable by this function's
    // own return type, not merely untested.
}

/// TC-462 (FR-105-AC-2): the `BodyNames` Frame dependency-walk arm
/// (`fsl-package`'s generic emitter, `emit.rs`) actually lists the frame's
/// `modifies` declaration among the emitted node's own `dependencies` --
/// the graph-reading test above only sees the in-process `SemanticGraph`,
/// so replacing that arm's body with `{}` would still pass every other
/// test here while the emitted frame stopped naming ConfigVersion as a
/// dependency, violating FR-340. This decodes `compiled.emitted.bytes()`
/// directly, the one non-ignored assertion on the emitted wire.
#[trace("TC-462", "FR-105-AC-2")]
#[test]
fn s4_emitted_frame_node_lists_configversion_in_dependencies() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let expected_declaration = filament_checked::key::DeclarationKey {
        package: CONFIG_VERSION_PACKAGE_IDENTITY.to_owned(),
        node: config_version_type(),
    };
    let config_version_node = graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::Model
                && node.semantic_form() == "object_type"
                && graph.resolve_declaration(node.key()) == Some(&expected_declaration)
        })
        .expect("ConfigVersion's own object_type node is in the graph")
        .key();
    let expected_id = wire_node_id(config_version_node.clone());

    let wire: serde_json::Value =
        serde_json::from_slice(compiled.emitted.bytes()).expect("emitted bytes are JSON");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic_graph.nodes is an array");
    let frame = nodes
        .iter()
        .find(|node| node["body"]["term"] == "frame")
        .expect("exactly one emitted frame node");
    assert_eq!(
        frame["body"]["modifies"],
        json!([{
            "kind": "field", "declaration": expected_id, "name": "versionNumber",
            "scope": "every-object",
        }]),
        "the emitted frame body's modifies entry"
    );
    assert_eq!(frame["body"]["creates"], json!([]));
    assert_eq!(frame["body"]["deletes"], json!([]));
    assert_eq!(frame["body"]["deletes_scoped"], json!([]));
    assert!(
        frame["dependencies"]
            .as_array()
            .expect("dependencies is an array")
            .contains(&expected_id),
        "the frame's own emitted dependencies must list ConfigVersion: {:?}",
        frame["dependencies"]
    );
}

/// TC-463 step 2 (FR-105-AC-4): compiling FR-108's unit twice gives
/// identical bytes.
#[trace("TC-463", "FR-105-AC-4")]
#[test]
fn s4_state_package_emission_is_stable_across_compiles() {
    let first = config_version_compiled();
    let second = config_version_compiled();
    assert_eq!(
        first.emitted.bytes(),
        second.emitted.bytes(),
        "compiling the same unit twice gives identical bytes"
    );
}

// ---------------------------------------------------------------------------
// FR-105-AC-2/AC-4 remainder: dependencies and
// occurrences beyond the frame, the state_clause `semantic_type`, the
// condition-term shapes, and the rename/`<=`/duplicate/second-post/
// Sub-anchor-sharing FR-105-AC-4 cases `s4_state_package_emission_is_
// stable_across_compiles` above does not cover.
// ---------------------------------------------------------------------------

/// ConfigVersion's own `model`/`object_type` node key, found the same way
/// `s4_emits_exactly_the_fr_105_state_nodes` does (FND-005): through
/// `resolve_declaration`, the model correspondence FR-088-AC-2 built during
/// checking, independently of whatever anchor/frame/field-read this test
/// is itself checking.
fn config_version_node_key(graph: &fsl_semantics::CheckedGraph) -> NodeKey {
    let expected_declaration = filament_checked::key::DeclarationKey {
        package: CONFIG_VERSION_PACKAGE_IDENTITY.to_owned(),
        node: config_version_type(),
    };
    graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::Model
                && node.semantic_form() == "object_type"
                && graph.resolve_declaration(node.key()) == Some(&expected_declaration)
        })
        .expect("ConfigVersion's own object_type node is in the graph")
        .key()
}

/// The single `Boolean` scalar type node: `Lowering::scalar` dedups
/// identical content to one key, so every `Boolean`-typed expression in the
/// unit -- including a `state_clause`'s own `semantic_type` (FR-105's
/// Outputs table) -- shares this one node.
fn boolean_scalar_type_node_key(graph: &fsl_semantics::CheckedGraph) -> NodeKey {
    graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::ScalarType
                && node.semantic_form() == "boolean"
        })
        .expect("the Boolean scalar type node is in the graph")
        .key()
}

/// Every `state`/`state_clause` node of `graph`, each paired with its
/// FR-105 clause kind ([`state_clause_kind`]).
fn state_clause_nodes(
    graph: &fsl_semantics::CheckedGraph,
) -> Vec<(&fsl_semantics::check::SemanticNode, &'static str)> {
    graph
        .semantic_graph()
        .nodes()
        .filter(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::State
                && node.semantic_form() == "state_clause"
        })
        .map(|node| (node, state_clause_kind(node)))
        .collect()
}

/// `node`'s condition term: a `state_clause` body's 3rd application
/// argument (FR-105's Outputs table: `aggregate` of parameters, a
/// `reference` to the anchor, then the condition).
fn state_clause_condition(
    node: &fsl_semantics::check::SemanticNode,
) -> &fsl_semantics::check::MemberTerm {
    let fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm {
        arguments,
        ..
    }) = node.body()
    else {
        panic!("state_clause body must be an application");
    };
    let [_, _, condition] = arguments.as_slice() else {
        panic!("state_clause has exactly 3 arguments, got {arguments:?}");
    };
    condition
}

/// The `state_clause` node of the clause declared as `name`, found through
/// `CheckedGraph::state_clause`'s own identity (FR-104's in-process record),
/// never inferred from the body shape this file is checking.
fn named_clause_node<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    name: &str,
) -> &'g fsl_semantics::check::SemanticNode {
    let identity = graph
        .state_clause(name)
        .unwrap_or_else(|| panic!("clause {name} is checked"))
        .identity();
    graph
        .semantic_graph()
        .node(identity.clone())
        .unwrap_or_else(|| panic!("clause {name}'s node {identity} is in the graph"))
}

/// The one `state`/`<form>` node of `graph` (`operation_anchor` or `frame`).
fn single_state_node_key(graph: &fsl_semantics::CheckedGraph, form: &str) -> NodeKey {
    let keys: Vec<NodeKey> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::State && node.semantic_form() == form
        })
        .map(fsl_semantics::check::SemanticNode::key)
        .collect();
    let [key] = keys.as_slice() else {
        panic!("exactly one state/{form} node, got {keys:?}");
    };
    key.clone()
}

/// The body of the `expression` node `leaf` references (FR-093's
/// application-node preimage: every nested application is its own node,
/// named from its parent by reference), or `None` for any other leaf.
fn resolve_expression<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    leaf: &fsl_semantics::check::LeafTerm,
) -> Option<&'g fsl_semantics::check::BodyTerm> {
    let fsl_semantics::check::LeafTerm::Reference { target } = leaf else {
        return None;
    };
    let node = graph.semantic_graph().node(crate::adm(target))?;
    (node.node_tag() == fsl_semantics::check::NodeTag::Expression).then(|| node.body())
}

/// Depth-first search of the expression nodes `leaves` reference
/// ([`resolve_expression`]), never into model, type or parameter nodes, for
/// the first application `matches` accepts. The expression graph is
/// content-addressed, so it is acyclic and the walk terminates.
fn find_application<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    leaves: Vec<&fsl_semantics::check::LeafTerm>,
    matches: &dyn Fn(&fsl_semantics::check::ApplicationTerm) -> bool,
) -> Option<&'g fsl_semantics::check::ApplicationTerm> {
    leaves.into_iter().find_map(|leaf| {
        let body = resolve_expression(graph, leaf)?;
        if let fsl_semantics::check::BodyTerm::Application(application) = body {
            if matches(application) {
                return Some(application);
            }
        }
        find_application(graph, body.leaves(), matches)
    })
}

/// [`find_application`] for the first application under `term` whose
/// operator is `operator` -- e.g. the `filament.op.state.pre`/`filament.op.model.
/// reaches_field` subterm FR-105-AC-2 requires, nested inside the
/// equality/negation the clause's own condition wraps it in.
fn find_application_by_operator<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    term: &fsl_semantics::check::MemberTerm,
    operator: fsl_semantics::check::Operator,
) -> Option<&'g fsl_semantics::check::ApplicationTerm> {
    find_application(graph, term.leaves(), &|found| found.operator == operator)
}

/// The `Member::Field` of the first field-read application under `term`
/// naming `field_name` -- the member FR-093 gives `deref(self).f`
/// (FR-105's condition-lowering rule).
fn find_field_read_member<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    term: &fsl_semantics::check::MemberTerm,
    field_name: &str,
) -> Option<&'g fsl_semantics::value::Member> {
    let is_field_read = |found: &fsl_semantics::check::ApplicationTerm| {
        found.operator != fsl_semantics::check::Operator::Reaches
            && matches!(
                found.operation.member(),
                Some(fsl_semantics::value::Member::Field { name, .. }) if name.as_str() == field_name
            )
    };
    find_application(graph, term.leaves(), &is_field_read)?
        .operation
        .member()
}

/// `key`'s wire `node_id` object: the structural `{package, path, ordinal}` form.
fn wire_node_id(key: impl std::borrow::Borrow<NodeKey>) -> serde_json::Value {
    fsl_foundation::node_wire::node_key_to_json(&key.borrow().clone()).expect("a node id encodes")
}

/// Every occurrence of `key` as a `(role, ordinal)` pair (`claim`, `anchor`,
/// `generated`), sorted, read from `CheckedGraph::occurrences` (ADR-013
/// O-07): the in-process record `check` built. Not filtered by role, so a
/// stray occurrence in an unexpected role fails the comparison.
fn occurrences_of(graph: &fsl_semantics::CheckedGraph, key: NodeKey) -> Vec<(String, u64)> {
    let mut occurrences: Vec<(String, u64)> = graph
        .occurrences()
        .filter(|(node, _, _)| *node == key)
        .map(|(_, origin, _)| (origin.role().as_str().to_owned(), origin.ordinal()))
        .collect();
    occurrences.sort_unstable();
    occurrences
}

/// The expected [`occurrences_of`] list for a node whose occurrences are
/// all in `role`, at `ordinals`.
fn occurrences_in(role: &str, ordinals: &[u64]) -> Vec<(String, u64)> {
    ordinals
        .iter()
        .map(|ordinal| (role.to_owned(), *ordinal))
        .collect()
}

/// `values` sorted by their JSON text, for order-insensitive comparison.
fn sorted_json(mut values: Vec<serde_json::Value>) -> Vec<serde_json::Value> {
    values.sort_by_key(ToString::to_string);
    values
}

/// `key`'s own `dependencies` array, read from `compiled`'s emitted wire
/// bytes (the only place FR-105-AC-2's `dependencies` rule is observable --
/// `BodyNames`/`Candidate::of` in `fsl-package`'s generic emitter compute
/// them at emission time, never as an in-process `CheckedGraph` API).
fn emitted_dependencies_of(compiled: &ComposedUnit, key: NodeKey) -> Vec<serde_json::Value> {
    let mut wire: serde_json::Value =
        serde_json::from_slice(compiled.emitted.bytes()).expect("emitted bytes are JSON");
    fsl_semantics::check::wire_id::resolve_operand_slots(&mut wire)
        .expect("every operand slot names a row entry");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic_graph.nodes is an array");
    let wire_graph = crate::WireGraph::of_package_value(&wire).expect("the emitted graph");
    let at = wire_graph
        .index_of(&key)
        .unwrap_or_else(|| panic!("node {key:?} is in the emitted wire"));
    nodes[at as usize]["dependencies"]
        .as_array()
        .expect("dependencies is an array")
        .iter()
        .map(|dependency| {
            wire_node_id(
                wire_graph
                    .key_of_value(dependency)
                    .expect("a dependency resolves in the emitted graph"),
            )
        })
        .collect()
}

/// `clause`'s parameter aggregate (its first `filament.op.state.clause`
/// argument), each member resolved to its `value`/`parameter` node's key
/// and bound name, in aggregate order.
fn clause_parameters(
    graph: &fsl_semantics::CheckedGraph,
    clause: &fsl_semantics::check::SemanticNode,
) -> Vec<(NodeKey, String)> {
    let fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm {
        arguments,
        ..
    }) = clause.body()
    else {
        panic!("state_clause body must be an application");
    };
    let Some(fsl_semantics::check::MemberTerm::Group(parameters)) = arguments.first() else {
        panic!("state_clause's first argument is the parameter aggregate: {arguments:?}");
    };
    parameters
        .members
        .iter()
        .map(|member| {
            let fsl_semantics::check::GroupMember::Leaf(
                fsl_semantics::check::LeafTerm::Reference { target },
            ) = member
            else {
                panic!("each parameter aggregate member is a reference, got {member:?}");
            };
            let node = graph
                .semantic_graph()
                .node(crate::adm(target))
                .expect("the parameter node is in the graph");
            assert_eq!(
                (node.node_tag(), node.semantic_form()),
                (fsl_semantics::check::NodeTag::Value, "parameter"),
                "each parameter aggregate member names a value/parameter node"
            );
            let fsl_semantics::check::BodyTerm::Aggregate(fsl_semantics::check::AggregateTerm {
                members: bindings,
                ..
            }) = node.body()
            else {
                panic!("a parameter node's body is an aggregate");
            };
            let name = bindings
                .iter()
                .find_map(|binding| match binding {
                    fsl_semantics::check::MemberTerm::Binding(fsl_semantics::check::Binding {
                        name,
                        value:
                            fsl_semantics::check::BindingValue::Leaf(
                                fsl_semantics::check::LeafTerm::Literal {
                                    value: fsl_semantics::check::LiteralValue::Text(text),
                                    ..
                                },
                            ),
                        binder: _,
                    }) if name == "name" => Some(text.clone()),
                    _ => None,
                })
                .expect("a parameter node binds its name as a text literal");
            (crate::adm(target), name)
        })
        .collect()
}

/// `clause`'s condition argument's own reference target: the root
/// `expression` node of its lowered condition.
fn clause_condition_node(clause: &fsl_semantics::check::SemanticNode) -> NodeKey {
    let fsl_semantics::check::MemberTerm::Leaf(fsl_semantics::check::LeafTerm::Reference {
        target,
    }) = state_clause_condition(clause)
    else {
        panic!("a state_clause's condition argument references its expression node");
    };
    crate::adm(target)
}

/// TC-462 (FR-105-AC-2): each `state`/`state_clause`, `state`/
/// `operation_anchor` and condition field-read node's own emitted
/// `dependencies`, beyond the frame's own (which
/// `s4_emitted_frame_node_lists_configversion_in_dependencies` covers).
/// FR-093's rule is direct: a node depends on what its own body references
/// (plus each application member's declaration), not transitively.
///
/// - `VersionUnchanged` (a postcondition of `attemptUpdate`, which returns
///   `Boolean`): its parameter aggregate is `self` then `result`, and its
///   dependencies are exactly those two parameter nodes, the
///   `operation_anchor` and its condition's expression node.
/// - `ParentOrder`/`NoCycle` (invariants): parameter aggregate `self`
///   alone; dependencies exactly `self`, ConfigVersion (the invariant's
///   anchor) and the condition's expression node.
/// - The `operation_anchor`: exactly ConfigVersion (`context`) and the frame
///   -- its `operation` binding is a text literal, which contributes none.
/// - The `versionNumber` field read under `VersionUnchanged`'s condition
///   depends on ConfigVersion through its `field` member's declaration.
#[trace("TC-462", "FR-105-AC-2")]
#[test]
fn s4_state_clause_and_anchor_dependencies_beyond_the_frame() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let config_version_node = config_version_node_key(graph);
    let anchor_key = single_state_node_key(graph, "operation_anchor");
    let frame_key = single_state_node_key(graph, "frame");

    let version_unchanged = named_clause_node(graph, "VersionUnchanged");
    let parameters = clause_parameters(graph, version_unchanged);
    let names: Vec<&str> = parameters.iter().map(|(_, name)| name.as_str()).collect();
    assert_eq!(names, ["self", "result"], "self, then result");
    let mut expected: Vec<serde_json::Value> = parameters
        .iter()
        .map(|(key, _)| wire_node_id(key))
        .collect();
    expected.push(wire_node_id(&anchor_key));
    expected.push(wire_node_id(clause_condition_node(version_unchanged)));
    assert_eq!(
        sorted_json(emitted_dependencies_of(&compiled, version_unchanged.key())),
        sorted_json(expected),
        "VersionUnchanged depends on exactly self, result, the anchor and its condition"
    );

    for name in ["ParentOrder", "NoCycle"] {
        let invariant = named_clause_node(graph, name);
        let parameters = clause_parameters(graph, invariant);
        let [(self_key, self_name)] = parameters.as_slice() else {
            panic!("{name}'s parameter aggregate is self alone, got {parameters:?}");
        };
        assert_eq!(self_name, "self");
        assert_eq!(
            sorted_json(emitted_dependencies_of(&compiled, invariant.key())),
            sorted_json(vec![
                wire_node_id(self_key),
                wire_node_id(&config_version_node),
                wire_node_id(clause_condition_node(invariant)),
            ]),
            "{name} depends on exactly self, ConfigVersion (its anchor) and its condition"
        );
    }

    assert_eq!(
        sorted_json(emitted_dependencies_of(&compiled, anchor_key)),
        sorted_json(vec![
            wire_node_id(&config_version_node),
            wire_node_id(frame_key)
        ]),
        "the operation_anchor's own dependencies are exactly its two reference bindings: \
         ConfigVersion (context) and the frame"
    );

    let version_number_member = fsl_semantics::value::Member::Field {
        declaration: config_version_node.clone(),
        name: filament_exact::Identifier::new("versionNumber").expect("valid identifier"),
        explicit_deref: Some(false),
        population: None,
    };
    let field_read = graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::Expression
                && matches!(
                    node.body(),
                    fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm { operation, .. })
                        if operation.member() == Some(&version_number_member)
                )
        })
        .expect("a versionNumber field-read expression node");
    let fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm {
        arguments,
        ..
    }) = field_read.body()
    else {
        unreachable!("the find above matched an application body");
    };
    let [fsl_semantics::check::MemberTerm::Leaf(fsl_semantics::check::LeafTerm::Reference {
        target: receiver,
    })] = arguments.as_slice()
    else {
        panic!("the field read has one argument, a reference to its receiver, got {arguments:?}");
    };
    assert_eq!(
        graph
            .semantic_graph()
            .node(crate::adm(receiver))
            .map(fsl_semantics::check::SemanticNode::node_tag),
        Some(fsl_semantics::check::NodeTag::Expression),
        "the field read's receiver is the `deref(self)` expression node"
    );
    assert_eq!(
        sorted_json(emitted_dependencies_of(&compiled, field_read.key())),
        sorted_json(vec![
            wire_node_id(&config_version_node),
            wire_node_id(crate::adm(receiver)),
        ]),
        "the versionNumber field read depends on exactly ConfigVersion (its member's \
         declaration) and its receiver expression node"
    );
}

/// TC-462 (FR-105-AC-2): `state_clause` occurrences are `claim` kind
/// (ordinal 0, since `ParentOrder`, `NoCycle` and `VersionUnchanged` are
/// each declared once); the `operation_anchor` has one `anchor` occurrence;
/// the `frame` has one `generated` occurrence -- the Outputs table's
/// occurrence column for all three node kinds, read from `CheckedGraph::
/// occurrences` (ADR-013 O-07), the in-process record `check` itself built,
/// not re-derived from the emission path under test.
#[trace("TC-462", "FR-105-AC-2")]
#[test]
fn s4_state_clause_anchor_and_frame_occurrences_match_the_outputs_table() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let anchor_key = single_state_node_key(graph, "operation_anchor");
    let frame_key = single_state_node_key(graph, "frame");

    for (node, kind) in state_clause_nodes(graph) {
        assert_eq!(
            occurrences_of(graph, node.key()),
            occurrences_in("claim", &[0]),
            "{kind}'s state_clause node has exactly one occurrence, a claim at ordinal 0, \
             since it is declared exactly once"
        );
    }
    assert_eq!(
        occurrences_of(graph, anchor_key),
        occurrences_in("anchor", &[0]),
        "the operation_anchor has exactly one occurrence, an anchor: one clause \
         (VersionUnchanged) names attemptUpdate"
    );
    assert_eq!(
        occurrences_of(graph, frame_key),
        occurrences_in("generated", &[0]),
        "the frame has exactly one occurrence, generated: one named operation (attemptUpdate)"
    );
}

/// TC-462 (FR-105-AC-2): a `state_clause` node's own `semantic_type` is the
/// `Boolean` scalar type node -- the Outputs table's `state_clause` row,
/// untested before this (only the frame's `semantic_type` was covered).
#[trace("TC-462", "FR-105-AC-2")]
#[test]
fn s4_state_clause_semantic_type_is_the_boolean_scalar_type_node() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let boolean = boolean_scalar_type_node_key(graph);

    for (node, kind) in state_clause_nodes(graph) {
        assert_eq!(
            node.semantic_type(),
            Some(boolean.clone()),
            "{kind}'s state_clause node's own semantic_type is the Boolean scalar type node"
        );
    }
}

/// TC-462 (FR-105-AC-2): `VersionUnchanged`'s condition
/// (`self.versionNumber = pre(self.versionNumber)`) holds a
/// `filament.op.state.pre` application over the field read of
/// `versionNumber`: `pre`'s single argument is `deref(self).versionNumber`,
/// whose member is `{kind: "field", declaration: <ConfigVersion node>,
/// name: "versionNumber"}` (FR-105's condition-lowering rule, FR-093).
#[trace("TC-462", "FR-105-AC-2")]
#[test]
fn s4_version_unchanged_condition_holds_a_pre_application_over_the_versionnumber_field_read() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let config_version_node = config_version_node_key(graph);

    let version_unchanged = named_clause_node(graph, "VersionUnchanged");
    let condition = state_clause_condition(version_unchanged);

    let pre_application =
        find_application_by_operator(graph, condition, fsl_semantics::check::Operator::Pre)
            .unwrap_or_else(|| {
                panic!("condition holds a filament.op.state.pre application: {condition:?}")
            });
    let fsl_semantics::check::ApplicationTerm {
        operation,
        arguments,
        ..
    } = pre_application;
    assert_eq!(operation.identity(), "filament.op.state.pre");
    let [pre_operand] = arguments.as_slice() else {
        panic!("filament.op.state.pre takes exactly one argument, got {arguments:?}");
    };

    let Some(fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm {
        operation: field_read_operation,
        ..
    })) = pre_operand
        .leaves()
        .first()
        .and_then(|leaf| resolve_expression(graph, leaf))
    else {
        panic!("pre's own operand is the versionNumber field read, got {pre_operand:?}");
    };
    assert_eq!(
        field_read_operation.member(),
        Some(&fsl_semantics::value::Member::Field {
            declaration: config_version_node,
            name: filament_exact::Identifier::new("versionNumber").expect("valid identifier"),
            explicit_deref: Some(false),
            population: None,
        }),
        "pre's own operand is deref(self).versionNumber"
    );
}

/// TC-462 (FR-105-AC-2): `NoCycle`'s condition (`not reaches(self, self,
/// parent)`) holds a `filament.op.model.reaches_field` application whose
/// member is `{kind: "field", declaration: <ConfigVersion node>, name:
/// "parent"}` -- FR-105's `reaches(a, b, edge)` lowering rule.
#[trace("TC-462", "FR-105-AC-2")]
#[test]
fn s4_no_cycle_condition_holds_a_reaches_field_application_naming_parent() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let config_version_node = config_version_node_key(graph);

    let condition = state_clause_condition(named_clause_node(graph, "NoCycle"));
    let fsl_semantics::check::ApplicationTerm { operation, .. } =
        find_application_by_operator(graph, condition, fsl_semantics::check::Operator::Reaches)
            .unwrap_or_else(|| panic!("NoCycle's condition holds a reaches application"));
    assert_eq!(operation.identity(), "filament.op.model.reaches_field");
    assert_eq!(
        operation.member(),
        Some(&fsl_semantics::value::Member::Field {
            declaration: config_version_node,
            name: filament_exact::Identifier::new("parent").expect("valid identifier"),
            explicit_deref: None,
            population: None,
        }),
        "reaches(self, self, parent)'s member names ConfigVersion's own parent field"
    );
}

/// TC-462 (FR-105-AC-2): `ParentOrder`'s bare `self.parent` model-object
/// read and `NoCycle`'s `reaches_field` member name the same declared field,
/// while preserving their different read forms (`Some(false)` and `None`).
#[trace("TC-462", "FR-105-AC-2")]
#[test]
fn s4_parent_order_self_parent_read_shares_no_cycles_member_shape() {
    let compiled = config_version_compiled();
    let graph = compiled.package.graph();
    let parent_order = named_clause_node(graph, "ParentOrder");
    let no_cycle = named_clause_node(graph, "NoCycle");

    let parent_order_member =
        find_field_read_member(graph, state_clause_condition(parent_order), "parent")
            .expect("ParentOrder's condition reads self.parent");

    let fsl_semantics::check::ApplicationTerm { operation, .. } = find_application_by_operator(
        graph,
        state_clause_condition(no_cycle),
        fsl_semantics::check::Operator::Reaches,
    )
    .expect("NoCycle holds a reaches application");
    let no_cycle_member = operation.member().expect("reaches_field carries a member");

    assert_ne!(
        parent_order_member, no_cycle_member,
        "a bare model-object read remains distinct from a record/reaches field member"
    );
    assert_eq!(
        parent_order_member,
        &fsl_semantics::value::Member::Field {
            declaration: config_version_node_key(graph),
            name: filament_exact::Identifier::new("parent").expect("valid identifier"),
            explicit_deref: Some(false),
            population: None,
        },
        "ParentOrder's source uses the bare model-object field read"
    );
    assert_eq!(
        no_cycle_member,
        &fsl_semantics::value::Member::Field {
            declaration: config_version_node_key(graph),
            name: filament_exact::Identifier::new("parent").expect("valid identifier"),
            explicit_deref: None,
            population: None,
        },
        "reaches_field names the record field without a model-object read form"
    );
}

// ---------------------------------------------------------------------------
// FR-105-AC-4 remainder: identity under source edits. Each test
// compiles an edited copy of FR-108's unit (a one-place textual edit of
// `config_version_unit_and_packages`' own text, asserted to apply exactly
// once) and compares it against the unedited compile.
// ---------------------------------------------------------------------------

/// Compile `unit` against `packages` through the whole spine (S1 to S5).
fn compile_config_version_unit(
    unit: &str,
    packages: &fsl_semantics::model::intake::PackageInput,
) -> ComposedUnit {
    compose(
        source(),
        "clause-run-config-version.native",
        unit.as_bytes(),
        packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("compile refused: {refusal:?}\n{unit}"))
}

/// `unit` with its one occurrence of `from` replaced by `to`.
fn edit_once(unit: &str, from: &str, to: &str) -> String {
    assert_eq!(
        unit.matches(from).count(),
        1,
        "the edit target {from:?} occurs exactly once in the unit"
    );
    unit.replacen(from, to, 1)
}

/// `unit` with `line` inserted as its own line directly after the clause
/// line declaring `after` (`<keyword> <after> using ...`).
fn insert_clause_after(unit: &str, after: &str, line: &str) -> String {
    let marker = format!(" {after} using ");
    let mut lines: Vec<&str> = unit.lines().collect();
    let index = lines
        .iter()
        .position(|candidate| candidate.contains(&marker))
        .unwrap_or_else(|| panic!("the unit declares {after}"));
    lines.insert(index + 1, line);
    let mut edited = lines.join("\n");
    edited.push('\n');
    edited
}

/// Every node key of `compiled`'s checked graph.
fn node_keys(compiled: &ComposedUnit) -> BTreeSet<NodeKey> {
    compiled
        .package
        .graph()
        .semantic_graph()
        .nodes()
        .map(fsl_semantics::check::SemanticNode::key)
        .collect()
}

/// `clause`'s anchor argument's reference target.
fn clause_anchor_target(clause: &fsl_semantics::check::SemanticNode) -> NodeKey {
    let fsl_semantics::check::BodyTerm::Application(fsl_semantics::check::ApplicationTerm {
        arguments,
        ..
    }) = clause.body()
    else {
        panic!("state_clause body must be an application");
    };
    let Some(fsl_semantics::check::MemberTerm::Leaf(fsl_semantics::check::LeafTerm::Reference {
        target,
    })) = arguments.get(1)
    else {
        panic!("state_clause's second argument is a reference to its anchor: {arguments:?}");
    };
    crate::adm(target)
}

/// TC-463 (FR-105-AC-4): renaming `ParentOrder` changes no node id -- the
/// declared name enters no key (FR-088) -- and the renamed clause's
/// identity is `ParentOrder`'s.
#[trace("TC-463", "FR-105-AC-4", "FR-003-AC-9")]
#[test]
fn s4_renaming_parent_order_changes_no_node_id() {
    let (unit, packages) = config_version_unit_and_packages();
    let base = compile_config_version_unit(&unit, &packages);
    let renamed_unit = edit_once(
        &unit,
        "invariant ParentOrder using",
        "invariant Ordered using",
    );
    let renamed = compile_config_version_unit(&renamed_unit, &packages);

    assert_eq!(
        node_keys(&base),
        node_keys(&renamed),
        "renaming a clause changes no node id"
    );
    assert!(renamed
        .package
        .graph()
        .state_clause("ParentOrder")
        .is_none());
    assert_eq!(
        renamed
            .package
            .graph()
            .state_clause("Ordered")
            .expect("the renamed clause is checked")
            .identity(),
        base.package
            .graph()
            .state_clause("ParentOrder")
            .expect("ParentOrder is checked")
            .identity(),
    );
}

/// TC-463 (FR-105-AC-4, FR-104-AC-6): adding `ParentOrder2` with
/// `ParentOrder`'s body adds no node and a second `claim` occurrence
/// (ordinal 1) to `ParentOrder`'s node.
#[trace("TC-463", "FR-105-AC-4", "FR-003-AC-9")]
#[test]
fn s4_parent_order2_with_parent_orders_body_adds_no_node_and_a_second_claim() {
    let (unit, packages) = config_version_unit_and_packages();
    let base = compile_config_version_unit(&unit, &packages);
    let parent_order_line = unit
        .lines()
        .find(|line| line.contains(" ParentOrder using "))
        .expect("the unit declares ParentOrder");
    let duplicate = parent_order_line.replacen(" ParentOrder using ", " ParentOrder2 using ", 1);
    let edited = compile_config_version_unit(
        &insert_clause_after(&unit, "ParentOrder", &duplicate),
        &packages,
    );
    let graph = edited.package.graph();
    let parent_order = graph
        .state_clause("ParentOrder")
        .expect("ParentOrder is checked")
        .identity();

    assert_eq!(
        node_keys(&base),
        node_keys(&edited),
        "a second declaration of the same clause adds no node"
    );
    assert_eq!(
        graph
            .state_clause("ParentOrder2")
            .expect("ParentOrder2 is checked")
            .identity(),
        parent_order,
        "ParentOrder2 checks to ParentOrder's node"
    );
    assert_eq!(
        occurrences_of(base.package.graph(), parent_order.clone()),
        occurrences_in("claim", &[0])
    );
    assert_eq!(
        occurrences_of(graph, parent_order),
        occurrences_in("claim", &[0, 1]),
        "ParentOrder's node gains a second claim occurrence, ordinal 1"
    );
}

/// TC-463 (FR-105-AC-4): adding a second `post` clause on `attemptUpdate`
/// adds one `state_clause` node and no second anchor or frame: the new
/// clause anchors at the existing `operation_anchor`, which gains a second
/// `anchor` occurrence.
#[trace("TC-463", "FR-105-AC-4", "FR-003-AC-9")]
#[test]
fn s4_a_second_post_on_attempt_update_adds_one_clause_node_and_no_anchor_or_frame() {
    let (unit, packages) = config_version_unit_and_packages();
    let base = compile_config_version_unit(&unit, &packages);
    let edited = compile_config_version_unit(
        &insert_clause_after(
            &unit,
            "VersionUnchanged",
            "post NeverDecreases using v on Config::ConfigVersion::attemptUpdate { \
             pre(self.versionNumber) <= self.versionNumber }",
        ),
        &packages,
    );
    let base_graph = base.package.graph();
    let graph = edited.package.graph();

    assert_eq!(state_clause_nodes(base_graph).len(), 3);
    assert_eq!(
        state_clause_nodes(graph).len(),
        4,
        "one more state_clause node"
    );
    let anchor = single_state_node_key(graph, "operation_anchor");
    assert_eq!(
        anchor,
        single_state_node_key(base_graph, "operation_anchor"),
        "the same single operation_anchor"
    );
    assert_eq!(
        single_state_node_key(graph, "frame"),
        single_state_node_key(base_graph, "frame"),
        "the same single frame"
    );
    for name in ["VersionUnchanged", "NeverDecreases"] {
        assert_eq!(
            clause_anchor_target(named_clause_node(graph, name)),
            anchor,
            "{name} anchors at the shared operation_anchor"
        );
    }
    assert_eq!(
        occurrences_of(graph, anchor),
        occurrences_in("anchor", &[0, 1]),
        "one anchor occurrence per clause naming attemptUpdate"
    );
}

/// [`config_version_domain_document`] plus `Sub`, an object type whose
/// `supertypes` is `[ConfigVersion]` and which declares no field or
/// operation of its own, so `Config::Sub::attemptUpdate` is ConfigVersion's
/// inherited operation.
fn config_version_domain_document_with_sub() -> Vec<u8> {
    let config_version = config_version_type();
    let sub = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub");
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document()).expect("the document is JSON");
    envelope["types"]
        .as_array_mut()
        .expect("types is an array")
        .push(json!({
            "identity": sub,
            "displayName": sub,
            "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "object_type"},
            "roles": [],
            "origin": {
                "generated": {
                    "generatorIdentity": sub,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [sub],
                }
            },
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "supertypes": [config_version],
            "fields": [],
            "operations": [],
        }));
    envelope.to_string().into_bytes()
}

/// [`config_version_domain_document_with_sub`] plus `Other`, an object type
/// declaring its own `attemptUpdate`, with `Sub`'s `supertypes` set to
/// `[ConfigVersion, Other]`: two supertypes expose the name and neither is
/// more derived, so `Config::Sub::attemptUpdate` is ambiguous.
fn config_version_domain_document_with_diamond() -> Vec<u8> {
    let config_version = config_version_type();
    let sub = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub");
    let other = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Other");
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document_with_sub())
            .expect("the document is JSON");
    let types = envelope["types"].as_array_mut().expect("types is an array");
    let mut operation = types
        .iter()
        .find(|declared| declared["identity"] == json!(config_version))
        .expect("ConfigVersion is declared")["operations"][0]
        .clone();
    operation["identity"] = json!(format!("{other}/attemptUpdate"));
    operation["frame"] = json!({"modifies": [], "creates": [], "deletes": []});
    let mut other_type = types
        .iter()
        .find(|declared| declared["identity"] == json!(sub))
        .expect("Sub is declared")
        .clone();
    other_type["identity"] = json!(other);
    other_type["displayName"] = json!(other);
    other_type["origin"]["generated"]["generatorIdentity"] = json!(other);
    other_type["origin"]["generated"]["inputIdentities"] = json!([other]);
    other_type["supertypes"] = json!([]);
    other_type["operations"] = json!([operation]);
    for declared in types.iter_mut() {
        if declared["identity"] == json!(sub) {
            declared["supertypes"] = json!([config_version, other]);
        }
    }
    types.push(other_type);
    envelope.to_string().into_bytes()
}

/// TC-463 (FR-105-AC-4): over a package where `Sub` specializes
/// `ConfigVersion`, `pre A ... on Config::ConfigVersion::attemptUpdate` and
/// `pre B ... on Config::Sub::attemptUpdate` share one `operation_anchor`,
/// whose context is ConfigVersion (the declaring type), never `Sub`.
#[trace("TC-463", "FR-105-AC-4", "FR-003-AC-9")]
#[test]
fn s4_pre_clauses_via_config_version_and_sub_share_one_anchor_at_config_version() {
    let (unit, packages) =
        config_version_unit_and_packages_for(config_version_domain_document_with_sub());
    let unit = insert_clause_after(
        &unit,
        "VersionUnchanged",
        "pre A using v on Config::ConfigVersion::attemptUpdate { not reaches(self, self, parent) }\n\
         pre B using v on Config::Sub::attemptUpdate { self.versionNumber = self.versionNumber }",
    );
    let compiled = compile_config_version_unit(&unit, &packages);
    let graph = compiled.package.graph();
    let anchor = single_state_node_key(graph, "operation_anchor");
    let a = named_clause_node(graph, "A");
    let b = named_clause_node(graph, "B");

    assert_ne!(a.key(), b.key(), "A and B have distinct bodies");
    assert_eq!(clause_anchor_target(a), anchor);
    assert_eq!(
        clause_anchor_target(b),
        anchor,
        "B, named through Sub, anchors at the same operation_anchor as A"
    );
    let anchor_node = graph
        .semantic_graph()
        .node(anchor.clone())
        .expect("the anchor node is in the graph");
    let fsl_semantics::check::BodyTerm::Aggregate(fsl_semantics::check::AggregateTerm {
        members,
        ..
    }) = anchor_node.body()
    else {
        panic!("operation_anchor body must be an aggregate");
    };
    let Some(fsl_semantics::check::MemberTerm::Binding(fsl_semantics::check::Binding {
        name,
        value,
        binder: _,
    })) = members.first()
    else {
        panic!("operation_anchor's first member is the context binding: {members:?}");
    };
    assert_eq!(name, "context");
    let config_version_node = config_version_node_key(graph);
    let fsl_semantics::check::BindingValue::Leaf(fsl_semantics::check::LeafTerm::Reference {
        target: context,
    }) = value
    else {
        panic!("the context binding's value is a reference, got {value:?}");
    };
    assert_eq!(
        crate::adm(context),
        config_version_node,
        "the shared anchor's context is ConfigVersion, the operation's declaring type"
    );
    assert_eq!(anchor_node.semantic_type(), Some(config_version_node));
    assert_eq!(
        occurrences_of(graph, anchor),
        occurrences_in("anchor", &[0, 1, 2]),
        "one anchor occurrence per clause naming attemptUpdate: VersionUnchanged, A and B"
    );
}

/// TC-463 step 1 (FR-105-AC-3): the emitted package reads back through
/// FSL's I2 reader (`read_import_view`), including its frame step, with its
/// `ParentOrder`'s
/// cycle-safety predicate lowers to a `filament.op.model.reaches_field`
/// application, so the read also checks that application's reference edge.
#[trace("TC-463", "FR-105-AC-3")]
#[test]
fn s4_state_package_reads_back_through_i2() {
    let (_, packages) = config_version_unit_and_packages();
    let first = config_version_compiled();

    let emission = fsl_package::emit_checked(&first.package, EmitLimits::fixture())
        .unwrap_or_else(|refusal| panic!("emission refused: {refusal:?}"));
    let library = LibraryName::new("fixture".to_owned()).unwrap();
    let mut admitted = fsl_package::AdmittedPackages::default();
    let view = fsl_package::read_import_view(
        &first.package,
        &emission,
        library,
        &packages,
        &mut admitted,
        fsl_package::V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .unwrap_or_else(|refusal| panic!("I2 read refused: {refusal:?}"));
    let _ = view;
}

/// FR-147-AC-16 (TC-552 step 16): a dependency whose own protocol check
/// refuses prevents the importing unit from reaching S3.
#[trace("TC-552", "FR-147-AC-16", "FR-503-AC-4", "TC-1298")]
#[test]
fn a_refused_dependency_protocol_precedes_the_importing_units_s3_check() {
    let document = domain_document();
    let packages = fsl_semantics::model::intake::package_input([document.as_slice()])
        .expect("the dependency domain package is admitted");
    let dependency = SuppliedLibrary {
        identity: "test/protocol-dependency".to_owned(),
        source: fsl_foundation::SourceIdentity::new("agent-ix", "test:protocol-dependency"),
        path: "dependency.native".to_owned(),
        bytes: format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile p = \"filament.protocol.finite-global/v1\";\n\
             model M = {PACKAGE_IDENTITY:?};\n\
             protocol Twice using p over (input: M::Node) on origin {{\n\
             role w on M::NoSuchType;\n\
             run sequence Main {{ }}\n\
             finish Done as (d: Boolean) {{ true }};\n\
             }}\n"
        )
        .into_bytes(),
    };
    let dependency_source = fsl_foundation::source::provenance::RawSourceRef::new(
        "agent-ix",
        "test:protocol-dependency",
    )
    .expect("valid dependency source reference");
    let importer_source =
        fsl_foundation::source::provenance::RawSourceRef::new("agent-ix", "test:importer")
            .expect("valid importer source reference");
    let dependencies = DependencyInput::new(vec![dependency]).expect("one dependency is supplied");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         import \"test/protocol-dependency\" as lib;\n\
         model Spec = {PACKAGE_IDENTITY:?};\n\
         refinement CasTwice using inf abstract Spec::Twice concrete Spec {{}}\n"
    );
    let refusal = compose(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:importer"),
        "importer.native",
        unit.as_bytes(),
        &packages,
        &dependencies,
        SpineLimits::default(),
    )
    .expect_err("dependency compilation refuses before the importer is checked");
    let CompileRefusal::Dependency { path, refusal } = *refusal else {
        panic!("the library refusal is wrapped as a dependency: {refusal:?}");
    };
    assert_eq!(
        path.iter().map(|name| name.as_str()).collect::<Vec<_>>(),
        ["test/protocol-dependency"]
    );
    assert!(
        matches!(refusal.as_ref(), CompileRefusal::Check { .. }),
        "{refusal:?}"
    );
    let locus = refusal
        .region()
        .expect("the protocol check refusal names its declaration");
    assert_eq!(locus.source(), &dependency_source);
    assert_ne!(locus.source(), &importer_source);
}

mod accounting_boundaries;
mod call_site;
mod call_site_owners;
mod clause_paths;
mod clause_set;
mod consequent_events;
mod execute_clause;
mod frame;
mod frame_occurrence_region;
mod frame_replay;
mod invocation_parameters;
mod item_cause;
mod layers;
mod link_replay;
mod malformed_trace;
mod model_gate;
mod observation_limits;
mod one_source;
mod operation_contract_run;
mod ordered_end_positions;
mod postcondition_range;
mod pre_call_invocation;
mod protocol_premises;
pub(super) mod receiver_frames;
mod refinement;
mod run_identity;
mod state_clause_replay;
mod temporal;
mod witness;
mod witness_member;

/// FR-286-AC-7 (TC-792): a Reference completion is never a clause truth. The
/// `/2` result writer reports an internal failure with no truth and no
/// completed outcome for a clause that completes a Reference.
#[trace("TC-792", "FR-286-AC-7")]
#[test]
fn tc_792_a_reference_completion_is_not_a_clause_truth() {
    let (request, _) = no_cycle_request(&[("a", Some("b")), ("b", None)]);
    let mut report = run_clause(request).expect("the fixture compiles");
    report.basis = crate::proof_result::SettlementBasis::Unavailable;
    report.disposition = ClauseDisposition::Evaluate(super::CallOutcome::Completed(
        super::CallValue::Reference(filament_exact::ObjectReference::new(
            crate::spine::fixture_ids::universe(1),
            crate::spine::fixture_ids::effective(2),
            filament_exact::ObjectId::new("o").unwrap(),
        )),
    ));
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::InternalFailure
    );
    assert_eq!(report.disposition.truth(), None);

    let bytes = crate::spine::write_clause_run_result(&report).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let disposition = &value["disposition"];
    assert_eq!(disposition["category"], "internal-failure");
    assert_eq!(
        disposition["internal_fault"]["invariant"],
        "clause-completes-reference"
    );
    assert!(disposition
        .get("truth")
        .is_none_or(serde_json::Value::is_null));
    assert!(disposition.get("outcome").is_none());
}

/// FSpec FR-154 "Unit bounds": a function claim's composite argument that
/// violates a bound refuses before the call; the bound itself evaluates.
#[test]
#[trace("TC-1702", "FR-650-AC-24")]
fn a_function_claim_argument_beyond_its_unit_bound_refuses() {
    let evaluate = |magnitude: &str| {
        let model = crate::spine::bounded_record_fixture(
            "function span using v(r: M::Span): Boolean pure { true }",
        );
        let label = DocumentRef {
            authority: "test".to_owned(),
            identity: "snap".to_owned(),
        };
        let bytes = json!({
            "format": "filament.state.snapshot/v1",
            "identity": document_identity_json(&label),
            "observation": "current",
            "anchor": {"kind": "initialization", "name": "init"},
            "model": {"identity": "acme/orders"},
            "populations": [],
        })
        .to_string()
        .into_bytes();
        let mut request = request(ClauseRunSelection::Function {
            name: "span".to_owned(),
            arguments: vec![ClauseArgument {
                parameter: "r".to_owned(),
                value: ClauseArgumentValue::Form(json!({"record": {
                    "type": "ix://acme/orders/Span",
                    "fields": {"d": {"kind": "quantity", "unit": "ms",
                        "magnitude": {"kind": "rational",
                            "numerator": magnitude, "denominator": "1"}}},
                }})),
            }],
            snapshot: label,
            snapshot_path: None,
        });
        request.source = ClauseRunSource::Program {
            identity: source(),
            path: "bounded.native".to_owned(),
            bytes: model.source.into_bytes(),
        };
        request.packages = model.packages;
        request.snapshots.insert(
            fsl_semantics::model::observation::document_reference(&bytes)
                .expect("a document names itself"),
            bytes,
        );
        run_clause(request)
            .expect("the fixture compiles")
            .disposition
    };
    let within = evaluate("3");
    assert!(
        matches!(
            within,
            ClauseDisposition::Evaluate(super::CallOutcome::Completed(super::CallValue::Boolean(
                true
            )))
        ),
        "{within:?}"
    );
    let beyond = evaluate("4");
    let ClauseDisposition::ArgumentRefusal(ref refusal) = beyond else {
        panic!("4 ms refuses before the call: {beyond:?}");
    };
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidRuntimeInput);
    let crate::spine::RunRefusal::Argument {
        position: 0,
        defect,
    } = refusal.as_ref()
    else {
        panic!("an argument refusal at position 0: {refusal:?}");
    };
    assert_eq!(defect.cause, "invalid-value");
    assert_eq!(defect.path, "/record/fields/d");
}
