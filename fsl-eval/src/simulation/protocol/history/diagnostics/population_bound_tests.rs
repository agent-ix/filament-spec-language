// SPDX-License-Identifier: AGPL-3.0-or-later
//! Population-bound refusal through the prepared diagnostic state-clause entries.

use std::collections::BTreeMap;

use filament_exact::{
    BoundViolation, Cancel, CardinalityBound, CollectionKind, Refusal, ScalarLimits, Value,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticStop};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, ProtocolFrame};
use fsl_package::CheckedPackage;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::{ReferenceOccurrence, ReferenceOrigins};
use fsl_semantics::model::observation::{
    admit_observations, AdmittedObservations, AnchorKind, ClauseFacts, ClauseSelection,
    ClauseSelectionInput, DocumentRef, Provisions, SelectedAnchor, SelectedObject,
};
use ix_trace_rs::trace;
use serde_json::json;

use super::super::preparation_tests::with_bare;
use super::super::source_tests::{with_source, LIMITS, SESSION};
use super::super::values::NativeValues;
use super::{add_package_projection_points, prepare_source_points, Producers};
use crate::value::{
    evaluate_prepared_package_state_clause_frame_with_points_diagnostic,
    evaluate_state_clause_frame_with_points_diagnostic, PreparedDiagnosticPointOwner,
    PreparedDiagnosticPoints, ProjectedClause,
};

const CLAUSE: &str = "SkipWalk";
const POPULATION: &str = "ix://example/config-version/config_history";

fn observations(source: &CheckedPackage, models: &ModelPackageInput) -> AdmittedObservations {
    let snapshot = DocumentRef {
        authority: "test".to_owned(),
        identity: "bounded-walk".to_owned(),
    };
    let objects: Vec<_> = ["c1", "c2"]
        .into_iter()
        .map(|key| {
            json!({"key": key, "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}})
        })
        .collect();
    let bytes = serde_json::to_vec(&json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": &snapshot.authority, "identity": &snapshot.identity},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": POPULATION, "complete": true, "objects": objects}],
    }))
    .expect("serialize current snapshot");
    let snapshots = BTreeMap::from([(snapshot.clone(), bytes)]);
    let clause = source
        .checked()
        .state_clause(CLAUSE)
        .expect("checked clause");
    admit_observations(
        source.model_inputs(),
        source.checked().scope().types(),
        &ClauseFacts {
            identity: clause.identity().clone(),
            kind: clause.kind(),
            context: clause.context().clone(),
            operation: None,
            operations: Default::default(),
            named_populations: fsl_semantics::source::state_clause_named_reads(clause),
        },
        models,
        Default::default(),
        &Provisions {
            snapshots: &snapshots,
            invocations: &BTreeMap::new(),
        },
        &ClauseSelection {
            name: CLAUSE.to_owned(),
            input: ClauseSelectionInput::Current {
                snapshot,
                anchor: SelectedAnchor {
                    kind: AnchorKind::Initialization,
                    name: "start".to_owned(),
                },
                self_object: Some(SelectedObject {
                    population: PopulationKey::decode(POPULATION.to_owned()),
                    key: "c1".to_owned(),
                }),
            },
        },
        Default::default(),
    )
    .expect("observation admission permits the linked population excess")
}

fn frame(facts: &AdmittedObservations, slots: usize) -> ProtocolFrame<ReferenceOrigins> {
    let mut frame = vec![None; slots];
    frame[0] = Some(Value::Reference(facts.self_object.clone()));
    let mut reference_origins = vec![ReferenceOrigins::default(); slots];
    reference_origins[0] = ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
        population: facts
            .self_population
            .clone()
            .expect("admitted receiver population"),
        path: Vec::new(),
    }]);
    ProtocolFrame {
        frame,
        reference_origins,
        unavailable: BTreeMap::new(),
        binder_slots: BTreeMap::new(),
    }
}

#[trace("TC-3311", "FR-940-AC-86", "FR-380-AC-7")]
#[test]
fn skipped_population_walk_refuses_before_diagnostic_evaluation() {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original selected model");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "example/config-version";
bound One on M::config_history [1]
invariant SkipWalk using v on M::ConfigVersion at current {
    true or reaches(self, self, parent)
}"#;
    with_source(text, &models, |source, _| {
        let facts = observations(source, &models);
        let clause = source
            .checked()
            .state_clause(CLAUSE)
            .expect("checked clause");
        with_bare(source, &models, |bare, world, _| {
            let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
            let mut producers = Producers::new(&owner);
            let source_points =
                prepare_source_points(source.checked(), &[], &owner, &mut producers, SESSION)
                    .unwrap_or_else(|_| panic!("prepare original source points"));
            let source_result = producers
                .with_copy_inputs(|copies| {
                    owner.with_invocation_meter(|meter| {
                        meter.enable_charge_accounting();
                        let result = evaluate_state_clause_frame_with_points_diagnostic(
                            source,
                            clause,
                            &facts,
                            frame(&facts, clause.slots().max(clause.parameters().len())),
                            (meter, SESSION, IdentityLimits::default()),
                            &owner,
                            (&source_points, copies),
                        );
                        assert!(
                            meter.admitted_charges().is_empty(),
                            "source evaluation charged"
                        );
                        result
                    })
                })
                .expect("source copy admission")
                .expect("source diagnostic invocation");

            let declaration = bare
                .state_clause_declarations()
                .expect("admitted declarations")
                .into_iter()
                .find(|row| row.name == CLAUSE)
                .expect("admitted clause declaration");
            // Full wire-graph preparation has its own work grant.
            let preparation = DiagnosticBudget::new(
                1 << 30,
                ScalarLimits {
                    work_units: u64::MAX,
                    ..LIMITS
                },
                &Cancel::new(),
            );
            let projected = NativeValues::new(&preparation)
                .with_copy_inputs(|admission| {
                    preparation.with_invocation_meter(|meter| {
                        bare.project_state_clause_with(
                            &declaration.identity,
                            &declaration.name,
                            world,
                            meter,
                            admission,
                        )
                    })
                })
                .expect("package preparation admission")
                .expect("funded package projection");
            let projected = ProjectedClause {
                declaration,
                clause: projected,
            };
            let projection = projected.clause.projection();
            let mut package_points = PreparedDiagnosticPoints::prepare(
                PreparedDiagnosticPointOwner::Package(world),
                &owner,
            )
            .expect("establish package point authority");
            add_package_projection_points(&mut package_points, projection, &mut producers, SESSION)
                .unwrap_or_else(|_| panic!("prepare original package projection points"));
            let declarations = bare
                .clock_declaration_table()
                .expect("package declarations");
            let package_result = producers
                .with_copy_inputs(|copies| {
                    owner.with_invocation_meter(|meter| {
                        meter.enable_charge_accounting();
                        let result =
                            evaluate_prepared_package_state_clause_frame_with_points_diagnostic(
                                world,
                                &declarations,
                                &projected,
                                &facts,
                                frame(
                                    &facts,
                                    projection
                                        .frame_slots()
                                        .max(projected.clause.parameters().len()),
                                ),
                                (meter, SESSION, IdentityLimits::default()),
                                (&owner, &package_points, copies),
                            );
                        assert!(
                            meter.admitted_charges().is_empty(),
                            "package evaluation charged"
                        );
                        result
                    })
                })
                .expect("package copy admission")
                .expect("package diagnostic invocation");

            for (route, result) in [("source", source_result), ("package", package_result)] {
                let DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::KernelRefused(refusal),
                    location: None,
                    locus: None,
                } = result
                else {
                    panic!("{route} should stop before the skipped walk: {result:?}");
                };
                assert_eq!(
                    refusal,
                    Refusal::CardinalityOutOfBound {
                        violation: BoundViolation::AboveMaximum,
                        kind: CollectionKind::Set,
                        bound: CardinalityBound::new(0, 1).unwrap(),
                        count: 2,
                    },
                    "{route} original diagnostic stop"
                );
            }
        });
    });
}
