// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use filament_eval::{FamilyOutcome, StopAtStep};
use filament_exact::{Bounds, CancelCause, Outcome, Refusal, SemanticStop, Stop, Undefined};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::value::{CheckedPackageEvaluation, IntegerColumn, IntegerSubtotal};
use fsl_jit::evaluate_clause_with_population_columns;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::{ObservedRead, ReadLog};
use fsl_semantics::model::observation::{
    admit_observations, AdmissionFailure, AdmittedObservations, AnchorKind, ClauseFacts,
    ClauseSelection, ClauseSelectionInput, DocumentRef, ObservationLimits, Provisions,
    SelectedAnchor, SelectedObject,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::common::{fixture_bounds, fixture_storage, name, with_ctx, ROOMY};

#[path = "../../../fsl-semantics/tests/support/named_population.rs"]
mod fixture;

struct Assessment {
    package: CheckedPackage,
    model: ModelPackageInput,
}

impl Assessment {
    fn new() -> Self {
        let checked = fixture::check_with_checker(
            false,
            "",
            "bound B on M::counters [4096]\n\
             type Total = Integer;\n\
             type Narrow = Int[0, 3];\n\
             invariant TotalIs4096 using v on M::Counter at current {\n\
                 sum<Total>(o in M::counters : o.v) = 4096 }\n\
             invariant NarrowTotal using v on M::Counter at current {\n\
                 sum<Narrow>(o in M::counters : o.v) = 2 }",
            |declarations, evaluator| {
                declarations.check(CheckMode::Kernel, CheckingLimits::default(), evaluator)
            },
        )
        .expect("a real named population and its checked clauses");
        Self {
            package: CheckedPackage::link(checked.graph),
            model: checked.packages,
        }
    }

    fn admit(
        &self,
        clause_name: &str,
        rows: usize,
        missing: Option<usize>,
        complete: bool,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        let ident = fixture::ident;
        let graph = self.package.checker_record();
        let clause = graph.checked().state_clause(clause_name).unwrap();
        let objects = (0..rows)
            .map(|row| {
                let mut fields = json!({"link": {"absent": {}}});
                if missing != Some(row) {
                    fields["v"] = json!({"integer": if row % 2 == 0 { "2" } else { "0" }});
                }
                json!({"key": format!("r{row:06}"), "type": ident("Counter"), "fields": fields})
            })
            .collect::<Vec<_>>();
        let bytes = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "current"},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": fixture::PACKAGE},
            "populations": [
                {"population": ident("counters"), "complete": complete, "objects": objects},
                {"population": ident("widgets"), "complete": true, "objects": []},
                {"population": ident("watchers"), "complete": true, "objects": []},
                {"population": ident("others"), "complete": true, "objects": []}
            ]
        }))
        .unwrap();
        let snapshot = DocumentRef {
            authority: "test".to_owned(),
            identity: "current".to_owned(),
        };
        let bounds = fixture_bounds();
        let storage = fixture_storage();
        admit_observations(
            graph.checked().model_selections(),
            graph.scope().types(),
            &ClauseFacts {
                identity: clause.identity().clone(),
                kind: clause.kind(),
                context: clause.context().clone(),
                operation: None,
                operations: graph
                    .scope()
                    .operations()
                    .checked_copy(bounds, storage)
                    .unwrap(),
                named_populations: fsl_semantics::source::state_clause_named_reads(clause),
                read_members: None,
            },
            &self.model,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots: &BTreeMap::from([(snapshot.clone(), bytes)]),
                invocations: &BTreeMap::new(),
            },
            &ClauseSelection {
                name: clause_name.to_owned(),
                input: ClauseSelectionInput::Current {
                    snapshot,
                    anchor: SelectedAnchor {
                        kind: AnchorKind::Handler,
                        name: "validate".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: PopulationKey::decode(ident("counters")),
                        key: "r000000".to_owned(),
                    }),
                },
            },
            ObservationLimits::default(),
            bounds,
            storage,
        )
    }
}

fn attach_read_log(mut observations: AdmittedObservations) -> (AdmittedObservations, ReadLog) {
    let log = ReadLog::new();
    let current = observations.current.as_mut().unwrap();
    current.environment = current.environment.clone().with_read_log(log.clone());
    (observations, log)
}

fn ordered_reads(evaluation: &fsl_eval::value::ClauseEvaluation) -> Vec<String> {
    evaluation
        .reads()
        .iter()
        .map(|read| format!("{read:?}"))
        .collect()
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
fn named_object_sum_keeps_field_reads_and_native_result() {
    let assessment = Assessment::new();
    let clause = name("TotalIs4096");
    let observations = assessment.admit("TotalIs4096", 4096, None, true).unwrap();
    let (observations, reference_reads) = attach_read_log(observations);
    let bounds = crate::common::bounds(ROOMY);
    let reference = with_ctx(&bounds, None, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let (observations, column_reads) = attach_read_log(observations);
    let actual = with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_population_columns(&assessment.package, &clause, &observations, ctx)
    })
    .unwrap();
    assert_eq!(reference.completed_boolean(), Some(true));
    assert_eq!(actual.completed_boolean(), reference.completed_boolean());
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
    assert_eq!(column_reads.reads(), reference_reads.reads());
    assert_eq!(
        column_reads
            .reads()
            .iter()
            .filter(|read| matches!(read, ObservedRead::Field { .. }))
            .count(),
        4096
    );

    // The normal CPU entry remains opt-in and may have a one-worker host.
    // Supply an exact certificate directly to exercise the same host seam
    // regardless of how many workers this test environment has.
    static PROJECTIONS: AtomicUsize = AtomicUsize::new(0);
    fn record_proof<'a>(column: IntegerColumn<'a>, _: &Bounds) -> Option<IntegerSubtotal<'a>> {
        PROJECTIONS.store(column.len(), Ordering::Relaxed);
        column.subtotal(0..column.len())
    }
    let at = Some(StopAtStep {
        step: std::num::NonZeroU64::new(150).unwrap(),
        cause: CancelCause::Requested,
    });
    let reference = with_ctx(&bounds, at, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let actual = with_ctx(&bounds, at, |ctx| {
        fsl_eval::value::evaluate_clause_with_named_integer_sum(
            &assessment.package,
            &clause,
            &observations,
            ctx,
            record_proof,
        )
    })
    .unwrap();
    assert_eq!(PROJECTIONS.load(Ordering::Relaxed), 4096);
    assert!(reference.evaluation.stop.is_some());
    assert_eq!(actual.evaluation.stop, reference.evaluation.stop);
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2")]
#[test]
fn named_object_sum_preserves_admission_and_row_bounds() {
    let assessment = Assessment::new();
    let missing = assessment
        .admit("TotalIs4096", 4, Some(2), true)
        .unwrap_err();
    assert!(matches!(missing, AdmissionFailure::Refused(record)
        if record.catalog.cause() == "missing-member"));
    let incomplete = assessment.admit("TotalIs4096", 4, None, false).unwrap_err();
    assert!(matches!(incomplete, AdmissionFailure::Incomplete(record)
        if record.catalog.cause() == "incomplete-scope"));

    let bounds = crate::common::bounds(ROOMY);
    for (clause, rows, stop) in [("NarrowTotal", 4096, false), ("TotalIs4096", 4097, true)] {
        let observations = assessment.admit(clause, rows, None, true).unwrap();
        let clause = name(clause);
        let reference = with_ctx(&bounds, None, |ctx| {
            assessment
                .package
                .evaluate_clause(&clause, &observations, ctx)
        })
        .unwrap();
        let actual = with_ctx(&bounds, None, |ctx| {
            evaluate_clause_with_population_columns(
                &assessment.package,
                &clause,
                &observations,
                ctx,
            )
        })
        .unwrap();
        if stop {
            assert!(matches!(
                &reference.evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                    Refusal::CardinalityOutOfBound { .. }
                ))))
            ));
        } else {
            assert!(matches!(
                &reference.evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Undefined(Undefined::SumOutOfDomain)
                )))
            ));
        }
        assert_eq!(actual.evaluation.location, reference.evaluation.location);
        assert_eq!(actual.evaluation.stop, reference.evaluation.stop);
        assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
        assert_eq!(
            crate::common::rendered(Ok(actual.evaluation)).result,
            crate::common::rendered(Ok(reference.evaluation)).result,
        );
    }
}
