// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original initial activation and proper conditioning at a physical lock.

use super::*;
use filament_exact::{Integer, WorkScope};
use ix_trace_rs::trace;

#[trace("FR-196-AC-15", "FR-196-AC-16", "FSpec-FR-421-AC-19")]
#[test]
fn general_workload_initial_lock_preparation_preserves_activation_and_zero_value() {
    for phase in [2, 3] {
        let world = crate::timed_world::general_workload_waiting_lock_world(
            phase,
            true,
            ">= rational(1,4)",
            "<= rational(3,4)",
        );
        for name in ["Lower", "Upper"] {
            let original = world
                .package
                .graph()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name == name)
                .unwrap();
            let base = world.system();
            let cancel = Cancel::new();
            let work = WorkScope::new(base.meter_limits());
            let system = base
                .scoped_probability_worker(work.clone(), &cancel)
                .expect("one original model worker scope");
            let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
            let limits = ExactProbLimits::default();
            let document_limits =
                ProbabilityDocumentLimits::for_exact(&limits, system.meter_limits());
            let mut candidate = CandidateBudget::new(document_limits, &work, &cancel);
            let mut accounting: accounting::Capture =
                fsl_replay::outcome::accounting::AccountingRecord::new(
                    fsl_foundation::RequestIndex::new(0),
                    fsl_replay::outcome::accounting::AccountingSettlement::Result,
                );
            let grid = kernel::derive_grid(
                &timed,
                original,
                &limits,
                &cancel,
                &mut candidate.admission(),
            )
            .unwrap();
            let (parts, document) = prepare(
                &system,
                &timed,
                original,
                &grid,
                &limits,
                document_limits,
                &cancel,
                &mut candidate,
                &mut accounting,
            )
            .expect("retain the typed original preparation cause before terminal conversion");
            assert_eq!(parts.len(), 1);
            let part = &parts[0];
            assert_eq!(part.roots.len(), 1);
            let (root, value) = &part.roots[0];
            assert_eq!(*value, Rational::from_integer(Integer::from(0_u64)));
            assert_eq!(part.source.active(*root), phase == 3);
            assert!(!document.certificate.values.is_empty());
            assert!(document
                .certificate
                .values
                .iter()
                .all(|row| row.value.is_zero()));
            assert_eq!(
                document.certificate.optimization,
                match (phase, name) {
                    (2, "Lower") => fsl_replay::LongRunOptimization::WorkloadMinimum,
                    (2, "Upper") => fsl_replay::LongRunOptimization::WorkloadMaximum,
                    _ => fsl_replay::LongRunOptimization::Workload,
                }
            );
            match (phase, document.conditional) {
                (2, Some(ProbabilityConditional::Optimum { .. }))
                | (3, Some(ProbabilityConditional::Ratio { .. })) => {}
                _ => panic!("initial activation selects its original nonvacuous role"),
            }
        }
    }
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn general_source_lock_cover_mask_keeps_exact_prefix_and_document_first_stops() {
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind};
    for case in 0..4 {
        let world = crate::timed_world::general_workload_waiting_lock_world(
            2,
            true,
            ">= rational(1,4)",
            "<= rational(3,4)",
        );
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Lower")
            .unwrap();
        let base = world.system();
        let cancel = Cancel::new();
        let work = WorkScope::new(base.meter_limits());
        let system = base
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let limits = ExactProbLimits::default();
        let document_limits = ProbabilityDocumentLimits::for_exact(&limits, system.meter_limits());
        let mut candidate = CandidateBudget::new(document_limits, &work, &cancel);
        let grid = kernel::derive_grid(&timed, claim, &limits, &cancel, &mut candidate.admission())
            .unwrap();
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let reference = world.reference("c");
        let mut source = kernel::every_free_native(
            kernel::SourceSubject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: Some(&reference),
                grid: &grid,
            },
            document_limits,
            &cancel,
            candidate.admission(),
        )
        .unwrap();
        let count = source.product.states.len();
        assert!(count > 0);
        let available = u64::try_from(count).unwrap() - u64::from(case == 0);
        let fill = document_limits
            .storage_bytes
            .checked_sub(candidate.retained)
            .unwrap()
            .checked_sub(available)
            .unwrap();
        candidate.reserve(usize::try_from(fill).unwrap()).unwrap();
        let paid = candidate.retained;
        if case == 2 {
            let remaining = system
                .meter_limits()
                .work_units
                .checked_sub(work.consumed_work())
                .unwrap();
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                .unwrap();
        }
        if case == 3 {
            cancel.cancel(CancelCause::Deadline);
        }
        let edges = source.product.edges.len();
        let decisions = source.product.decided.len();
        let result = super::super::complete_source_locks(
            &mut source,
            &[vec![count]],
            &timed,
            claim,
            &grid,
            &limits,
            document_limits.storage_bytes,
            &mut candidate,
            &cancel,
        );
        match (case, result) {
            (
                0,
                Err(Failure::Document(ProbabilityDocumentError::Limit {
                    limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                    bound,
                    actual,
                })),
            ) => {
                assert_eq!(bound, document_limits.storage_bytes);
                assert_eq!(actual, paid + u64::try_from(count).unwrap());
            }
            (1, Err(Failure::Document(ProbabilityDocumentError::Malformed))) => (),
            (2, Err(Failure::Document(ProbabilityDocumentError::Accounting(record)))) => {
                assert_eq!(record.limit_kind, LimitKind::WorkUnits);
            }
            (
                3,
                Err(Failure::Document(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))),
            ) => (),
            (_, result) => {
                panic!("the cover mask preserves its original document cause: {result:?}")
            }
        }
        assert_eq!(
            candidate.retained,
            if case == 1 {
                document_limits.storage_bytes
            } else {
                paid
            }
        );
        assert_eq!(source.product.edges.len(), edges);
        assert_eq!(source.product.decided.len(), decisions);
    }
}
