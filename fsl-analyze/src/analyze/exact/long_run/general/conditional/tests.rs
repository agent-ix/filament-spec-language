// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original initial activation and proper conditioning at a physical lock.

use super::*;
use crate::test_context::TestRoot;
use filament_exact::Integer;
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
            let original = crate::test_claims::claim_ref(world.package.checker_record(), name);
            let base = world.system();
            let cancel = Cancel::new();
            let root = TestRoot::with_cancel(&cancel);
            let mut exec = root.exec();
            let system = base
                .probability_worker(&mut exec)
                .expect("one original model worker scope");
            let timed = TimedSystem::for_subject(&system, &original.subject(), &exec).unwrap();
            let limits = ExactProbLimits::default();
            let document_limits = ProbabilityDocumentLimits::for_exact(&limits);
            let mut candidate = CandidateBudget::new(document_limits, &cancel);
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
                &mut candidate.admission(&exec),
            )
            .unwrap();
            let (parts, document) = prepare(
                (&system, &timed),
                original,
                &grid,
                SolveControl {
                    limits: &limits,
                    cancel: &cancel,
                },
                document_limits,
                &mut candidate,
                &mut exec,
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
    use filament_exact::CancelCause;
    for case in 0..3 {
        let world = crate::timed_world::general_workload_waiting_lock_world(
            2,
            true,
            ">= rational(1,4)",
            "<= rational(3,4)",
        );
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Lower");
        let base = world.system();
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let system = base.probability_worker(&mut exec).unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject(), &exec).unwrap();
        let limits = ExactProbLimits::default();
        let document_limits = ProbabilityDocumentLimits::for_exact(&limits);
        let mut candidate = CandidateBudget::new(document_limits, &cancel);
        let grid = kernel::derive_grid(
            &timed,
            claim,
            &limits,
            &cancel,
            &mut candidate.admission(&exec),
        )
        .unwrap();
        let instance = system
            .claim_bindings(&claim.over().unwrap().1)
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
            candidate.admission(&exec),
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
        candidate
            .reserve(&exec, usize::try_from(fill).unwrap())
            .unwrap();
        let paid = candidate.retained;
        if case == 2 {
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
            &mut exec,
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
            (
                2,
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
