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
