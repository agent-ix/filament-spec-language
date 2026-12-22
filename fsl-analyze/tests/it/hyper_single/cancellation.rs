// SPDX-License-Identifier: AGPL-3.0-or-later
//! HP-5 cancellation through the retained graph and fairness decision.

use super::*;
use fsl_analyze::model_check::{
    check_single_existential, SingleExistentialRequest, SingleExistentialRun,
};
use fsl_engine_explicit::model_check::cancellation_probe::CancellationPoll::{Fairness, Frontier};

#[derive(Clone, Copy, Debug)]
enum At {
    Construction,
    FirstFrontier,
    FairnessAfterCompletion,
    FairnessAfterLimit,
}

const CASES: [At; 4] = [
    At::Construction,
    At::FirstFrontier,
    At::FairnessAfterCompletion,
    At::FairnessAfterLimit,
];

impl At {
    fn source(self) -> CancelCause {
        match self {
            Self::Construction | Self::FairnessAfterCompletion => CancelCause::Requested,
            Self::FirstFrontier | Self::FairnessAfterLimit => CancelCause::Deadline,
        }
    }

    fn run(self, world: &World) -> Result<SingleExistentialRun, ModelCheckRefusal> {
        let cancel = Cancel::new();
        let root = TestRoot::with_limits(crate::route::value_limits(), &cancel);
        let mut limits = unsampled();
        let target = match self {
            Self::Construction => {
                cancel.cancel(self.source());
                Frontier
            }
            Self::FirstFrontier => Frontier,
            Self::FairnessAfterCompletion => Fairness,
            Self::FairnessAfterLimit => {
                limits.limits.max_states = 2;
                Fairness
            }
        };
        let seams = world.seams();
        let request = SingleExistentialRequest {
            clause: &world.extra.clause,
            evaluator_clause: &world.extra.evaluator_clause,
            subject: world.subject(),
            letters: &seams,
            limits,
            max_depth: None,
            seed: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
        };
        let (result, _) = fsl_engine_explicit::model_check::cancellation_probe::observe(
            target,
            &cancel,
            self.source(),
            || check_single_existential(request, &mut root.exec()),
        );
        assert_eq!(cancel.cause(), Some(self.source()));
        result
    }
}

#[trace("TC-616", "FR-181-AC-16")]
#[test]
fn fairness_reuses_only_the_same_retained_cancellation() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    for at in CASES {
        let result = at.run(&world);
        if matches!(at, At::Construction) {
            assert!(
                matches!(
                    result,
                    Err(ModelCheckRefusal::Admission(failure))
                        if matches!(
                            *failure,
                            fsl_replay::AdmissionFailure::Stopped(
                                filament_exact::Stop::Cancelled { cause }
                            ) if cause == at.source()
                        )
                ),
                "{at:?} expected the admission cancellation stop"
            );
            continue;
        }
        let run = result.unwrap_or_else(|error| panic!("{at:?} {error:?}"));
        assert!(!run.phase0_started);
        let [instance] = run.instances.as_slice() else {
            panic!("expected one vault, got {run:?}");
        };
        let ExistentialOutcome::NoDecision {
            end: RunEnd::StoppedShared { cause, limit: None },
            open,
        } = &instance.outcome
        else {
            panic!("{at:?} expected shared cancellation, got {instance:?}");
        };
        assert!(
            matches!(&**cause.as_ref(), IncompleteCause::Cancelled { source } if *source == at.source())
        );
        match at {
            At::Construction => {
                assert!(open.is_empty());
                assert_eq!(instance.stats.product_states, 0);
            }
            At::FirstFrontier => {
                assert_eq!(*open, [OpenCause::NotExpanded].into());
                assert_eq!(instance.stats.product_states, 2);
                assert_eq!(instance.stats.product_edges, 0);
            }
            At::FairnessAfterCompletion => {
                assert!(open.is_empty());
                assert_eq!(instance.stats.product_states, 10);
            }
            At::FairnessAfterLimit => {
                assert_eq!(*open, [OpenCause::NotExpanded].into());
                assert_eq!(instance.stats.product_states, 2);
            }
        }
    }
}

