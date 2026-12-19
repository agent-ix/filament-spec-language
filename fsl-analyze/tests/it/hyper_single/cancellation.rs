// SPDX-License-Identifier: AGPL-3.0-or-later
//! HP-5 cancellation through the retained graph and fairness decision.

use super::*;
use fsl_analyze::model_check::{
    check_single_existential, SingleExistentialRequest, SingleExistentialRun,
};
use fsl_engine_explicit::model_check::cancellation_probe::CancellationPoll::{self, Fairness, Frontier};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
use std::alloc::Layout;
use std::sync::atomic::AtomicUsize;

// The caller already retained unrelated output before entering HP-5.
const PREFIX: u64 = 17;

fn stop_bytes() -> u64 {
    // Strong and weak counters followed by the aligned cause.
    let (layout, _) = Layout::new::<[AtomicUsize; 2]>()
        .extend(Layout::new::<IncompleteCause>())
        .unwrap();
    u64::try_from(layout.pad_to_align().size()).unwrap()
}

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

    fn consumed_before_cancellation(self) -> u64 {
        match self {
            Self::FairnessAfterLimit => PREFIX + stop_bytes(),
            _ => PREFIX,
        }
    }

    fn run(
        self,
        world: &World,
        owner: &mut OutputAdmission,
    ) -> (Result<SingleExistentialRun, ModelCheckRefusal>, Vec<CancellationPoll>) {
        owner
            .admit_output_materialization(usize::try_from(PREFIX).unwrap())
            .unwrap();
        let cancel = Cancel::new();
        let root = fsl_analyze::test_context::TestRoot::with_cancel(&cancel);
        let exec = root.exec();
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
        let result = fsl_engine_explicit::model_check::cancellation_probe::observe(
            target,
            &cancel,
            self.source(),
            || check_single_existential(request, owner, &cancel, &exec),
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
        let output_bytes = at.consumed_before_cancellation() + stop_bytes();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes,
        });
        let (result, polls) = at.run(&world, &mut owner);
        let run = result.unwrap_or_else(|error| panic!("{at:?} {error:?}"));
        assert_eq!(owner.output_bytes(), output_bytes, "{at:?}");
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
            matches!(cause.as_ref(), IncompleteCause::Cancelled { source } if *source == at.source())
        );
        match at {
            At::Construction => {
                assert!(polls.is_empty());
                assert!(open.is_empty());
                assert_eq!(instance.stats.product_states, 0);
            }
            At::FirstFrontier => {
                assert_eq!(polls, [Frontier, Fairness]);
                assert_eq!(*open, [OpenCause::NotExpanded].into());
                assert_eq!(instance.stats.product_states, 2);
                assert_eq!(instance.stats.product_edges, 0);
            }
            At::FairnessAfterCompletion => {
                assert_eq!(polls.last(), Some(&Fairness));
                assert!(open.is_empty());
                assert_eq!(instance.stats.product_states, 10);
            }
            At::FairnessAfterLimit => {
                assert_eq!(polls.last(), Some(&Fairness));
                assert_eq!(*open, [OpenCause::NotExpanded].into());
                assert_eq!(instance.stats.product_states, 2);
            }
        }
    }
}

#[trace("TC-616", "FR-181-AC-16")]
#[test]
fn one_byte_short_preserves_the_inline_cancellation_and_exact_denial() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    for at in CASES {
        let consumed = at.consumed_before_cancellation();
        let requested = stop_bytes();
        let limit = consumed + requested - 1;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: limit,
        });
        let (result, polls) = at.run(&world, &mut owner);
        let Err(ModelCheckRefusal::GraphStopRetention { original, failure }) = result else {
            panic!("{at:?} expected retention refusal, got {result:?}");
        };
        assert!(matches!(*original, RunEnd::Stopped {
            cause: IncompleteCause::Cancelled { source }, limit: None
        } if source == at.source()));
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit,
                consumed,
                requested
            }
        );
        assert_eq!(owner.output_bytes(), consumed);
        match at {
            At::Construction => assert!(polls.is_empty()),
            At::FirstFrontier => assert_eq!(polls, [Frontier]),
            At::FairnessAfterCompletion | At::FairnessAfterLimit => {
                assert_eq!(polls.last(), Some(&Fairness))
            }
        }
    }
}
