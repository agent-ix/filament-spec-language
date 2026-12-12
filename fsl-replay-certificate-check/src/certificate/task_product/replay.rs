// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay of a typed task-product temporal counterexample against the product
//! the checker rebuilds from its own subject.

use std::any::{Any, TypeId};

use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use crate::certificate::subject::{CheckedSubject, SubjectPackage};
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use crate::outcome::counterexample::Spelling;
use crate::TaskProductTransition;

/// Why a typed task-product counterexample could not be replayed against its
/// rebuilt product.
#[derive(Clone, Debug, thiserror::Error)]
pub enum TaskProductTraceReplayRefusal {
    /// The native claim does not select one release-backed task set in the
    /// checked source package.
    #[error("task-product replay cannot resolve the checked schedulability claim")]
    Claim,
    /// Initial subject admission refused before task execution.
    #[error("task-product replay subject admission refused: {0}")]
    Admission(#[from] fsl_semantics::model::observation::AdmissionFailure),
    /// The selected release model has no admitted timed reading.
    #[error("task-product replay timed subject refused: {0}")]
    Timed(#[from] fsl_eval::simulation::model::TimedSubjectRefusal),
    /// The checked declarations cannot form the selected task product.
    #[error("task-product replay plan refused: {0}")]
    Plan(#[from] fsl_eval::simulation::model::TaskProductPlanRefusal),
    /// Checker-owned task lowering refused before sequence execution.
    #[error("task-product replay lowering refused: {0}")]
    Lowering(fsl_eval::simulation::model::TaskAutomatonRefusal),
    /// A native finite task identity could not be represented.
    #[error("task-product replay task key refused: {0}")]
    TaskKey(crate::TaskProductKeyRefusal),
    /// Original caller accounting, cancellation or identity admission stopped.
    #[error("task-product replay resources stopped: {0}")]
    Resources(crate::TaskReplayResourceRefusal),
    /// The supplied typed counterexample uses the model transition alphabet.
    #[error("task-product replay received another trace alphabet at {pointer}")]
    TraceAlphabet {
        /// The first transition pointer.
        pointer: String,
    },
    /// A task trace step does not carry the required exact delay.
    #[error("task-product replay is missing a delay at {pointer}")]
    MissingDelay {
        /// The missing delay pointer.
        pointer: String,
    },
    /// The rebuilt product could not replay the typed transition sequence.
    #[error("task-product replay refused the transition sequence: {0}")]
    Product(#[from] fsl_eval::simulation::model::TaskProductReplayRefusal),
    /// The rebuilt product could not form a key for a replayed state.
    #[error("task-product replay could not key a replayed state: {0}")]
    StateKey(#[from] fsl_eval::simulation::model::TaskProductStateKeyRefusal),
    /// A recorded post-state differs from the state's recomputed key.
    #[error("task-product replay found a post-state mismatch at {pointer}")]
    InvalidRuntimeInput {
        /// The first differing JSON pointer.
        pointer: String,
        /// The supplied state key, in canonical hexadecimal form.
        supplied: String,
        /// The recomputed state key, in canonical hexadecimal form.
        recomputed: String,
    },
}

/// Replay a typed temporal trace against a rebuilt task product.
///
/// The transition alphabet is checked before product expansion. Every delay,
/// enabled transition, post-state key and positive-time lasso closure is then
/// checked by the product's FR-237 replay path.
#[allow(private_bounds)] // Only FR-364 subject transitions with canonical spelling are accepted.
#[implements("FR-1051-AC-4", "FR-237-AC-11", "FR-237-AC-12")]
pub fn replay_task_product_trace<T: Spelling + Clone + 'static>(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: std::num::NonZeroU64,
    counterexample: &TemporalCounterexample<T>,
) -> Result<(), TaskProductTraceReplayRefusal> {
    if TypeId::of::<T>() != TypeId::of::<TaskProductTransition>() {
        return Err(TaskProductTraceReplayRefusal::TraceAlphabet {
            pointer: "/prefix/0/transition/type".to_owned(),
        });
    }
    // The task alphabet has no `closure-stutter` step (FSpec FR-364): a
    // listed one is refused at its `/transition/type`, before the product
    // expands.
    if let Some(step) = counterexample.closure_stutters.first() {
        return Err(TaskProductTraceReplayRefusal::TraceAlphabet {
            pointer: format!("{}/transition/type", step.site.pointer()),
        });
    }
    let SubjectPackage::Source { package, .. } = subject.package else {
        return Err(TaskProductTraceReplayRefusal::Claim);
    };
    let tasks = package.checked().task_sets();
    let checked_claim = tasks
        .claims()
        .iter()
        .find(|selected| {
            fsl_semantics::source::schedule_claim_occurrence(selected).as_ref() == Some(claim)
                && matches!(
                    selected.claim(),
                    filament_checked::model::task::ScheduleClaim::Schedulable(_)
                )
        })
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let task_set = tasks
        .task_set_of(checked_claim)
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let mut releases = tasks
        .releases()
        .iter()
        .filter(|release| release.task_set() == task_set.name());
    let first = releases
        .next()
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let model = first.operation().model();
    let package_identity = &first.operation().key().package;
    if releases.any(|release| {
        release.operation().model() != model
            || &release.operation().key().package != package_identity
    }) {
        return Err(TaskProductTraceReplayRefusal::Claim);
    }
    let system = fsl_eval::simulation::model::ModelSystem::new(
        crate::certificate::subject::subject_simulation(subject),
    )?
    .with_proof_bounds(&subject.proof_bounds);
    let timed = fsl_eval::simulation::model::TimedSystem::in_package_with_max_clocks(
        &system,
        model,
        package_identity,
        max_clocks,
    )?;
    let product = fsl_eval::simulation::model::TaskProductSystem::new(timed, checked_claim.name())?;
    let mut steps = Vec::with_capacity(counterexample.prefix.len());
    for (index, step) in counterexample.prefix.iter().enumerate() {
        let Some(delay) = step.delay.clone() else {
            return Err(TaskProductTraceReplayRefusal::MissingDelay {
                pointer: format!("/prefix/{index}/delay"),
            });
        };
        let Some(transition) = (&step.transition as &dyn Any)
            .downcast_ref::<TaskProductTransition>()
            .cloned()
        else {
            return Err(TaskProductTraceReplayRefusal::TraceAlphabet {
                pointer: format!("/prefix/{index}/transition/type"),
            });
        };
        steps.push(fsl_eval::simulation::model::TaskProductTraceStep {
            delay,
            transition: transition.into(),
        });
    }
    if counterexample
        .lasso
        .as_ref()
        .is_some_and(|lasso| lasso.terminal_stutter)
    {
        let Some(delay) = counterexample
            .lasso
            .as_ref()
            .and_then(|lasso| lasso.terminal_stutter_delay.clone())
        else {
            return Err(TaskProductTraceReplayRefusal::MissingDelay {
                pointer: "/loop/0/delay".to_owned(),
            });
        };
        steps.push(fsl_eval::simulation::model::TaskProductTraceStep {
            delay,
            transition: fsl_foundation::task_transition::TaskProductTransition::TerminalStutter,
        });
    }
    let trace = fsl_eval::simulation::model::TaskProductTrace {
        initial_state: counterexample.initial_state,
        steps,
        lasso_entry: counterexample.lasso.as_ref().map(|lasso| lasso.entry),
    };
    let entry = counterexample.lasso.as_ref().map(|lasso| lasso.entry);
    // A refusal names the step on the wire: steps from the lasso entry are
    // the `loop`, the rest are the `prefix` (FSpec FR-364).
    let step_pointer = |index: usize| match entry {
        Some(entry) if index >= entry => format!("/loop/{}", index - entry),
        _ => format!("/prefix/{index}"),
    };
    let mut key_refusal = None;
    let replayed = product.replay_trace_observed(&trace, |index, state| {
        let Some(step) = counterexample.prefix.get(index) else {
            return Ok(());
        };
        match product.state_key(state) {
            Ok(bytes) => {
                let recomputed = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
                if step.post_state == recomputed {
                    return Ok(());
                }
                Err(
                    fsl_eval::simulation::model::TaskProductReplayRefusal::Member {
                        step: Some(index),
                        member: "/post_state".to_owned(),
                        supplied: step.post_state.hex(),
                        recomputed: recomputed.hex(),
                    },
                )
            }
            Err(error) => {
                key_refusal = Some(error);
                Err(fsl_eval::simulation::model::TaskProductReplayRefusal::Transition)
            }
        }
    });
    if let Some(error) = key_refusal {
        return Err(error.into());
    }
    match replayed {
        Ok(_) => Ok(()),
        Err(fsl_eval::simulation::model::TaskProductReplayRefusal::Member {
            step,
            member,
            supplied,
            recomputed,
        }) => Err(TaskProductTraceReplayRefusal::InvalidRuntimeInput {
            pointer: match step {
                Some(index) => format!("{}{member}", step_pointer(index)),
                None => member,
            },
            supplied,
            recomputed,
        }),
        Err(other) => Err(other.into()),
    }
}
