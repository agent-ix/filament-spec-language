// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay of a typed task-product temporal counterexample against the product
//! the checker rebuilds from its own subject.

use std::any::{Any, TypeId};

use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use crate::certificate::subject::CheckedSubject;
use crate::outcome::counterexample::Spelling;
use crate::TaskProductTransition;
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;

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

impl TaskProductTraceReplayRefusal {
    /// The original failure category, including identity and resource limits.
    #[implements("FR-237-AC-16")]
    pub fn code(&self) -> fsl_foundation::Code {
        use crate::certificate::zone_certificate::TaskReplayResourceRefusal as Resource;
        use fsl_foundation::Code;
        match self {
            Self::Resources(Resource::Cancelled(_)) => Code::Cancelled,
            Self::Resources(Resource::Accounting(_)) => Code::StageLimitExceeded,
            Self::Resources(Resource::Allocation | Resource::SizeOverflow) => {
                Code::ResourceExhausted
            }
            Self::Resources(Resource::Fault(_) | Resource::CancellationHandle) => {
                Code::RuntimeInvariant
            }
            Self::Resources(Resource::Identity(error)) => {
                super::super::zone_certificate::source_key_code(error)
            }
            Self::Admission(error) => match error {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant)
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(_) => {
                    Code::RuntimeInvariant
                }
            },
            Self::StateKey(fsl_eval::simulation::model::TaskProductStateKeyRefusal::Source(
                error,
            ))
            | Self::Lowering(fsl_eval::simulation::model::TaskAutomatonRefusal::Key(error)) => {
                match error {
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => {
                        Code::ResourceExhausted
                    }
                    fsl_foundation::diagnostic::EncodingRefusal::Limit(_) => {
                        Code::StageLimitExceeded
                    }
                    fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => {
                        Code::UnknownRequiredFeature
                    }
                }
            }
            Self::Product(fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                stop,
            ))
            | Self::Lowering(fsl_eval::simulation::model::TaskAutomatonRefusal::Source(stop)) => {
                match stop {
                    fsl_eval::simulation::model::TimedStop::MaxClocks { .. } => {
                        Code::StageLimitExceeded
                    }
                    fsl_eval::simulation::model::TimedStop::Expansion(stop) => {
                        Code::from_code(stop.cause.code()).unwrap_or(Code::RuntimeInvariant)
                    }
                    fsl_eval::simulation::model::TimedStop::UnplacedElement { .. } => {
                        Code::RuntimeInvariant
                    }
                    fsl_eval::simulation::model::TimedStop::Undefined(_) => {
                        Code::UndefinedExpression
                    }
                    fsl_eval::simulation::model::TimedStop::Undecided(_) => {
                        Code::InvalidRuntimeInput
                    }
                }
            }
            Self::Claim
            | Self::Timed(_)
            | Self::Plan(_)
            | Self::Lowering(_)
            | Self::TaskKey(_)
            | Self::StateKey(_)
            | Self::TraceAlphabet { .. }
            | Self::MissingDelay { .. }
            | Self::Product(_)
            | Self::InvalidRuntimeInput { .. } => Code::InvalidRuntimeInput,
        }
    }
}

/// Replay a typed temporal trace with the caller's existing resource scope.
/// The independent task executor reconstructs every selected binding and
/// compares the recorded state keys. The producer's task plan is never read.
///
/// # Errors
/// Retains native admission, resource, binding, step and continuation refusals.
#[allow(private_bounds)]
#[implements("FR-1051-AC-4", "FR-237-AC-11", "FR-237-AC-12", "FR-940-AC-76")]
#[implements("FR-237-AC-16", "FR-249-AC-18")]
#[implements("FR-128-AC-11")]
pub fn replay_task_product_trace<T: Spelling + Clone + 'static>(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: std::num::NonZeroU64,
    counterexample: &TemporalCounterexample<T>,
    resources: &mut crate::certificate::zone_certificate::TaskReplayResources<'_>,
) -> Result<(), TaskProductTraceReplayRefusal> {
    use crate::certificate::resources::Scope;
    use TaskProductTraceReplayRefusal as Refused;
    let scope = Scope::borrow(resources).map_err(Refused::Resources)?;
    scope.work(1).map_err(Refused::Resources)?;
    if TypeId::of::<T>() != TypeId::of::<TaskProductTransition>() {
        return Err(Refused::TraceAlphabet {
            pointer: "/prefix/0/transition/type".to_owned(),
        });
    }
    // The task alphabet excludes closure-stutter records. Classify the
    // supplied alphabet before expanding any source or task state.
    if let Some(step) = counterexample.closure_stutters.first() {
        return Err(Refused::TraceAlphabet {
            pointer: format!("{}/transition/type", step.site.pointer()),
        });
    }
    let simulation = crate::certificate::subject::subject_simulation(subject);
    let admit_key = |node: &filament_exact::NodeKey| {
        let result = fsl_package_base::wire_id::admit_node_key_comparisons_with(
            node,
            1,
            &mut scope.budget(),
        );
        result.map_err(|original| {
            Refused::Resources(match original {
                fsl_package_base::wire_id::WireGraphPreparationError::Denied => scope.denied(),
                fsl_package_base::wire_id::WireGraphPreparationError::SizeOverflow => {
                    scope.stop(crate::TaskReplayResourceRefusal::SizeOverflow)
                }
                _ => scope.stop(crate::TaskReplayResourceRefusal::Allocation),
            })
        })
    };
    let tasks = simulation
        .input
        .task_sets_for_funded(
            claim,
            &mut |units| {
                for _ in 0..units {
                    scope.work(1).map_err(Refused::Resources)?;
                }
                Ok::<_, TaskProductTraceReplayRefusal>(())
            },
            &mut |node| admit_key(node),
        )?
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let mut checked_claim = None;
    for selected in tasks.claims() {
        scope.work(1).map_err(Refused::Resources)?;
        scope
            .work(
                u64::try_from(claim.origin().role().as_str().len().saturating_add(6)).map_err(
                    |_| Refused::Resources(crate::TaskReplayResourceRefusal::SizeOverflow),
                )?,
            )
            .map_err(Refused::Resources)?;
        if let Some(node) = selected.node() {
            admit_key(node)?;
        }
        admit_key(claim.node())?;
        if selected.occurrence() == claim.origin().ordinal()
            && claim.origin().role().as_str() == "claim"
            && selected.node() == Some(claim.node())
            && matches!(
                selected.claim(),
                filament_checked::model::task::ScheduleClaim::Schedulable(_)
            )
        {
            checked_claim = Some(selected);
            break;
        }
    }
    let checked_claim = checked_claim.ok_or(Refused::Claim)?;
    let mut task_set = None;
    for selected in tasks.task_sets() {
        scope.work(1).map_err(Refused::Resources)?;
        for _ in 0..selected
            .name()
            .len()
            .saturating_add(checked_claim.task_set().len())
        {
            scope.work(1).map_err(Refused::Resources)?;
        }
        if selected.name() == checked_claim.task_set() {
            task_set = Some(selected);
            break;
        }
    }
    let task_set = task_set.ok_or(Refused::Claim)?;
    let mut first = None;
    for release in tasks.releases() {
        scope.work(1).map_err(Refused::Resources)?;
        for _ in 0..release
            .task_set()
            .len()
            .saturating_add(task_set.name().len())
        {
            scope.work(1).map_err(Refused::Resources)?;
        }
        if release.task_set() != task_set.name() {
            continue;
        }
        if let Some(held) = first {
            let held: &filament_checked::model::task::CheckedRelease = held;
            for _ in 0..release
                .operation()
                .model()
                .len()
                .saturating_add(held.operation().model().len())
                .saturating_add(release.operation().key().package.len())
                .saturating_add(held.operation().key().package.len())
            {
                scope.work(1).map_err(Refused::Resources)?;
            }
            if release.operation().model() != held.operation().model()
                || release.operation().key().package != held.operation().key().package
            {
                return Err(Refused::Claim);
            }
        } else {
            first = Some(release);
        }
    }
    let first = first.ok_or(Refused::Claim)?;
    let system = fsl_eval::simulation::model::ModelSystem::new(simulation.clone())?
        .with_proof_bounds(&subject.proof_bounds)
        .with_identity_limits(scope.identity());
    let timed = fsl_eval::simulation::model::TimedSystem::in_package_with_max_clocks(
        &system,
        first.operation().model(),
        &first.operation().key().package,
        max_clocks,
    )?;
    let mut steps = Vec::new();
    let mut keys = Vec::new();
    for (index, step) in counterexample.prefix.iter().enumerate() {
        scope.work(1).map_err(Refused::Resources)?;
        let delay = step.delay.as_ref().ok_or_else(|| Refused::MissingDelay {
            pointer: format!("/prefix/{index}/delay"),
        })?;
        let transition = (&step.transition as &dyn Any)
            .downcast_ref::<TaskProductTransition>()
            .ok_or_else(|| Refused::TraceAlphabet {
                pointer: format!("/prefix/{index}/transition/type"),
            })?;
        // Charge native identity storage before cloning the supplied step.
        scope.push_task_replay_value(
            &mut steps,
            fsl_eval::simulation::model::TaskProductTraceStep {
                delay: scope.copy_rational(delay).map_err(Refused::Resources)?,
                transition: scope
                    .copy_task_transition(transition)
                    .map_err(Refused::Resources)?
                    .into(),
            },
        )?;
        scope.push_task_replay_value(&mut keys, &step.post_state)?;
    }
    if let Some(lasso) = counterexample
        .lasso
        .as_ref()
        .filter(|lasso| lasso.terminal_stutter)
    {
        let delay = lasso
            .terminal_stutter_delay
            .as_ref()
            .ok_or_else(|| Refused::MissingDelay {
                pointer: "/loop/0/delay".to_owned(),
            })?;
        scope.push_task_replay_value(
            &mut steps,
            fsl_eval::simulation::model::TaskProductTraceStep {
                delay: scope.copy_rational(delay).map_err(Refused::Resources)?,
                transition: fsl_foundation::task_transition::TaskProductTransition::TerminalStutter,
            },
        )?;
    }
    let trace = fsl_eval::simulation::model::TaskProductTrace {
        initial_state: counterexample.initial_state,
        steps,
        lasso_entry: counterexample.lasso.as_ref().map(|lasso| lasso.entry),
    };
    scope
        .replay(&timed, checked_claim, &trace, &keys)
        .map_err(|error| match error {
            Refused::Product(fsl_eval::simulation::model::TaskProductReplayRefusal::Member {
                step,
                member,
                supplied,
                recomputed,
            }) => Refused::InvalidRuntimeInput {
                pointer: match step {
                    Some(index) => match trace.lasso_entry {
                        Some(entry) if index >= entry => format!("/loop/{}{member}", index - entry),
                        _ => format!("/prefix/{index}{member}"),
                    },
                    None => member,
                },
                supplied,
                recomputed,
            },
            other => other,
        })
}
