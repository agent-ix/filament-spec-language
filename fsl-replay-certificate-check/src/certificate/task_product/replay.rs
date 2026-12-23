// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay of a typed task-product temporal counterexample against the product
//! the checker rebuilds from its own subject.

use std::any::{Any, TypeId};

use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use crate::certificate::exact_ops::Route as _;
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
    /// A stop of the route's execution context, or identity admission refused.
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
        use fsl_foundation::stop_record::StopCause;
        use fsl_foundation::Code;
        match self {
            Self::Resources(Resource::Stopped(record)) => match record.cause {
                StopCause::Cancelled | StopCause::Deadline => Code::Cancelled,
                StopCause::StorageLimit => Code::ResourceExhausted,
                _ => Code::StageLimitExceeded,
            },
            Self::Resources(Resource::Allocation | Resource::SizeOverflow) => {
                Code::ResourceExhausted
            }
            Self::Resources(Resource::Fault(_)) => Code::RuntimeInvariant,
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
                fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
                }
                fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                    fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).0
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
                        Code::from_code(stop.catalog_code().code())
                            .unwrap_or(Code::RuntimeInvariant)
                    }
                    fsl_eval::simulation::model::TimedStop::UnplacedElement { .. } => {
                        Code::RuntimeInvariant
                    }
                    fsl_eval::simulation::model::TimedStop::Undefined(_) => {
                        Code::UndefinedExpression
                    }
                    fsl_eval::simulation::model::TimedStop::Undecided(_)
                    | fsl_eval::simulation::model::TimedStop::PredicateReadingRefused(_) => {
                        Code::InvalidRuntimeInput
                    }
                    fsl_eval::simulation::model::TimedStop::PredicateStopped(stop) => match stop {
                        filament_exact::Stop::Cancelled { .. } => Code::Cancelled,
                        filament_exact::Stop::ValueLimit { .. } => Code::StageLimitExceeded,
                        filament_exact::Stop::Physical(_) => Code::ResourceExhausted,
                        filament_exact::Stop::Semantic(_) => Code::RuntimeInvariant,
                    },
                    fsl_eval::simulation::model::TimedStop::PredicateAllocation { .. } => {
                        Code::ResourceExhausted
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

/// A release alias need not be the name under which time was declared.
/// Resolve one checked declaration without consulting the producer's plan.
#[implements("FR-249-AC-18", "FR-237-AC-16")]
fn timed_release_model<'a>(
    declarations: impl ExactSizeIterator<Item = (&'a str, &'a str)> + Clone,
    model: &'a str,
    package: &str,
    scope: &crate::certificate::resources::Scope<'_, '_>,
) -> Result<&'a str, TaskProductTraceReplayRefusal> {
    use fsl_eval::simulation::model::TaskProductPlanRefusal::UnknownTimedOperation;
    use TaskProductTraceReplayRefusal as Refused;
    let mut selected = None;
    for (index, (alias, owner)) in declarations.clone().enumerate() {
        scope.poll().map_err(Refused::Resources)?;
        if owner == package && selected.replace((index + 1, alias)).is_some() {
            return Err(UnknownTimedOperation.into());
        }
    }
    // The alias/package lookup in TimedSystem::in_package_with_max_clocks
    // reads the matching row, or the whole table for its NoTimedModel case.
    let (rows, alias) = selected.unwrap_or((declarations.len(), model));
    for _ in declarations.take(rows) {
        scope.poll().map_err(Refused::Resources)?;
    }
    Ok(alias)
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
#[implements("FR-128-AC-11", "FR-226-AC-13")]
pub fn replay_task_product_trace<T: Spelling + Clone + 'static>(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: std::num::NonZeroU64,
    counterexample: &TemporalCounterexample<T>,
    resources: &mut crate::certificate::zone_certificate::TaskReplayResources<'_, '_>,
) -> Result<(), TaskProductTraceReplayRefusal> {
    use crate::certificate::resources::Scope;
    use TaskProductTraceReplayRefusal as Refused;
    let scope = Scope::borrow(resources).map_err(Refused::Resources)?;
    scope.poll().map_err(Refused::Resources)?;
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
    let tasks = simulation
        .input
        .task_sets_for_funded(
            claim,
            &mut |_| scope.poll().map_err(Refused::Resources),
            &mut |left, right| Ok::<_, TaskProductTraceReplayRefusal>(left == right),
        )?
        .ok_or(TaskProductTraceReplayRefusal::Claim)?;
    let mut checked_claim = None;
    for selected in tasks.claims() {
        scope.poll().map_err(Refused::Resources)?;
        let same_node = match selected.node() {
            Some(node) => node == claim.node(),
            None => false,
        };
        if selected.occurrence() == claim.origin().ordinal()
            && claim.origin().role().as_str() == "claim"
            && same_node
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
        scope.poll().map_err(Refused::Resources)?;
        if selected.name() == checked_claim.task_set() {
            task_set = Some(selected);
            break;
        }
    }
    let task_set = task_set.ok_or(Refused::Claim)?;
    use fsl_eval::simulation::model::TaskProductPlanRefusal::UnknownTimedOperation;
    let mut first: Option<(&str, &str)> = None;
    for release in tasks.releases() {
        scope.poll().map_err(Refused::Resources)?;
        if release.task_set() != task_set.name() {
            continue;
        }
        let model = release.operation().model();
        let package = release.operation().key().package.as_str();
        // The operation key already resolves the alias in its declaring unit.
        // Another unit may bind the same spelling to an unrelated model.
        if let Some((_, owner)) = first {
            if package != owner {
                return Err(UnknownTimedOperation.into());
            }
        } else {
            first = Some((model, package));
        }
    }
    let (first, package) = first.ok_or(Refused::Claim)?;
    let model = timed_release_model(
        simulation
            .input
            .timed_models
            .iter()
            .map(|timed| (timed.model(), timed.model_node().package())),
        first,
        package,
        &scope,
    )?;
    let system = scope
        .exec()
        .eval(|ctx| fsl_eval::simulation::model::ModelSystem::new(simulation.clone(), ctx))?
        .with_proof_bounds(
            &subject.proof_bounds,
            scope.exec().bounds(),
            scope.exec().storage(),
        )
        .map_err(|stop| Refused::Resources(scope.kernel_stop(stop)))?
        .with_identity_limits(scope.identity());
    let timed = scope.exec().read(|ctx| {
        fsl_eval::simulation::model::TimedSystem::in_package_with_max_clocks(
            &system, model, package, max_clocks, ctx,
        )
    })?;
    let trace = (counterexample as &dyn Any)
        .downcast_ref::<TemporalCounterexample<TaskProductTransition>>()
        .ok_or_else(|| Refused::TraceAlphabet {
            pointer: "/prefix/0/transition/type".to_owned(),
        })?;
    scope
        .replay(&timed, checked_claim, trace)
        .map_err(|error| match error {
            Refused::Product(fsl_eval::simulation::model::TaskProductReplayRefusal::Member {
                step,
                member,
                supplied,
                recomputed,
            }) => Refused::InvalidRuntimeInput {
                pointer: match step {
                    Some(index) => match trace.lasso.as_ref().map(|lasso| lasso.entry) {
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

#[cfg(test)]
mod tests {
    use super::{timed_release_model, TaskProductTraceReplayRefusal as Refused};
    use crate::certificate::resources::{CheckerResourceRefusal as Stop, CheckerResources, Scope};
    use crate::exec_fixture::Root;
    use filament_exact::{Cancel, CancelCause};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    #[trace("FR-237-AC-16", "FR-249-AC-18")]
    #[test]
    fn timed_owner_selection_scans_the_table_and_a_deadline_stops_it() {
        for interrupt in [false, true] {
            let cancel = Cancel::new();
            let root = Root::with_cancel(&cancel);
            let mut exec = root.ctx();
            let mut resources = CheckerResources {
                exec: &mut exec,
                identity: IdentityLimits::default(),
                storage: crate::certificate::resources::checker_storage(1_073_741_824),
            };
            let scope = Scope::borrow(&mut resources).unwrap();
            let declarations = [("N", "other"), ("M", "own"), ("O", "third")]
                .into_iter()
                .inspect(|(_, owner)| {
                    if interrupt && *owner == "own" {
                        cancel.cancel(CancelCause::Deadline);
                    }
                });
            let result = timed_release_model(declarations, "N", "own", &scope);
            if interrupt {
                assert!(matches!(
                    result,
                    Err(Refused::Resources(Stop::Stopped(record)))
                        if record.cause == StopCause::Deadline
                ));
            } else {
                assert_eq!(result.unwrap(), "M");
            }
        }
    }
}
