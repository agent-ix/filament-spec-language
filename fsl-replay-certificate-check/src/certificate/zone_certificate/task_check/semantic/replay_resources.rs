// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete task replay over the common caller-owned resource scope.

use crate::certificate::exact_ops;
use filament_exact::{Rational, RationalArithmetic, StorageBox};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    ModelKeyEncoder, ModelKeyError, ModelSimState, ModelSystem, TimedSystem,
};
use fsl_foundation::task_transition::{
    TaskProductTransition, TaskTransitionAction, TaskTransitionIdentity,
};
use ix_trace_rs::implements;
use std::{cmp::Ordering, fmt};

use super::funding::Funding;
use super::replay::{ReplayResources, ReplayStop};
pub use crate::certificate::resources::CheckerResources as TaskReplayResources;
pub(in super::super) use crate::certificate::resources::Scope;
use crate::certificate::task_product::TaskProductTraceReplayRefusal;
pub use fsl_replay_base::proof_result::certificate_refusals::CheckerResourceRefusal as TaskReplayResourceRefusal;

/// Typed diagnostic values keep arbitrary formatting out of resource admission.
pub(in super::super) enum Diagnostic<'a> {
    Text(&'a str),
    Count(&'a u64),
    Priority(&'a Option<u64>),
    Transition(&'a ModelTransition),
    OptionalTransition(&'a Option<ModelTransition>),
    BorrowedTransition(Option<&'a ModelTransition>),
    BorrowedBudget(Option<&'a Rational>),
    Step(&'a TaskProductTransition),
    Action(&'a TaskTransitionAction),
    Activation {
        task: &'a str,
        occurrence: u64,
        transition: bool,
    },
}

struct ActivationDebug<'a> {
    task: &'a str,
    occurrence: &'a str,
    transition: bool,
}

impl fmt::Debug for ActivationDebug<'_> {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.transition {
            output.write_str("task-transition ")?;
        }
        output.write_str("activate ")?;
        output.write_str(self.task)?;
        output.write_str("#")?;
        output.write_str(self.occurrence)
    }
}

impl Scope<'_, '_> {
    /// Retain algorithm storage with the same native funding used by replay.
    #[implements("FR-237-AC-16")]
    pub(crate) fn push_task_replay_value<T>(
        &self,
        target: &mut Vec<T>,
        value: T,
    ) -> Result<(), TaskProductTraceReplayRefusal> {
        super::funding::push(self, target, value).map_err(|stop| self.task_replay_stop(stop))
    }

    #[implements("FR-237-AC-16")]
    fn task_replay_stop(&self, stop: super::funding::Stop) -> TaskProductTraceReplayRefusal {
        use TaskProductTraceReplayRefusal as Refused;
        match stop {
            super::funding::Stop::Plan(error) => Refused::Plan(error),
            super::funding::Stop::Automaton(error) => Refused::Lowering(error),
            super::funding::Stop::Key(error) => Refused::TaskKey(error),
            super::funding::Stop::Work => Refused::Resources(self.denied()),
            super::funding::Stop::Allocation => {
                Refused::Resources(TaskReplayResourceRefusal::Allocation)
            }
            super::funding::Stop::Kernel(stop) => Refused::Resources(self.kernel_stop(stop)),
            super::funding::Stop::Stopped(stop) => {
                Refused::Resources(TaskReplayResourceRefusal::Stopped(Box::new(stop)))
            }
            super::funding::Stop::SourceKey(error) => Refused::Resources(self.key_stop(error)),
        }
    }

    /// Admit the native representations of one borrowed immutable task step.
    #[implements("FR-237-AC-16")]
    fn admit_task_transition(
        &self,
        transition: &TaskProductTransition,
    ) -> Result<(), TaskReplayResourceRefusal> {
        self.poll()?;
        match transition {
            TaskProductTransition::Source(source) => {
                self.canonical_text(source)?;
            }
            TaskProductTransition::Task(task) => {
                // Admit exact scalar representations without constructing and
                // discarding the entire human-readable step diagnostic.
                self.task_debug(task)?;
                if let Some(source) = &task.source_transition {
                    self.canonical_text(source)?;
                }
                self.canonical_text(&task.release)?;
            }
            TaskProductTransition::TerminalStutter => {}
        }
        Ok(())
    }

    #[implements("FR-237-AC-10", "FR-237-AC-11", "FR-237-AC-12", "FR-237-AC-16")]
    #[implements("FR-249-AC-18")]
    pub(crate) fn replay(
        &self,
        source: &TimedSystem<'_, '_>,
        claim: &filament_checked::model::task::CheckedScheduleClaim,
        counterexample: &fsl_replay_base::model_check::counterexample::TemporalCounterexample<
            TaskProductTransition,
        >,
    ) -> Result<(), TaskProductTraceReplayRefusal> {
        use TaskProductTraceReplayRefusal as Refused;
        let mut steps = Vec::new();
        let mut keys = Vec::new();
        for (index, step) in counterexample.prefix.iter().enumerate() {
            self.poll().map_err(Refused::Resources)?;
            let delay = step.delay.as_ref().ok_or_else(|| Refused::MissingDelay {
                pointer: format!("/prefix/{index}/delay"),
            })?;
            self.admit_delay(delay).map_err(Refused::Resources)?;
            self.admit_task_transition(&step.transition)
                .map_err(Refused::Resources)?;
            self.push_task_replay_value(
                &mut steps,
                super::replay::Step {
                    delay,
                    transition: &step.transition,
                },
            )?;
            self.push_task_replay_value(&mut keys, &step.post_state)?;
        }
        if let Some(lasso) = counterexample
            .lasso
            .as_ref()
            .filter(|lasso| lasso.terminal_stutter)
        {
            let delay =
                lasso
                    .terminal_stutter_delay
                    .as_ref()
                    .ok_or_else(|| Refused::MissingDelay {
                        pointer: "/loop/0/delay".to_owned(),
                    })?;
            self.admit_delay(delay).map_err(Refused::Resources)?;
            self.push_task_replay_value(
                &mut steps,
                super::replay::Step {
                    delay,
                    transition: &TaskProductTransition::TerminalStutter,
                },
            )?;
        }
        let trace = super::replay::Sequence {
            initial_state: counterexample.initial_state,
            steps,
            lasso_entry: counterexample.lasso.as_ref().map(|lasso| lasso.entry),
        };
        let plan =
            super::plan::select(source, claim, self).map_err(|stop| self.task_replay_stop(stop))?;
        let ceilings = self.source_ceilings(source).map_err(Refused::Resources)?;
        super::replay::replay(source, &plan, &ceilings, &trace, &keys, self).map_err(|error| {
            match error {
                ReplayStop::Product(error) => Refused::Product(error),
                ReplayStop::StateKey(error) => Refused::StateKey(error),
                ReplayStop::Resource(error) => Refused::Resources(error),
            }
        })
    }

    #[implements("FR-237-AC-16")]
    fn admit_delay(&self, value: &Rational) -> Result<(), TaskReplayResourceRefusal> {
        for part in [value.numerator(), value.denominator()] {
            self.poll()?;
            self.admit_size(
                filament_exact::LimitKind::IntegerBits,
                part.magnitude_bits(),
            )?;
        }
        Ok(())
    }

    #[implements("FR-237-AC-16")]
    fn source_ceilings(
        &self,
        source: &TimedSystem<'_, '_>,
    ) -> Result<Vec<StorageBox<Rational>>, TaskReplayResourceRefusal> {
        let compared = self
            .exec()
            .read(|ctx| source.compared_constraints_with_budget(ctx))
            .map_err(|error| self.key_stop(error))?;
        let count = source.model().clocks().len();
        let bytes = count
            .checked_mul(size_of::<StorageBox<Rational>>())
            .ok_or(TaskReplayResourceRefusal::SizeOverflow)?;
        self.retain(bytes)?;
        let mut ceilings = Vec::new();
        ceilings
            .try_reserve_exact(count)
            .map_err(|_| TaskReplayResourceRefusal::Allocation)?;
        let zero = super::kernel::zero(self.exec())
            .and_then(|zero| exact_ops::boxed(zero, self.exec()))
            .map_err(|stop| self.kernel_stop(stop))?;
        for _ in 0..count {
            self.poll()?;
            ceilings.push(zero.clone());
        }
        for constraint in compared {
            self.poll()?;
            let current = ceilings
                .get_mut(constraint.clock().index())
                .ok_or_else(|| Self::fault("source-constraint-clock-in-layout"))?;
            if self.compare(constraint.bound(), current)?.is_gt() {
                *current = exact_ops::boxed(self.copy_rational(constraint.bound())?, self.exec())
                    .map_err(|stop| self.kernel_stop(stop))?;
            }
        }
        self.poll()?;
        let route = self.exec();
        self.exec()
            .read(|ctx| {
                source.raise_by_carries_with_budget(
                    &mut ceilings,
                    |left, right| Ok(exact_ops::order(left, right, route)?.is_gt()),
                    ctx,
                )
            })
            .map_err(|error| self.key_stop(error))?;
        self.poll()?;
        Ok(ceilings)
    }

    fn rational_debug(&self, value: &Rational) -> Result<RationalDebug, TaskReplayResourceRefusal> {
        Ok(RationalDebug {
            numerator: self.integer_text(value.numerator())?,
            denominator: self.integer_text(value.denominator())?,
        })
    }

    fn task_debug<'v>(
        &self,
        value: &'v TaskTransitionIdentity,
    ) -> Result<TaskDebug<'v>, TaskReplayResourceRefusal> {
        Ok(TaskDebug {
            source: value,
            demand: self.rational_debug(&value.demand)?,
            jitter: self.rational_debug(&value.jitter)?,
            deadline: self.rational_debug(&value.deadline)?,
            budget_delta: value
                .budget_delta
                .as_ref()
                .map(|value| self.rational_debug(value))
                .transpose()?,
        })
    }

    #[implements("FR-237-AC-16")]
    fn task_diagnostic(&self, value: Diagnostic<'_>) -> Result<String, TaskReplayResourceRefusal> {
        match value {
            Diagnostic::Text(value) => self.format(&value),
            Diagnostic::Count(value) => self.format(value),
            Diagnostic::Priority(value) => self.format(value),
            Diagnostic::Transition(value) => self.format(value),
            Diagnostic::OptionalTransition(value) => self.format(value),
            Diagnostic::BorrowedTransition(value) => self.format(&value),
            Diagnostic::BorrowedBudget(value) => {
                self.format(&value.map(|value| self.rational_debug(value)).transpose()?)
            }
            Diagnostic::Action(value) => self.format(value),
            Diagnostic::Activation {
                task,
                occurrence,
                transition,
            } => {
                let occurrence = self.format(&occurrence)?;
                self.format(&ActivationDebug {
                    task,
                    occurrence: &occurrence,
                    transition,
                })
            }
            Diagnostic::Step(TaskProductTransition::Source(value)) => {
                self.format(&StepDebug::Source(value))
            }
            Diagnostic::Step(TaskProductTransition::Task(value)) => {
                self.format(&StepDebug::Task(self.task_debug(value)?))
            }
            Diagnostic::Step(TaskProductTransition::TerminalStutter) => {
                self.format(&StepDebug::TerminalStutter)
            }
        }
    }
}

impl ReplayResources for Scope<'_, '_> {
    type Stop = TaskReplayResourceRefusal;

    fn denied(&self) -> Self::Stop {
        Scope::denied(self)
    }
    fn allocation(&self) -> Self::Stop {
        TaskReplayResourceRefusal::Allocation
    }
    #[implements("FR-237-AC-16")]
    fn size_overflow(&self) -> Self::Stop {
        TaskReplayResourceRefusal::SizeOverflow
    }

    #[implements("FR-237-AC-16")]
    fn prepare_key<'s, 'a>(
        &self,
        source: &'s ModelSystem<'a>,
    ) -> Result<ModelKeyEncoder<'s, 'a>, ReplayStop<Self::Stop>> {
        self.poll().map_err(ReplayStop::Resource)?;
        let result = self.exec().read(|ctx| {
            fsl_eval::simulation::model::ModelSystem::state_key_encoder(
                source,
                self.identity(),
                ctx,
            )
        });
        result.map_err(|error| self.native_key_stop(error))
    }

    #[implements("FR-237-AC-16")]
    fn source_key(
        &self,
        encoder: &mut ModelKeyEncoder<'_, '_>,
        state: &ModelSimState,
    ) -> Result<Vec<u8>, ReplayStop<Self::Stop>> {
        self.poll().map_err(ReplayStop::Resource)?;
        let bytes = self.exec().read(|ctx| encoder.encode(state, ctx));
        bytes.map_err(|error| self.native_key_stop(error))
    }

    fn identity(&self, value: &ModelTransition) -> Result<String, Self::Stop> {
        self.canonical_text(value)
    }
    fn rational(&self, value: &Rational) -> Result<String, Self::Stop> {
        Scope::rational(self, value)
    }
    fn debug(&self, value: Diagnostic<'_>) -> Result<String, Self::Stop> {
        self.task_diagnostic(value)
    }
    fn add(&self, left: &Rational, right: &Rational) -> Result<Rational, Self::Stop> {
        self.arithmetic(RationalArithmetic::Add(left, right))
    }
    fn sub(&self, left: &Rational, right: &Rational) -> Result<Rational, Self::Stop> {
        self.arithmetic(RationalArithmetic::Subtract(left, right))
    }
    fn compare(&self, left: &Rational, right: &Rational) -> Result<Ordering, Self::Stop> {
        Scope::compare(self, left, right)
    }
    fn copy_rational(&self, value: &Rational) -> Result<Rational, Self::Stop> {
        Scope::copy_rational(self, value)
    }
    fn kernel(&self, stop: filament_exact::Stop) -> Self::Stop {
        self.kernel_stop(stop)
    }

    fn stopped(&self, record: fsl_foundation::stop_record::StopRecord) -> Self::Stop {
        TaskReplayResourceRefusal::Stopped(Box::new(record))
    }
}

impl Scope<'_, '_> {
    /// A key primitive's refusal. A denial or cancellation is the stop the
    /// route's context reports, never a verdict.
    fn key_stop(&self, error: ModelKeyError) -> TaskReplayResourceRefusal {
        match error {
            ModelKeyError::Stopped(stop) => TaskReplayResourceRefusal::Stopped(Box::new(stop)),
            other => TaskReplayResourceRefusal::Identity(other),
        }
    }

    #[implements("FR-237-AC-16")]
    fn native_key_stop(&self, error: ModelKeyError) -> ReplayStop<TaskReplayResourceRefusal> {
        match error {
            ModelKeyError::Encoding(error) => ReplayStop::StateKey(
                fsl_eval::simulation::model::TaskProductStateKeyRefusal::Source(error),
            ),
            other => ReplayStop::Resource(self.key_stop(other)),
        }
    }
}

struct IntegerDebug<'a>(&'a str);

impl fmt::Debug for IntegerDebug<'_> {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str("Integer(")?;
        output.write_str(self.0)?;
        output.write_str(")")
    }
}

struct RationalDebug {
    numerator: String,
    denominator: String,
}

impl fmt::Debug for RationalDebug {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output
            .debug_struct("Rational")
            .field("numerator", &IntegerDebug(&self.numerator))
            .field("denominator", &IntegerDebug(&self.denominator))
            .finish()
    }
}

struct TaskDebug<'a> {
    source: &'a TaskTransitionIdentity,
    demand: RationalDebug,
    jitter: RationalDebug,
    deadline: RationalDebug,
    budget_delta: Option<RationalDebug>,
}

impl fmt::Debug for TaskDebug<'_> {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output
            .debug_struct("TaskTransitionIdentity")
            .field("action", &self.source.action)
            .field("task_set", &self.source.task_set)
            .field("task", &self.source.task)
            .field("job", &self.source.job)
            .field("slot", &self.source.slot)
            .field("generation", &self.source.generation)
            .field("release", &self.source.release)
            .field("source_transition", &self.source.source_transition)
            .field("demand", &self.demand)
            .field("jitter", &self.jitter)
            .field("deadline", &self.deadline)
            .field("priority", &self.source.priority)
            .field("budget_delta", &self.budget_delta)
            .finish()
    }
}

enum StepDebug<'a> {
    Source(&'a ModelTransition),
    Task(TaskDebug<'a>),
    TerminalStutter,
}

impl fmt::Debug for StepDebug<'_> {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Source(value) => output.debug_tuple("Source").field(value).finish(),
            Self::Task(value) => output.debug_tuple("Task").field(value).finish(),
            Self::TerminalStutter => output.write_str("TerminalStutter"),
        }
    }
}

impl Funding for Scope<'_, '_> {
    fn visit(&self) -> bool {
        Scope::poll(self).is_ok()
    }

    fn retain(&self, bytes: usize) -> bool {
        Scope::retain(self, bytes).is_ok()
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn poll(&self) -> bool {
        Scope::poll(self).is_ok()
    }

    fn route(&self) -> &dyn crate::certificate::exact_ops::Route {
        self.exec()
    }

    fn with_context(&self, body: &mut dyn FnMut(&mut fsl_eval::context::EvalContext<'_>)) {
        self.exec().eval(|ctx| body(ctx));
    }
}

#[cfg(test)]
mod tests {
    use super::super::funding::{self, Stop};
    use super::*;
    use crate::exec_fixture::Root;
    use filament_exact::{Cancel, CancelCause};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    /// The funding the task-prefix replay spends from is the route's own
    /// context: an already cancelled handle returns its cause before any
    /// work, a route that is cancelled part way stops the next unit with that
    /// cause, and an uncancelled route funds the same work (the control).
    /// This tests the replay's resource scope; the honest and forged-step
    /// outcomes of the replayed prefix are exercised by the analyze
    /// task-product tests.
    #[trace("FR-237-AC-16")]
    #[test]
    fn task_replay_funding_is_the_routes_context() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let root = Root::with_cancel(&cancel);
        let mut exec = root.ctx();
        let mut resources = TaskReplayResources {
            exec: &mut exec,
            identity: IdentityLimits::default(),
            storage: crate::certificate::resources::checker_storage(1_073_741_824),
        };
        let Err(TaskReplayResourceRefusal::Stopped(record)) = Scope::borrow(&mut resources) else {
            panic!("a cancelled route opens no scope");
        };
        assert_eq!(record.cause, StopCause::Deadline);

        let cancel = Cancel::new();
        let root = Root::with_cancel(&cancel);
        let mut exec = root.ctx();
        let mut resources = TaskReplayResources {
            exec: &mut exec,
            identity: IdentityLimits::default(),
            storage: crate::certificate::resources::checker_storage(1_073_741_824),
        };
        let scope = Scope::borrow(&mut resources).expect("an uncancelled handle");
        assert!(funding::spend(&scope, 10).is_ok());
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(funding::spend(&scope, 1), Err(Stop::Work)));
        let TaskReplayResourceRefusal::Stopped(record) = scope.denied() else {
            panic!("the stop is the route's cancellation");
        };
        assert_eq!(record.cause, StopCause::Cancelled);
    }
}
