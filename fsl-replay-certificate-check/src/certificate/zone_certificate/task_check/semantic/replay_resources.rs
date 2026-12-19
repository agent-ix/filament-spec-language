// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete task replay over the common caller-owned resource scope.

use filament_exact::{Rational, RationalArithmetic};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    ModelKeyEncoder, ModelKeyError, ModelKeyPurpose, ModelSimState, ModelSystem, TimedSystem,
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
    Budget(&'a Option<Rational>),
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
            super::funding::Stop::IdentityCopy(original) => Refused::IdentityCopy(original),
            super::funding::Stop::Allocation => {
                Refused::Resources(TaskReplayResourceRefusal::Allocation)
            }
        }
    }

    /// Admit the native representations of one borrowed immutable task step.
    #[implements("FR-237-AC-16")]
    fn admit_task_transition(
        &self,
        transition: &TaskProductTransition,
    ) -> Result<(), TaskReplayResourceRefusal> {
        self.work(1)?;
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
            self.work(1).map_err(Refused::Resources)?;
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
            self.work(1)?;
            self.charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphResultRetain).size(
                    filament_exact::LimitKind::IntegerBits,
                    part.magnitude_bits(),
                ),
            )?;
        }
        Ok(())
    }

    #[implements("FR-237-AC-16")]
    fn source_ceilings(
        &self,
        source: &TimedSystem<'_, '_>,
    ) -> Result<Vec<Rational>, TaskReplayResourceRefusal> {
        let mut budget = self.budget();
        let compared = source.compared_constraints_with_budget(&mut budget, self.cancel());
        drop(budget);
        let compared = compared.map_err(|error| match error {
            ModelKeyError::Denied => self.denied(),
            ModelKeyError::Cancelled(cause) => {
                self.stop(TaskReplayResourceRefusal::Cancelled(cause))
            }
            other => TaskReplayResourceRefusal::Identity(other),
        })?;
        let count = source.model().clocks().len();
        let bytes = count
            .checked_mul(size_of::<Rational>())
            .ok_or(TaskReplayResourceRefusal::SizeOverflow)?;
        self.retain(bytes)?;
        let mut ceilings = Vec::new();
        ceilings
            .try_reserve_exact(count)
            .map_err(|_| TaskReplayResourceRefusal::Allocation)?;
        for _ in 0..count {
            self.work(1)?;
            ceilings.push(super::kernel::zero());
        }
        for constraint in compared {
            self.work(1)?;
            let current = ceilings
                .get_mut(constraint.clock().index())
                .ok_or_else(|| Self::fault("source-constraint-clock-in-layout"))?;
            if self.compare(constraint.bound(), current)?.is_gt() {
                *current = self.copy_rational(constraint.bound())?;
            }
        }
        self.work(1)?;
        source.raise_by_carries(&mut ceilings);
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
            Diagnostic::Budget(value) => self.format(
                &value
                    .as_ref()
                    .map(|value| self.rational_debug(value))
                    .transpose()?,
            ),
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
        let mut budget = self.budget();
        let result = fsl_eval::simulation::model::ModelSystem::state_key_encoder(
            source,
            self.identity(),
            &mut budget,
            self.cancel(),
        );
        drop(budget);
        result.map_err(|error| self.native_key_stop(error))
    }

    #[implements("FR-237-AC-16")]
    fn source_key(
        &self,
        encoder: &mut ModelKeyEncoder<'_, '_>,
        state: &ModelSimState,
    ) -> Result<Vec<u8>, ReplayStop<Self::Stop>> {
        self.poll().map_err(ReplayStop::Resource)?;
        let mut budget = self.budget();
        let bytes = fsl_eval::simulation::model::ModelKeyEncoder::encode(
            encoder,
            state,
            ModelKeyPurpose::Temporary(&mut budget),
            self.cancel(),
        );
        drop(budget);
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
}

impl Scope<'_, '_> {
    #[implements("FR-237-AC-16")]
    fn native_key_stop(&self, error: ModelKeyError) -> ReplayStop<TaskReplayResourceRefusal> {
        match error {
            ModelKeyError::Denied => ReplayStop::Resource(self.denied()),
            ModelKeyError::Cancelled(cause) => {
                ReplayStop::Resource(self.stop(TaskReplayResourceRefusal::Cancelled(cause)))
            }
            ModelKeyError::Encoding(error) => ReplayStop::StateKey(
                fsl_eval::simulation::model::TaskProductStateKeyRefusal::Source(error),
            ),
            other => ReplayStop::Resource(TaskReplayResourceRefusal::Identity(other)),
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
    fn charge(&self) -> bool {
        self.work(1).is_ok()
    }

    fn retain(&self, bytes: usize) -> bool {
        Scope::retain(self, bytes).is_ok()
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn poll(&self) -> bool {
        Scope::poll(self).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::super::funding::{self, Stop};
    use super::*;
    use crate::certificate::resources::checker_storage;
    use filament_exact::{
        Bounds, Cancel, CancelCause, Charge, ChargePoint, Integer, LimitKind, Meter, ScalarLimits,
        ValueLimits,
    };
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_foundation::exec::Exec;
    use ix_trace_rs::trace;

    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 4096,
            decimal_digits: 1000,
            scale_expansion: 1000,
            text_input_bytes: 1000,
            text_scalars: 1000,
            normalized_scalars: 1000,
            unit_edges: 100,
            value_occurrences: 1000,
            work_units,
            result_units: 1000,
            projection_bytes: 1000,
        }
    }

    /// The funding the task-prefix replay spends from is the caller's own
    /// meter and handle: an already cancelled handle returns its cause before
    /// any work; a meter with zero available work stops natively on the first
    /// charge; a meter the caller already charged is continued, not reset; and
    /// an ample meter funds the same work (the control). This tests the
    /// replay's resource scope; the honest and forged-step outcomes of the
    /// replayed prefix are exercised by the analyze task-product tests.
    #[trace("FR-237-AC-16")]
    #[test]
    fn task_replay_funding_is_the_callers_handle_and_meter() {
        let new = |work| {
            let cancel = Cancel::new();
            let meter = Meter::new(limits(work)).with_cancel(cancel.clone());
            let bounds = Bounds::new(
                ValueLimits {
                    integer_bits: 4096,
                    decimal_digits: 1000,
                    scale_expansion: 1000,
                    text_input_bytes: 1000,
                    text_scalars: 1000,
                    normalized_scalars: 1000,
                    unit_edges: 100,
                    value_occurrences: 1000,
                },
                cancel.clone(),
            );
            (cancel, meter, bounds)
        };

        let (cancel, mut meter, bounds) = new(10);
        cancel.cancel(CancelCause::Deadline);
        let exec = Exec::route_root(&bounds, checker_storage(1 << 20));
        let mut resources = TaskReplayResources {
            accounting: &mut meter,
            identity: IdentityLimits::default(),
            cancel: &cancel,
            exec: &exec,
        };
        assert!(matches!(
            Scope::borrow(&mut resources),
            Err(TaskReplayResourceRefusal::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 0);

        let (cancel, mut meter, bounds) = new(0);
        let exec = Exec::route_root(&bounds, checker_storage(1 << 20));
        let mut resources = TaskReplayResources {
            accounting: &mut meter,
            identity: IdentityLimits::default(),
            cancel: &cancel,
            exec: &exec,
        };
        let scope = Scope::borrow(&mut resources).expect("an uncancelled handle");
        assert!(matches!(funding::spend(&scope, 1), Err(Stop::Work)));
        assert!(matches!(
            scope.denied(),
            TaskReplayResourceRefusal::Accounting(_)
        ));
        drop(scope);
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 0);

        let (cancel, mut meter, bounds) = new(3);
        meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(2_u64)))
            .expect("caller prefix");
        let exec = Exec::route_root(&bounds, checker_storage(1 << 20));
        let mut resources = TaskReplayResources {
            accounting: &mut meter,
            identity: IdentityLimits::default(),
            cancel: &cancel,
            exec: &exec,
        };
        let scope = Scope::borrow(&mut resources).expect("an uncancelled handle");
        assert!(funding::spend(&scope, 1).is_ok());
        assert!(matches!(funding::spend(&scope, 1), Err(Stop::Work)));
        drop(scope);
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 3);

        let (cancel, mut meter, bounds) = new(1000);
        let exec = Exec::route_root(&bounds, checker_storage(1 << 20));
        let mut resources = TaskReplayResources {
            accounting: &mut meter,
            identity: IdentityLimits::default(),
            cancel: &cancel,
            exec: &exec,
        };
        let scope = Scope::borrow(&mut resources).expect("an uncancelled handle");
        assert!(funding::spend(&scope, 10).is_ok());
        drop(scope);
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 10);
    }
}
