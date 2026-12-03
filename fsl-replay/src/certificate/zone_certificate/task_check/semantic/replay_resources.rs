// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete replay borrows its caller's one accounting and cancellation scope.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::fmt::{self, Write};
use ix_trace_rs::implements;

use filament_exact::{
    Cancel, CancelCause, Charge, ChargePoint, Incomplete, Integer, IntegerDecimalBudget,
    IntegerDecimalBudgetError, IntegerDecimalError, LimitKind, Meter, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic, Reservation, ReservationDenied,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    ModelKeyBudget, ModelKeyError, ModelSimState, TaskProductTransition,
    TaskTransitionAction, TaskTransitionIdentity, TimedState, TimedSystem,
};
use fsl_eval::simulation::StateKey;

use super::funding::Funding;
use super::replay::{ReplayResources, ReplayStop};
use quire_canonical::{Encode, Error, Limits, Sink, Writer};

/// Caller-owned resource inputs of one concrete task replay stage.
pub struct TaskReplayResources<'a> {
    /// One existing meter, retained across setup, prefix and loop work.
    pub accounting: &'a mut Meter,
    /// The caller's identity byte ceiling.
    pub identity: IdentityLimits,
    /// The original invocation token, also installed on `accounting`.
    pub cancel: &'a Cancel,
}

/// A replay resource denial never becomes a task transition disagreement.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TaskReplayResourceRefusal {
    /// The caller's cumulative accounting denied its next charge.
    #[error("concrete task replay accounting stopped: {0:?}")]
    Accounting(Box<Incomplete>),
    /// Cancellation retains the invocation's original cause.
    #[error("concrete task replay cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// The existing model identity owner refused construction.
    #[error("concrete task replay identity stopped: {0}")]
    Identity(ModelKeyError),
    /// The allocator refused a funded reservation.
    #[error("concrete task replay allocation refused")]
    Allocation,
    /// A requested representation cannot fit the platform's index type.
    #[error("concrete task replay size overflow")]
    SizeOverflow,
    /// The supplied meter must poll the same original cancellation token.
    #[error("concrete task replay requires its original meter cancellation handle")]
    CancellationHandle,
    /// A broken internal resource contract produces no replay judgement.
    #[error("concrete task replay internal fault: {0:?}")]
    Fault(InternalFault),
}

/// Typed diagnostic values keep arbitrary formatting out of resource admission.
pub(in super::super) enum Diagnostic<'a> {
    Text(&'a str),
    Count(&'a u64),
    Priority(&'a Option<u64>),
    Transition(&'a ModelTransition),
    OptionalTransition(&'a Option<ModelTransition>),
    Budget(&'a Option<Rational>),
    Step(&'a TaskProductTransition),
    Action(&'a TaskTransitionAction),
}

pub(in super::super) struct Scope<'m, 'c> {
    meter: RefCell<&'m mut Meter>,
    identity: IdentityLimits,
    cancel: &'c Cancel,
    denied: RefCell<Option<TaskReplayResourceRefusal>>,
}

impl<'m, 'c> Scope<'m, 'c> {
    pub(in super::super) fn replay(
        &self,
        source: &TimedSystem<'_, '_>,
        claim: &fsl_semantics::check::CheckedScheduleClaim,
        trace: &fsl_eval::simulation::model::TaskProductTrace,
        post_keys: &[&StateKey],
    ) -> Result<(), crate::TaskProductTraceReplayRefusal> {
        use crate::TaskProductTraceReplayRefusal as Refused;
        let plan = super::plan::select(source, claim, self).map_err(|stop| match stop {
            super::funding::Stop::Plan(error) => Refused::Plan(error),
            super::funding::Stop::Automaton(error) => Refused::Lowering(error),
            super::funding::Stop::Key(error) => Refused::TaskKey(error),
            super::funding::Stop::Work => Refused::Resources(self.denied()),
            super::funding::Stop::Allocation => Refused::Resources(TaskReplayResourceRefusal::Allocation),
        })?;
        let ceilings = self.source_ceilings(source).map_err(Refused::Resources)?;
        super::replay::replay(source, &plan, &ceilings, trace, post_keys, self)
            .map_err(|error| match error {
                ReplayStop::Product(error) => Refused::Product(error),
                ReplayStop::StateKey(error) => Refused::StateKey(error),
                ReplayStop::Resource(error) => Refused::Resources(error),
            })
    }

    fn source_ceilings(&self, source: &TimedSystem<'_, '_>) -> Result<Vec<Rational>, TaskReplayResourceRefusal> {
        let compared = source.compared_constraints_with_budget(&mut Budget(self), self.cancel)
            .map_err(|error| match error {
                ModelKeyError::Denied => self.denied(),
                ModelKeyError::Cancelled(cause) => self.stop(TaskReplayResourceRefusal::Cancelled(cause)),
                other => TaskReplayResourceRefusal::Identity(other),
            })?;
        let count = source.model().clocks().len();
        let bytes = count.checked_mul(size_of::<Rational>()).ok_or(TaskReplayResourceRefusal::SizeOverflow)?;
        self.retain(bytes)?;
        let mut ceilings = Vec::new();
        ceilings.try_reserve_exact(count).map_err(|_| TaskReplayResourceRefusal::Allocation)?;
        for _ in 0..count {
            self.work(1)?;
            ceilings.push(super::kernel::zero());
        }
        for constraint in compared {
            self.work(1)?;
            let current = ceilings.get_mut(constraint.clock().index())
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

    fn denied(&self) -> TaskReplayResourceRefusal {
        self.denied
            .borrow()
            .clone()
            .unwrap_or_else(|| Self::fault("denied-charge-has-a-cause"))
    }

    #[implements("FR-237-AC-14")]
    pub(in super::super) fn borrow(
        resources: &'m mut TaskReplayResources<'c>,
    ) -> Result<Self, TaskReplayResourceRefusal> {
        if resources.accounting.cancel() != Some(resources.cancel) {
            return Err(TaskReplayResourceRefusal::CancellationHandle);
        }
        let scope = Self {
            meter: RefCell::new(&mut *resources.accounting),
            identity: resources.identity,
            cancel: resources.cancel,
            denied: RefCell::new(None),
        };
        scope.poll()?;
        Ok(scope)
    }

    fn fault(name: &'static str) -> TaskReplayResourceRefusal {
        TaskReplayResourceRefusal::Fault(InternalFault::new("task-replay", name))
    }

    fn stop(&self, error: TaskReplayResourceRefusal) -> TaskReplayResourceRefusal {
        let mut first = self.denied.borrow_mut();
        first.get_or_insert(error).clone()
    }

    fn poll(&self) -> Result<(), TaskReplayResourceRefusal> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.stop(TaskReplayResourceRefusal::Cancelled(cause)));
        }
        if let Some(error) = self.denied.borrow().as_ref() {
            return Err(error.clone());
        }
        Ok(())
    }

    #[implements("FR-237-AC-14")]
    fn charge(&self, charge: Charge) -> Result<(), TaskReplayResourceRefusal> {
        self.poll()?;
        let result = self.meter.borrow_mut().charge(charge);
        result.map_err(|error| {
            if let Some(cause) = self.cancel.tripped() {
                self.stop(TaskReplayResourceRefusal::Cancelled(cause))
            } else {
                self.stop(TaskReplayResourceRefusal::Accounting(Box::new(error)))
            }
        })
    }

    fn work(&self, units: u64) -> Result<(), TaskReplayResourceRefusal> {
        self.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
    }

    fn retain(&self, bytes: usize) -> Result<(), TaskReplayResourceRefusal> {
        let bytes = u64::try_from(bytes).map_err(|_| TaskReplayResourceRefusal::SizeOverflow)?;
        self.charge(Charge::new(ChargePoint::GraphResultRetain).results(bytes))
    }

    fn completed<T>(&self, result: Outcome<T>) -> Result<T, TaskReplayResourceRefusal> {
        self.poll()?;
        match result {
            Outcome::Completed(value) => Ok(value),
            Outcome::Incomplete(error) => {
                Err(self.stop(TaskReplayResourceRefusal::Accounting(Box::new(error))))
            }
            Outcome::Undefined(_) | Outcome::Refused(_) => {
                Err(Self::fault("exact-task-arithmetic-has-a-value"))
            }
        }
    }

    fn append(&self, target: &mut String, text: &str) -> Result<(), TaskReplayResourceRefusal> {
        self.work(u64::try_from(text.len()).map_err(|_| TaskReplayResourceRefusal::SizeOverflow)?)?;
        self.retain(text.len())?;
        target
            .try_reserve(text.len())
            .map_err(|_| TaskReplayResourceRefusal::Allocation)?;
        target.push_str(text);
        Ok(())
    }

    #[implements("FR-237-AC-14")]
    fn integer_text(&self, value: &Integer) -> Result<String, TaskReplayResourceRefusal> {
        self.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        )?;
        let digits = self.meter.borrow().limits().decimal_digits;
        let sign = usize::from(value.is_negative());
        let decimal_bound = usize::try_from(digits)
            .unwrap_or(usize::MAX)
            .saturating_add(sign);
        let identity_bound = usize::try_from(self.identity.input_bytes).unwrap_or(usize::MAX);
        let mut budget = Budget(self);
        let text =
            value.try_to_decimal_string_with_budget(decimal_bound.min(identity_bound), &mut budget);
        match text {
            Ok(text) => Ok(text),
            Err(IntegerDecimalBudgetError::Denied) => Err(self.denied()),
            Err(IntegerDecimalBudgetError::Decimal(IntegerDecimalError::ByteLimit {
                required,
                ..
            })) => {
                if required.saturating_sub(sign) > usize::try_from(digits).unwrap_or(usize::MAX) {
                    self.charge(Charge::new(ChargePoint::GraphResultRetain).size(
                        LimitKind::DecimalDigits,
                        required.saturating_sub(sign) as u64,
                    ))?;
                }
                Err(TaskReplayResourceRefusal::Identity(
                    ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Limit(
                        fsl_foundation::diagnostic::LimitExceeded::new(
                            fsl_foundation::Setting::IdentityInputBytes,
                            self.identity.input_bytes,
                            required as u128,
                        ),
                    )),
                ))
            }
            Err(IntegerDecimalBudgetError::Decimal(IntegerDecimalError::Allocation { .. })) => {
                Err(TaskReplayResourceRefusal::Allocation)
            }
            Err(IntegerDecimalBudgetError::Decimal(IntegerDecimalError::OutputSizeOverflow)) => {
                Err(TaskReplayResourceRefusal::SizeOverflow)
            }
        }
    }

    #[implements("FR-237-AC-14")]
    fn arithmetic(
        &self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, TaskReplayResourceRefusal> {
        self.poll()?;
        let result = filament_exact::evaluate_rational_arithmetic(
            operation,
            None,
            &mut self.meter.borrow_mut(),
        );
        self.completed(result)
    }

    #[implements("FR-237-AC-14")]
    fn compare(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Ordering, TaskReplayResourceRefusal> {
        for (operator, result) in [
            (OrderingOperator::Less, Ordering::Less),
            (OrderingOperator::Greater, Ordering::Greater),
        ] {
            self.poll()?;
            let outcome = filament_exact::order_numbers(
                operator,
                OrderedOperands::Rationals(left, right),
                &mut self.meter.borrow_mut(),
            );
            if self.completed(outcome)? {
                return Ok(result);
            }
        }
        Ok(Ordering::Equal)
    }

    fn rational(&self, value: &Rational) -> Result<String, TaskReplayResourceRefusal> {
        let numerator = self.integer_text(value.numerator())?;
        let denominator = self.integer_text(value.denominator())?;
        let mut output = String::new();
        self.append(&mut output, &numerator)?;
        self.append(&mut output, "/")?;
        self.append(&mut output, &denominator)?;
        Ok(output)
    }

    #[implements("FR-237-AC-14")]
    fn copy_rational(&self, value: &Rational) -> Result<Rational, TaskReplayResourceRefusal> {
        for part in [value.numerator(), value.denominator()] {
            self.charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, part.magnitude_bits()),
            )?;
            let footprint = part.copy_footprint();
            self.work(
                u64::try_from(footprint.limbs)
                    .map_err(|_| TaskReplayResourceRefusal::SizeOverflow)?,
            )?;
            self.retain(footprint.bytes)?;
        }
        Ok(value.clone())
    }

    #[implements("FR-237-AC-14")]
    fn identity(&self, value: &ModelTransition) -> Result<String, TaskReplayResourceRefusal> {
        let mut output = CanonicalOutput {
            scope: self,
            bytes: Vec::new(),
            error: None,
        };
        let mut budget = Budget(self);
        let mut writer = Writer::with_reservation(
            &mut output,
            Limits::new(self.identity.input_bytes),
            &mut budget,
        );
        let result = value
            .encode_into(&mut writer)
            .and_then(|()| writer.finish().map(|_| ()));
        self.poll()?;
        if let Some(error) = output.error {
            return Err(error);
        }
        result.map_err(|error| match error {
            Error::Limit(_) | Error::Allocation { .. } => {
                TaskReplayResourceRefusal::Identity(ModelKeyError::Encoding(
                    fsl_eval::simulation::EncodingRefusal::of(&error, self.identity),
                ))
            }
            Error::ReservationDenied { .. } => self.denied(),
            _ => Self::fault("native-transition-canonical-codec"),
        })?;
        String::from_utf8(output.bytes).map_err(|_| Self::fault("canonical-codec-emits-utf8"))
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

    fn format(&self, value: &impl fmt::Debug) -> Result<String, TaskReplayResourceRefusal> {
        let mut output = Output {
            scope: self,
            text: String::new(),
            error: None,
        };
        let result = write!(output, "{value:?}");
        if let Some(error) = output.error {
            return Err(error);
        }
        result.map_err(|_| Self::fault("admitted-debug-output"))?;
        Ok(output.text)
    }

    fn debug(&self, value: Diagnostic<'_>) -> Result<String, TaskReplayResourceRefusal> {
        match value {
            Diagnostic::Text(value) => self.format(&value),
            Diagnostic::Count(value) => self.format(value),
            Diagnostic::Priority(value) => self.format(value),
            Diagnostic::Transition(value) => self.format(value),
            Diagnostic::OptionalTransition(value) => self.format(value),
            Diagnostic::Budget(value) => self.format(
                &value
                    .as_ref()
                    .map(|value| self.rational_debug(value))
                    .transpose()?,
            ),
            Diagnostic::Action(value) => self.format(value),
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

    fn source_key(
        &self,
        source: &TimedSystem<'_, '_>,
        state: &ModelSimState,
    ) -> Result<StateKey, ReplayStop<Self::Stop>> {
        self.poll().map_err(ReplayStop::Resource)?;
        let bytes = source
            .system()
            .state_key_bytes_with_budget(state, self.identity, &mut Budget(self), self.cancel)
            .map_err(|error| match error {
                ModelKeyError::Denied => ReplayStop::Resource(self.denied()),
                ModelKeyError::Cancelled(cause) => {
                    ReplayStop::Resource(self.stop(TaskReplayResourceRefusal::Cancelled(cause)))
                }
                ModelKeyError::Encoding(error) => ReplayStop::StateKey(
                    fsl_eval::simulation::model::TaskProductStateKeyRefusal::Source(error),
                ),
                other => ReplayStop::Resource(TaskReplayResourceRefusal::Identity(other)),
            })?;
        Ok(StateKey::from_canonical_bytes(bytes))
    }

    fn identity(&self, value: &ModelTransition) -> Result<String, Self::Stop> {
        Scope::identity(self, value)
    }
    fn rational(&self, value: &Rational) -> Result<String, Self::Stop> {
        Scope::rational(self, value)
    }
    fn debug(&self, value: Diagnostic<'_>) -> Result<String, Self::Stop> {
        Scope::debug(self, value)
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

struct CanonicalOutput<'s, 'm, 'c> {
    scope: &'s Scope<'m, 'c>,
    bytes: Vec<u8>,
    error: Option<TaskReplayResourceRefusal>,
}

impl Sink for CanonicalOutput<'_, '_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let mut write = || -> Result<(), TaskReplayResourceRefusal> {
            self.scope.work(
                u64::try_from(bytes.len()).map_err(|_| TaskReplayResourceRefusal::SizeOverflow)?,
            )?;
            self.scope.retain(bytes.len())?;
            self.bytes
                .try_reserve_exact(bytes.len())
                .map_err(|_| TaskReplayResourceRefusal::Allocation)?;
            self.bytes.extend_from_slice(bytes);
            Ok(())
        };
        write().map_err(|error| {
            self.error = Some(error);
            Error::Serialize("task replay output admission denied".into())
        })
    }
}

struct Output<'s, 'm, 'c> {
    scope: &'s Scope<'m, 'c>,
    text: String,
    error: Option<TaskReplayResourceRefusal>,
}

impl Write for Output<'_, '_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.error.is_some() {
            return Err(fmt::Error);
        }
        self.scope.append(&mut self.text, text).map_err(|error| {
            self.error = Some(error);
            fmt::Error
        })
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
}

struct Budget<'s, 'm, 'c>(&'s Scope<'m, 'c>);

impl Reservation for Budget<'_, '_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.retain(bytes).map_err(|_| ReservationDenied)
    }
}

impl IntegerDecimalBudget for Budget<'_, '_, '_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0.work(units).map_err(|_| ReservationDenied)
    }
}

impl ModelKeyBudget for Budget<'_, '_, '_> {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.0
            .charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, value.magnitude_bits()),
            )
            .map_err(|_| ReservationDenied)
    }
}

impl quire_canonical::Reservation for Budget<'_, '_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), quire_canonical::ReservationDenied> {
        self.0
            .retain(bytes)
            .map_err(|_| quire_canonical::ReservationDenied)
    }
}
