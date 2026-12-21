// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures and finite scalar limits shared by the replay unit tests. It names
//! only rank-0 items (ADR-039).
//!
//! Cancellation fixtures cover the live, already-cancelled, and Nth-poll cases:
//!
//! ```
//! use fsl_replay_base::test_support::prelude::*;
//! fn main() -> Result<(), &'static str> {
//!     let live = FixtureContext::new();
//!     let stopped = FixtureContext::new().with_deadline();
//!     let on_second_poll = FixtureContext::new().with_cancel_at_poll(
//!         NonZeroUsize::new(2).ok_or("poll count must be nonzero")?,
//!         CancelCause::Requested,
//!     );
//!     assert_eq!(live.bounds().cancel().cause(), None);
//!     assert_eq!(stopped.bounds().cancel().cause(), Some(CancelCause::Deadline));
//!     assert!(on_second_poll.bounds().poll().is_ok());
//!     assert!(matches!(
//!         on_second_poll.bounds().poll(),
//!         Err(Stop::Cancelled {
//!             cause: CancelCause::Requested
//!         })
//!     ));
//!     Ok(())
//! }
//! ```
//!
//! Inspect cancellation through `fixture.bounds().cancel()`. Operations poll
//! through `Bounds::poll` or their execution context.

use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, IntegerArithmetic, Outcome, Rational, RationalArithmetic,
    StorageBudget, StorageClass, ValueLimits,
};
use filament_semantic_value::value_path::{
    InvocationDocumentRef, ObservationIdentity, RuntimeValuePath,
};
use fsl_foundation::budget::OutputAdmission;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

/// A bounded fixture context for tests of exact values and route admission.
///
/// The fixture owns the same `Bounds` and storage budget passed through the
/// kernel's production APIs. Defaults are generous and deterministic.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// let context = FixtureContext::new();
/// assert!(context.bounds().limits().integer_bits >= 65_536);
/// ```
pub struct FixtureContext {
    bounds: Bounds,
    storage: StorageBudget,
    cancel_poll_slot: Option<Arc<OnceLock<Cancel>>>,
}

impl FixtureContext {
    /// A live fixture context with generous value and storage limits.
    ///
    /// ```
    /// use fsl_replay_base::test_support::prelude::*;
    /// let context = FixtureContext::new();
    /// assert!(context.bounds().cancel().cause().is_none());
    /// ```
    #[must_use]
    pub fn new() -> Self {
        Self::build(scalar_limits(), Cancel::new())
    }

    /// A fixture context with caller-selected finite limits.
    ///
    /// ```
    /// use fsl_replay_base::test_support::prelude::*;
    /// let context = FixtureContext::new().with_limits(scalar_limits());
    /// assert_eq!(context.bounds().limits(), &scalar_limits());
    /// ```
    #[must_use]
    pub fn with_limits(self, limits: ValueLimits) -> Self {
        let cancel_poll_slot = self.cancel_poll_slot;
        let mut context = Self::build(limits, self.bounds.cancel().clone());
        context.cancel_poll_slot = cancel_poll_slot;
        context
    }

    /// A fixture context sharing a caller-owned cancellation handle.
    ///
    /// ```
    /// use fsl_replay_base::test_support::prelude::*;
    /// let cancel = Cancel::new();
    /// let context = FixtureContext::new().with_cancel(cancel.clone());
    /// cancel.cancel(CancelCause::Requested);
    /// assert_eq!(context.bounds().cancel().cause(), Some(CancelCause::Requested));
    /// ```
    #[must_use]
    pub fn with_cancel(self, cancel: Cancel) -> Self {
        Self::build(*self.bounds.limits(), cancel)
    }

    /// A fixture cancelled before the `poll`th call to `Cancel::poll` reads
    /// the cancellation state.
    ///
    /// ```
    /// use fsl_replay_base::test_support::prelude::*;
    /// let context = FixtureContext::new().with_cancel_at_poll(
    ///     NonZeroUsize::new(1).expect("nonzero poll"),
    ///     CancelCause::Requested,
    /// );
    /// assert!(context.bounds().cancel().poll());
    /// assert_eq!(context.bounds().cancel().cause(), Some(CancelCause::Requested));
    /// ```
    #[must_use]
    pub fn with_cancel_at_poll(self, poll: NonZeroUsize, cause: CancelCause) -> Self {
        let slot: Arc<OnceLock<Cancel>> = Arc::new(OnceLock::new());
        let observed_slot = Arc::downgrade(&slot);
        let polls = AtomicUsize::new(0);
        let cancel = Cancel::observing(move || {
            if polls.fetch_add(1, Ordering::Relaxed) == poll.get() - 1 {
                if let Some(cancel) = observed_slot.upgrade().and_then(|slot| slot.get().cloned()) {
                    cancel.cancel(cause);
                }
            }
        });
        assert!(slot.set(cancel.clone()).is_ok());
        let mut context = Self::build(*self.bounds.limits(), cancel);
        context.cancel_poll_slot = Some(slot);
        context
    }

    fn build(limits: ValueLimits, cancel: Cancel) -> Self {
        Self {
            bounds: Bounds::new(limits, cancel),
            storage: StorageBudget::new(StorageClass::Builder, 1 << 32),
            cancel_poll_slot: None,
        }
    }

    /// A fixture context already stopped by its deterministic deadline.
    ///
    /// ```
    /// use fsl_replay_base::test_support::prelude::*;
    /// let context = FixtureContext::new().with_deadline();
    /// assert_eq!(context.bounds().cancel().cause(), Some(CancelCause::Deadline));
    /// ```
    #[must_use]
    pub fn with_deadline(self) -> Self {
        self.bounds.cancel().cancel(CancelCause::Deadline);
        self
    }

    /// The finite bounds shared by this fixture's operations.
    #[must_use]
    pub const fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    /// The storage owner shared by this fixture's operations.
    #[must_use]
    pub const fn storage(&self) -> &StorageBudget {
        &self.storage
    }

    /// A fresh route execution context borrowing this fixture's bounds.
    ///
    /// ```
    /// use fsl_replay_base::test_support::prelude::*;
    /// let fixture = FixtureContext::new();
    /// let execution = fixture.exec();
    /// assert!(execution.poll().is_ok());
    /// ```
    #[must_use]
    pub fn exec(&self) -> fsl_foundation::exec::Exec<'_> {
        fsl_foundation::exec::Exec::route_root(
            &self.bounds,
            fsl_foundation::exec::StorageOwner::new(self.storage.clone(), "storage.bytes"),
        )
    }
}

impl Default for FixtureContext {
    fn default() -> Self {
        Self::new()
    }
}

/// Compare runtime value paths through the bounded kernel API using fixture limits.
///
/// ```no_run
/// use fsl_replay_base::test_support::prelude::*;
/// use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
/// # let left: filament_semantic_value::value_path::RuntimeValuePath = todo!();
/// # let right = todo!();
/// let mut owner = OutputAdmission::new(OutputAdmissionLimits { work_units: 100, output_bytes: 100 });
/// let _same = fixture_path_equal(&left, &right, &mut owner);
/// ```
#[track_caller]
pub fn fixture_path_equal(
    left: &RuntimeValuePath,
    right: &RuntimeValuePath,
    owner: &mut OutputAdmission,
) -> bool {
    let context = FixtureContext::new();
    fsl_foundation::runtime_value_path::runtime_value_path_equal(
        left,
        right,
        context.bounds(),
        context.storage(),
        owner,
    )
    .unwrap_or_else(|failure| {
        panic!("fixture runtime value path comparison is admitted: {failure:?}")
    })
}

/// Compare two kernel values under generous fixture bounds.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// use filament_exact::Value;
/// assert!(fixture_value_equal(&Value::Boolean(true), &Value::Boolean(true)));
/// ```
#[track_caller]
pub fn fixture_value_equal(left: &filament_exact::Value, right: &filament_exact::Value) -> bool {
    let context = FixtureContext::new();
    crate::result::same_element(
        left,
        right,
        &fsl_foundation::identity_text::WireLimits::new(context.bounds(), context.storage()),
    )
    .unwrap_or_else(|stop| {
        panic!("fixture value comparison for {left:?} and {right:?} completes: {stop:?}")
    })
}

/// Construct a bounded integer literal for a test fixture.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_integer_value(12).fixture_to_string(), "12");
/// ```
#[track_caller]
pub fn fixture_integer_value(value: i128) -> Integer {
    let context = FixtureContext::new();
    Integer::from(value)
        .checked_copy(context.bounds(), context.storage())
        .unwrap_or_else(|stop| panic!("fixture integer {value} is admissible: {stop:?}"))
}

/// Construct `2^exponent` with finite fixture bounds and bounded multiplication.
///
/// The integer-bit limit is exactly `exponent + 1`, so this helper also supports
/// boundary fixtures one bit beyond the usual 65,536-bit test limit.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_integer_power_of_two(16).fixture_to_string(), "65536");
/// ```
#[track_caller]
pub fn fixture_integer_power_of_two(exponent: u32) -> Integer {
    let mut limits = scalar_limits();
    limits.integer_bits = u64::from(exponent) + 1;
    let context = FixtureContext::new().with_limits(limits);
    let copy = |value: i64, name: &str| {
        Integer::from(value)
            .checked_copy(context.bounds(), context.storage())
            .unwrap_or_else(|stop| panic!("fixture integer {name} is admissible: {stop:?}"))
    };
    let mut result = copy(1, "one");
    if exponent == 0 {
        return result;
    }
    let mut factor = copy(2, "two");
    let mut remaining = exponent;

    while remaining != 0 {
        if remaining & 1 == 1 {
            result = integer_operation_with_context(
                IntegerArithmetic::Multiply(&result, &factor),
                &context,
                exponent,
            );
        }
        remaining >>= 1;
        if remaining != 0 {
            factor = integer_operation_with_context(
                IntegerArithmetic::Multiply(&factor, &factor),
                &context,
                exponent,
            );
        }
    }
    result
}

/// Add integers through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_integer_add(&fixture_integer_value(2), &fixture_integer_value(3)).fixture_to_string(), "5");
/// ```
#[track_caller]
pub fn fixture_integer_add(left: &Integer, right: &Integer) -> Integer {
    integer_operation(IntegerArithmetic::Add(left, right), "addition")
}

/// Subtract integers through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_integer_sub(&fixture_integer_value(5), &fixture_integer_value(3)).fixture_to_string(), "2");
/// ```
#[track_caller]
pub fn fixture_integer_sub(left: &Integer, right: &Integer) -> Integer {
    integer_operation(IntegerArithmetic::Subtract(left, right), "subtraction")
}

/// Multiply integers through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_integer_mul(&fixture_integer_value(2), &fixture_integer_value(3)).fixture_to_string(), "6");
/// ```
#[track_caller]
pub fn fixture_integer_mul(left: &Integer, right: &Integer) -> Integer {
    integer_operation(IntegerArithmetic::Multiply(left, right), "multiplication")
}

/// Negate an integer through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_integer_neg(&fixture_integer_value(3)).fixture_to_string(), "-3");
/// ```
#[track_caller]
pub fn fixture_integer_neg(value: &Integer) -> Integer {
    integer_operation(IntegerArithmetic::Negate(value), "negation")
}

/// Compare integers through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert!(fixture_integer_less(&fixture_integer_value(2), &fixture_integer_value(3)));
/// ```
#[track_caller]
pub fn fixture_integer_less(left: &Integer, right: &Integer) -> bool {
    number_less(filament_exact::OrderedOperands::Integers(left, right))
}

/// Construct a bounded rational literal for a test fixture.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_rational(1, 2).fixture_to_string(), "1/2");
/// ```
/// Checked copy and arithmetic operations for bounded exact-number fixtures.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// let two = fixture_integer_value(2);
/// assert_eq!(fixture_integer_add(&two, &two).fixture_to_string(), "4");
/// ```
pub trait FixtureNumberExt: Sized {
    /// The canonical decimal text of this number.
    #[track_caller]
    fn fixture_to_string(&self) -> String;
}

/// A checked copy under generous fixture bounds, for values that cannot use `Clone`.
///
/// ```no_run
/// use fsl_replay_base::test_support::prelude::*;
/// # let value: fsl_foundation::bound::ProofBound = todo!();
/// let _copy = value.fixture_copy();
/// ```
pub trait FixtureCheckedCopy: Sized {
    /// Copy the value through its bounded API; panic at the test call site if a fixture exceeds limits.
    #[track_caller]
    fn fixture_copy(&self) -> Self;
}

impl FixtureCheckedCopy for Integer {
    fn fixture_copy(&self) -> Self {
        let context = FixtureContext::new();
        self.checked_copy(context.bounds(), context.storage())
            .unwrap_or_else(|stop| {
                panic!("fixture integer {self:?} copies within limits: {stop:?}")
            })
    }
}

impl FixtureNumberExt for Integer {
    fn fixture_to_string(&self) -> String {
        let context = FixtureContext::new();
        self.to_decimal_text(context.bounds(), context.storage())
            .unwrap_or_else(|stop| panic!("fixture integer text is admissible: {stop:?}"))
            .as_str()
            .to_owned()
    }
}

impl FixtureCheckedCopy for Rational {
    fn fixture_copy(&self) -> Self {
        let context = FixtureContext::new();
        self.checked_copy(context.bounds(), context.storage())
            .unwrap_or_else(|stop| {
                panic!("fixture rational {self:?} copies within limits: {stop:?}")
            })
    }
}

impl FixtureNumberExt for Rational {
    fn fixture_to_string(&self) -> String {
        let context = FixtureContext::new();
        let numerator = self
            .numerator()
            .to_decimal_text(context.bounds(), context.storage())
            .unwrap_or_else(|stop| {
                panic!("fixture rational numerator text is admissible: {stop:?}")
            });
        let denominator = self
            .denominator()
            .to_decimal_text(context.bounds(), context.storage())
            .unwrap_or_else(|stop| {
                panic!("fixture rational denominator text is admissible: {stop:?}")
            });
        format!("{}/{}", numerator.as_str(), denominator.as_str())
    }
}

impl FixtureCheckedCopy for fsl_foundation::bound::ProofBound {
    fn fixture_copy(&self) -> Self {
        let context = FixtureContext::new();
        self.checked_copy(context.bounds(), context.storage())
            .unwrap_or_else(|stop| panic!("fixture proof bound copies within limits: {stop:?}"))
    }
}

impl<T> FixtureCheckedCopy for crate::model_check::counterexample::TemporalCounterexample<T>
where
    T: fsl_eval::simulation::SubjectTransition,
{
    fn fixture_copy(&self) -> Self {
        let context = FixtureContext::new();
        self.copy_within(context.bounds(), context.storage())
            .unwrap_or_else(|stop| {
                panic!("fixture temporal counterexample copies within limits: {stop:?}")
            })
    }
}

impl FixtureCheckedCopy for crate::witness::WitnessValue {
    fn fixture_copy(&self) -> Self {
        let context = FixtureContext::new();
        self.checked_copy(context.bounds(), context.storage())
            .unwrap_or_else(|stop| {
                panic!("fixture witness value {self:?} copies within limits: {stop:?}")
            })
    }
}

impl FixtureCheckedCopy for crate::result::SeparatingWitnessRecord {
    fn fixture_copy(&self) -> Self {
        use crate::result::DecidingElement;

        let context = FixtureContext::new();
        let copy_value = |value: &filament_exact::Value, name: &str| {
            value
                .checked_copy(context.bounds(), context.storage())
                .unwrap_or_else(|stop| {
                    panic!("fixture separating witness {name} copies within limits: {stop:?}")
                })
        };
        let operands = match &self.operands {
            Some([left, right]) => Some([
                copy_value(left, "left operand"),
                copy_value(right, "right operand"),
            ]),
            None => None,
        };
        let deciding_element = match &self.deciding_element {
            DecidingElement::Value(value) => {
                DecidingElement::Value(copy_value(value, "deciding element"))
            }
            DecidingElement::Protocol(text) => DecidingElement::Protocol(text.clone()),
        };

        Self {
            quantifier: self.quantifier.clone(),
            deciding_comparison: self.deciding_comparison.clone(),
            operands,
            decision_path: self.decision_path.clone(),
            deciding_element,
            index: self.index,
            value_path: fixture_value_path_copy(
                &self.value_path,
                context.bounds(),
                context.storage(),
            ),
            trace_position: self.trace_position.clone(),
        }
    }
}

impl FixtureCheckedCopy for RuntimeValuePath {
    fn fixture_copy(&self) -> Self {
        let context = FixtureContext::new();
        fixture_value_path_copy(self, context.bounds(), context.storage())
    }
}

#[track_caller]
fn fixture_value_path_copy(
    path: &RuntimeValuePath,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> RuntimeValuePath {
    use filament_semantic_value::value_path::ValuePathStep;

    let mut steps = Vec::new();
    steps
        .try_reserve_exact(path.steps.len())
        .unwrap_or_else(|error| {
            panic!("fixture separating witness value path steps reserve succeeds: {error}")
        });
    for step in &path.steps {
        steps.push(match step {
            ValuePathStep::Field(name) => ValuePathStep::Field(name.clone()),
            ValuePathStep::OptionValue => ValuePathStep::OptionValue,
            ValuePathStep::Member(name) => ValuePathStep::Member(name.clone()),
            ValuePathStep::Index(index) => ValuePathStep::Index(*index),
            ValuePathStep::MapKey(value) => {
                ValuePathStep::MapKey(value.checked_copy(bounds, storage).unwrap_or_else(|stop| {
                    panic!("fixture separating witness map key copies within limits: {stop:?}")
                }))
            }
            ValuePathStep::Reference(reference) => ValuePathStep::Reference(reference.clone()),
        });
    }
    RuntimeValuePath {
        observation: path.observation.clone(),
        subject: path.subject.clone(),
        steps,
    }
}

/// Add two rationals through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_add(&fixture_rational(1, 2), &fixture_rational(1, 2)).fixture_to_string(), "1/1");
/// ```
#[track_caller]
pub fn fixture_add(left: &Rational, right: &Rational) -> Rational {
    rational_operation(RationalArithmetic::Add(left, right), "addition")
}

/// Subtract two rationals through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_sub(&fixture_rational(3, 2), &fixture_rational(1, 2)).fixture_to_string(), "1/1");
/// ```
#[track_caller]
pub fn fixture_sub(left: &Rational, right: &Rational) -> Rational {
    rational_operation(RationalArithmetic::Subtract(left, right), "subtraction")
}

/// Multiply two rationals through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_mul(&fixture_rational(2, 3), &fixture_rational(3, 4)).fixture_to_string(), "1/2");
/// ```
#[track_caller]
pub fn fixture_mul(left: &Rational, right: &Rational) -> Rational {
    rational_operation(RationalArithmetic::Multiply(left, right), "multiplication")
}

/// Negate a rational through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert_eq!(fixture_neg(&fixture_rational(1, 2)).fixture_to_string(), "-1/2");
/// ```
#[track_caller]
pub fn fixture_neg(value: &Rational) -> Rational {
    rational_operation(RationalArithmetic::Negate(value), "negation")
}

/// Compare rationals through the bounded kernel API.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert!(fixture_less(&fixture_rational(1, 3), &fixture_rational(1, 2)));
/// ```
#[track_caller]
pub fn fixture_less(left: &Rational, right: &Rational) -> bool {
    use filament_exact::{order_numbers, OrderedOperands, OrderingOperator};
    let context = FixtureContext::new();
    match order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Rationals(left, right),
        context.bounds(),
        context.storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("fixture rational comparison completes: {stop:?}"),
    }
}

#[cfg(test)]
mod fixture_helper_tests {
    use super::{
        fixture_add, fixture_integer_power_of_two, fixture_integer_value, fixture_less,
        fixture_rational, fixture_value_equal, FixtureCheckedCopy, FixtureNumberExt,
    };

    #[test]
    fn fixture_numbers_use_bounded_construction_and_arithmetic() {
        let half = fixture_rational(1, 2);
        assert_eq!(fixture_add(&half, &half).fixture_to_string(), "1/1");
        assert!(fixture_less(&fixture_rational(1, 3), &half));
        assert_eq!(
            super::fixture_integer_add(&fixture_integer_value(2), &fixture_integer_value(3))
                .fixture_to_string(),
            "5"
        );
        assert_eq!(
            fixture_integer_value(17).fixture_copy().fixture_to_string(),
            "17"
        );
        assert!(matches!(
            crate::witness::WitnessValue::Boolean(true).fixture_copy(),
            crate::witness::WitnessValue::Boolean(true)
        ));
        assert!(fixture_value_equal(
            &filament_exact::Value::Boolean(true),
            &filament_exact::Value::Boolean(true)
        ));
    }

    #[test]
    fn fixture_integer_power_of_two_uses_bounded_arithmetic() {
        assert_eq!(fixture_integer_power_of_two(0).fixture_to_string(), "1");
        assert_eq!(fixture_integer_power_of_two(5).fixture_to_string(), "32");
    }
}

#[track_caller]
fn rational_operation(operation: RationalArithmetic<'_>, name: &str) -> Rational {
    let context = FixtureContext::new();
    match filament_exact::evaluate_rational_arithmetic(
        operation,
        None,
        context.bounds(),
        context.storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("fixture rational {name} completes: {stop:?}"),
    }
}

#[track_caller]
fn integer_operation(operation: IntegerArithmetic<'_>, name: &str) -> Integer {
    let context = FixtureContext::new();
    integer_operation_with_context(operation, &context, name)
}

#[track_caller]
fn integer_operation_with_context(
    operation: IntegerArithmetic<'_>,
    context: &FixtureContext,
    name: impl core::fmt::Display,
) -> Integer {
    match filament_exact::evaluate_integer_arithmetic(
        operation,
        None,
        context.bounds(),
        context.storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("fixture integer {name} completes: {stop:?}"),
    }
}

#[track_caller]
fn number_less(operands: filament_exact::OrderedOperands<'_>) -> bool {
    use filament_exact::{order_numbers, OrderingOperator};
    let context = FixtureContext::new();
    match order_numbers(
        OrderingOperator::Less,
        operands,
        context.bounds(),
        context.storage(),
    ) {
        Outcome::Completed(value) => value,
        Outcome::Stopped(stop) => panic!("fixture number comparison completes: {stop:?}"),
    }
}

/// The one import for bounded fixture contexts, exact numbers and checked copies.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// let half = fixture_rational(1, 2);
/// assert_eq!(fixture_add(&half, &half).fixture_to_string(), "1/1");
/// ```
pub mod prelude {
    pub use super::{
        fixture_add, fixture_integer, fixture_integer_add, fixture_integer_less,
        fixture_integer_mul, fixture_integer_neg, fixture_integer_power_of_two,
        fixture_integer_sub, fixture_integer_value, fixture_less, fixture_mul, fixture_neg,
        fixture_path_equal, fixture_rational, fixture_sub, fixture_value_equal, scalar_limits,
        FixtureCheckedCopy, FixtureContext, FixtureNumberExt,
    };
    pub use filament_exact::{Cancel, CancelCause, Stop, ValueLimits};
    pub use std::num::NonZeroUsize;
}

/// Finite scalar budgets used by the shared replay test fixtures.
///
/// ```
/// use fsl_replay_base::test_support::prelude::*;
/// assert!(scalar_limits().integer_bits > 0);
/// ```
pub const fn scalar_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 65_536,
        decimal_digits: 65_536,
        scale_expansion: 65_536,
        text_input_bytes: 1_048_576,
        text_scalars: 1_048_576,
        normalized_scalars: 18_874_368,
        unit_edges: 65_536,
        value_occurrences: 1_000_000,
    }
}

/// The linked invocation and pre-snapshot documents required by function
/// replay fixtures that select an observed source value.
pub fn function_source_documents(
    invocation: &InvocationDocumentRef,
    observation: &ObservationIdentity,
) -> Vec<Vec<u8>> {
    let invocation_document = serde_json::json!({
        "format": "filament.state.invocation/v1",
        "identity": {
            "authority": invocation.authority,
            "identity": invocation.identity,
        },
        "context": "ix://test/fixture/Context",
        "operation": "run",
        "self": {"population": "ix://test/fixture/items", "key": "item"},
        "pre": {"identity": {
            "authority": observation.authority,
            "identity": observation.identity,
        }},
        "post": {"identity": {
            "authority": observation.authority,
            "identity": "ix://test/post-snapshot",
        }},
        "parameters": {},
        "result": null,
        "created": [],
        "deleted": [],
    });
    let snapshot_document = serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": observation.authority,
            "identity": observation.identity,
        },
        "observation": "pre",
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [],
    });

    vec![
        serde_json::to_vec(&invocation_document).expect("the invocation fixture serializes"),
        serde_json::to_vec(&snapshot_document).expect("the pre-snapshot fixture serializes"),
    ]
}

/// A structural node identity for a test fixture, distinct per `fill`.
pub fn fixture_node(fill: u8) -> filament_exact::NodeKey {
    fixture_key(
        "fixture",
        vec![filament_exact::PathSegment::Text(fill.to_string())],
        0,
    )
}

/// A structural node identity under the fixture limits.
pub fn fixture_key(
    package: &str,
    path: Vec<filament_exact::PathSegment>,
    ordinal: u64,
) -> filament_exact::NodeKey {
    let (bounds, storage) = crate::shared_wire::serde_context();
    filament_exact::NodeKey::construct(package.to_owned(), path, ordinal, bounds, storage)
        .expect("a fixture node is admissible")
}

/// An occurrence origin under the fixture limits.
pub fn fixture_origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let (bounds, storage) = crate::shared_wire::serde_context();
    let role = filament_exact::Role::construct(role.to_owned(), bounds, storage)
        .expect("a fixture role is admissible");
    filament_exact::Origin::construct(role, ordinal, bounds, storage)
        .expect("a fixture origin is admissible")
}

/// A parameter node's transcript name.
pub fn pn(node: &filament_exact::NodeKey) -> String {
    let (bounds, storage) = crate::shared_wire::serde_context();
    crate::witness_entry_name::witness_entry_name(node, bounds, storage).expect("a node spells")
}

/// The admitted node identity of a checked node reference.
pub fn adm(reference: &fsl_semantics::check::NodeRef) -> filament_exact::NodeKey {
    reference
        .admitted()
        .expect("a checked reference is admitted")
        .clone()
}

/// A universe identity for a test fixture, distinct per `fill`.
pub fn fixture_universe(fill: u8) -> filament_exact::UniverseId {
    let (bounds, storage) = crate::shared_wire::serde_context();
    filament_exact::UniverseId::construct(fixture_node(fill), bounds, storage)
        .expect("a fixture universe is admissible")
}

/// An effective declaration identity for a test fixture, distinct per `fill`.
pub fn fixture_effective(fill: u8) -> filament_exact::EffectiveId {
    let (bounds, storage) = crate::shared_wire::serde_context();
    let original = filament_exact::OriginalDeclarationKey::construct(
        "fixture".to_owned(),
        format!("node{fill}"),
        bounds,
        storage,
    )
    .expect("a fixture declaration key is admissible");
    filament_exact::EffectiveId::construct(None, original, bounds, storage)
        .expect("a fixture effective id is admissible")
}

/// The invocation document reference of a function replay fixture.
pub fn test_invocation_ref() -> InvocationDocumentRef {
    InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    }
}

/// A closed recording result entry with one compensation row.
pub fn recording_result_entry() -> serde_json::Value {
    use serde_json::json;
    json!({
        "recording":{"authority":"test","identity":"recording"},
        "closure":{"state":"closed","producer":"recording","premises":[]},
        "global":{"label":"refuted","basis":"recording","complete":false},
        "obligations":[{
            "obligation":{"kind":"compensation","node":"P::Effect"},
            "verdict":"violated","cause":"missing","basis":"observed",
            "witness":[0,1,2,3],
            "attempt_outcomes":[{"observation":1,"outcome":"failed"},{"observation":3,"outcome":"successful"}]
        }],
        "instance_recovery":[{"instance":{"authority":"runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"pending"}],
        "unrelated_extension":{"open":true}
    })
}

/// Check an identity fixture against the production form predicate.
pub fn is_effective_form(form: &serde_json::Value) -> bool {
    crate::identity::is_effective_form(form)
}

/// The reduced rational `numerator / denominator` under the fixture limits.
#[track_caller]
pub fn fixture_rational<N, D>(numerator: N, denominator: D) -> filament_exact::Rational
where
    N: Into<i128>,
    D: Into<i128>,
{
    let context = FixtureContext::new();
    let numerator = filament_exact::Integer::from(numerator.into());
    let denominator = filament_exact::Integer::from(denominator.into());
    filament_exact::Rational::from_parts(
        &numerator,
        &denominator,
        context.bounds(),
        context.storage(),
    )
    .unwrap_or_else(|stop| {
        panic!("fixture rational {numerator:?}/{denominator:?} is admissible: {stop:?}")
    })
}

/// The shared retained rational `numerator / denominator` under the fixture limits.
pub fn fixture_boxed_rational(
    numerator: u64,
    denominator: u64,
) -> filament_exact::StorageBox<filament_exact::Rational> {
    let (bounds, storage) = crate::shared_wire::serde_context();
    filament_exact::StorageBox::admitted(fixture_rational(numerator, denominator), bounds, storage)
        .expect("a fixture rational box is admissible")
}

/// The value bounds every replay unit-test fixture runs under.
pub fn fixture_bounds() -> &'static filament_exact::Bounds {
    &crate::shared_wire::serde_context().0
}

/// The byte owner every replay unit-test fixture reserves from.
pub fn fixture_storage() -> &'static filament_exact::StorageBudget {
    &crate::shared_wire::serde_context().1
}

/// A lexical identifier under the fixture limits.
#[track_caller]
pub fn fixture_identifier(text: &str) -> filament_exact::Identifier {
    filament_exact::Identifier::construct(text.to_owned(), fixture_bounds(), fixture_storage())
        .expect("a fixture identifier is admissible")
}

/// The integer a canonical decimal `text` spells, under the fixture limits.
#[track_caller]
pub fn fixture_integer(text: &str) -> filament_exact::Integer {
    filament_exact::Integer::parse_canonical(text, fixture_bounds(), fixture_storage())
        .expect("a fixture integer is admissible")
}

/// An object reference under the fixture limits.
pub fn fixture_object_reference(
    universe: filament_exact::UniverseId,
    object_type: filament_exact::EffectiveId,
    identity: &str,
) -> filament_exact::ObjectReference {
    let object = filament_exact::ObjectId::construct(
        identity.to_owned(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a fixture object identity is admissible");
    filament_exact::ObjectReference::construct(
        universe,
        object_type,
        object,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a fixture object reference is admissible")
}

/// A whole-number terminal rational under the fixture limits.
pub fn fixture_exact(value: i64) -> crate::result::terminal_data::ExactRational {
    crate::result::terminal_data::ExactRational::new(
        fixture_rational(i128::from(value.unsigned_abs()), 1_i128),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a fixture terminal rational is admissible")
}
