// SPDX-License-Identifier: AGPL-3.0-or-later
//! The execution of one EN-5 item (FR-203).
//!
//! One [`ItemExec`] is created per item at its route root. Product
//! construction, claim evaluation, certificate production and checking,
//! witness production and replay and undefined-path re-exploration all borrow
//! it, so the single `exact_prob.max_state_edge_visits` count is initialized
//! once and never reset between phases. The same value bounds, builder storage
//! and cancellation handle serve every value operation. A standalone check
//! creates its own.
//!
//! Every exact operation of the engine goes through the item: an operation is
//! admitted against the value bounds, polls cancellation inside, and leases
//! the storage of its result until the last owner of that result drops. A
//! retained rational is a [`Q`], which shares its lease when cloned.

use std::cell::{Ref, RefCell, RefMut};
use std::cmp::Ordering;

use filament_eval::StorageLimits;
use filament_exact::ValueLimits;
use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds,
    Cancel, DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain,
    OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic, Stop, StorageBox,
    StorageBudget,
};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::exec::Exec as RouteExec;
use fsl_foundation::stop_record::{NotAStop, StopRecord};
use fsl_replay_base::limits::model_check_limits::ExactProbLimits;
use ix_trace_rs::implements;

/// The setting that raises the item-wide state and edge visit count.
pub const MAX_STATE_EDGE_VISITS: &str = "exact_prob.max_state_edge_visits";

/// A retained exact rational: one shared, leased allocation. Cloning shares
/// the allocation and its lease without allocating.
pub type Q = StorageBox<Rational>;

/// A retained scheduled identity: shared, leased, cloned without allocating.
pub type Sid = StorageBox<fsl_eval::simulation::model::ScheduledIdentity>;

/// Retained drawn or random values, shared like [`Q`].
pub type Values = StorageBox<Vec<filament_exact::Value>>;

/// A retained list of named reward values, shared like [`Q`].
pub type Rewards = StorageBox<Vec<(filament_exact::Identifier, filament_exact::Value)>>;

/// A kernel operation of the item that did not complete.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum Fail {
    /// A value limit, storage bound, deadline or cancellation: a stop, never
    /// a verdict.
    #[error("the item stopped: {0:?}")]
    Stopped(Box<StopRecord>),
    /// A semantic refusal or a physical allocation failure, which has no stop
    /// record.
    #[error("kernel refusal: {0:?}")]
    Kernel(Box<Stop>),
}

/// The item-wide execution context: the evaluation context of the route root,
/// its value bounds and builder storage, and the one cumulative state and edge
/// visit bound.
pub struct ItemExec<'a> {
    ctx: RefCell<EvalContext<'a>>,
    route: RouteExec<'a>,
    bounds: &'a Bounds,
    storage: StorageBudget,
    max_state_edge_visits: u64,
    evidence_mode: EvidenceMode,
}

impl<'a> ItemExec<'a> {
    /// Wrap the route root of one item with its state and edge visit bound.
    #[must_use]
    pub fn new(ctx: EvalContext<'a>, max_state_edge_visits: u64) -> Self {
        Self::with_evidence_mode(ctx, max_state_edge_visits, EvidenceMode::Checked)
    }

    /// Wrap the item route root with its requested evidence policy.
    #[must_use]
    pub fn with_evidence_mode(
        ctx: EvalContext<'a>,
        max_state_edge_visits: u64,
        evidence_mode: EvidenceMode,
    ) -> Self {
        let route = RouteExec::route_root(ctx.bounds(), ctx.route().storage().clone());
        Self {
            bounds: ctx.bounds(),
            storage: ctx.builder().clone(),
            ctx: RefCell::new(ctx),
            route,
            max_state_edge_visits,
            evidence_mode,
        }
    }

    /// Whether the caller opted into portable evidence for the item.
    #[must_use]
    pub const fn evidence_mode(&self) -> EvidenceMode {
        self.evidence_mode
    }

    /// The evaluation context, borrowed shared for a single evaluator call.
    #[must_use]
    pub fn ctx(&self) -> Ref<'_, EvalContext<'a>> {
        self.ctx.borrow()
    }

    /// The evaluation context, borrowed exclusively for an evaluator entry.
    /// Hold it only across the one call that needs it.
    #[must_use]
    pub fn ctx_mut(&self) -> RefMut<'_, EvalContext<'a>> {
        self.ctx.borrow_mut()
    }

    /// The value bounds, shared by every value operation of the item.
    #[must_use]
    pub const fn bounds(&self) -> &'a Bounds {
        self.bounds
    }

    /// The route's stop recorder and visit counters, copied from the route
    /// root so metadata reads never borrow the evaluator context.
    #[must_use]
    pub const fn route(&self) -> &RouteExec<'a> {
        &self.route
    }

    /// The original cancellation handle.
    #[must_use]
    pub fn cancel(&self) -> &'a Cancel {
        self.bounds.cancel()
    }

    /// The item's builder storage: reservations against it are leased until
    /// their owner drops.
    #[must_use]
    pub const fn storage(&self) -> &StorageBudget {
        &self.storage
    }

    /// The portable stop record of a kernel `stop` raised in this item.
    ///
    /// # Errors
    ///
    /// [`NotAStop`] for a semantic refusal or a physical failure.
    pub fn stop_record(&self, stop: Stop) -> Result<Box<StopRecord>, NotAStop> {
        self.route.stop_record(stop)
    }

    /// A kernel stop as the failure that carries its record.
    #[must_use]
    pub fn fail(&self, stop: Stop) -> Fail {
        match self.stop_record(stop) {
            Ok(record) => Fail::Stopped(record),
            Err(NotAStop(stop)) => Fail::Kernel(Box::new(stop)),
        }
    }

    /// A kernel result as a value, or its stop as a [`Fail`].
    ///
    /// # Errors
    ///
    /// The stop, with its record.
    pub fn kernel<T>(&self, result: Result<T, Stop>) -> Result<T, Fail> {
        result.map_err(|stop| self.fail(stop))
    }

    /// A kernel outcome as a value, or the stop that ended it as a [`Fail`].
    ///
    /// # Errors
    ///
    /// The stop, with its record.
    pub fn finish<T>(&self, outcome: Outcome<T>) -> Result<T, Fail> {
        match outcome {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(self.fail(stop)),
        }
    }

    /// Admit one state or edge visit against the item-wide count. The count is
    /// checked before the visit, so a refused visit is not taken.
    ///
    /// # Errors
    ///
    /// A `search-limit` record naming `exact_prob.max_state_edge_visits`, or a
    /// `cancelled` or `deadline` record when the caller stopped the item.
    #[implements("FR-203-AC-13", "FR-203-AC-41")]
    pub fn visit(&self) -> Result<(), Box<StopRecord>> {
        self.route.poll()?;
        self.route
            .visit(MAX_STATE_EDGE_VISITS, self.max_state_edge_visits)
    }

    /// Poll cancellation and the deadline without counting a visit.
    ///
    /// # Errors
    ///
    /// A `cancelled` or `deadline` record.
    pub fn poll(&self) -> Result<(), Box<StopRecord>> {
        self.route.poll()
    }

    /// Share `value` as one leased allocation of the item's storage.
    ///
    /// # Errors
    ///
    /// The storage stop, or cancellation.
    pub fn boxed<T>(&self, value: T) -> Result<StorageBox<T>, Fail> {
        self.kernel(StorageBox::admitted(value, self.bounds, &self.storage))
    }

    /// Retain a kernel rational as a [`Q`].
    ///
    /// # Errors
    ///
    /// As [`Self::boxed`].
    pub fn q(&self, value: Rational) -> Result<Q, Fail> {
        self.boxed(value)
    }

    /// One exact rational operation under the item's bounds.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop, or the kernel's refusal.
    pub fn rational(&self, operation: RationalArithmetic<'_>) -> Result<Q, Fail> {
        let value = self.finish(evaluate_rational_arithmetic(
            operation,
            None,
            self.bounds,
            &self.storage,
        ))?;
        self.q(value)
    }

    /// `a + b`.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn add(&self, a: &Rational, b: &Rational) -> Result<Q, Fail> {
        self.rational(RationalArithmetic::Add(a, b))
    }

    /// `a - b`.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn sub(&self, a: &Rational, b: &Rational) -> Result<Q, Fail> {
        self.rational(RationalArithmetic::Subtract(a, b))
    }

    /// `a * b`.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn mul(&self, a: &Rational, b: &Rational) -> Result<Q, Fail> {
        self.rational(RationalArithmetic::Multiply(a, b))
    }

    /// `a / b`, or `None` for a zero divisor.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn div(&self, a: &Rational, b: &Rational) -> Result<Option<Q>, Fail> {
        if b.is_zero() {
            self.bounds.poll().map_err(|stop| self.fail(stop))?;
            return Ok(None);
        }
        self.rational(RationalArithmetic::Divide(a, b)).map(Some)
    }

    /// `-a`.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn neg(&self, a: &Rational) -> Result<Q, Fail> {
        self.rational(RationalArithmetic::Negate(a))
    }

    /// `numerator / denominator`, reduced. A zero denominator is the kernel's
    /// semantic refusal.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn ratio(&self, numerator: &Integer, denominator: &Integer) -> Result<Q, Fail> {
        let value = self.kernel(Rational::from_parts(
            numerator,
            denominator,
            self.bounds,
            &self.storage,
        ))?;
        self.q(value)
    }

    /// The whole number `value` as a rational.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn from_integer(&self, value: &Integer) -> Result<Q, Fail> {
        self.ratio(value, &Integer::one())
    }

    /// The small whole number `value` as a rational.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn integer(&self, value: i64) -> Result<Q, Fail> {
        self.from_integer(&Integer::from(value))
    }

    /// The rational `numerator / denominator` of two small integers.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`]; a zero denominator is the kernel's refusal.
    pub fn small(&self, numerator: i64, denominator: i64) -> Result<Q, Fail> {
        self.ratio(&Integer::from(numerator), &Integer::from(denominator))
    }

    /// Zero.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn zero(&self) -> Result<Q, Fail> {
        self.integer(0)
    }

    /// One.
    ///
    /// # Errors
    ///
    /// As [`Self::rational`].
    pub fn one(&self) -> Result<Q, Fail> {
        self.integer(1)
    }

    /// The exact order of `a` and `b`.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop.
    pub fn cmp(&self, a: &Rational, b: &Rational) -> Result<Ordering, Fail> {
        if a == b {
            self.bounds.poll().map_err(|stop| self.fail(stop))?;
            return Ok(Ordering::Equal);
        }
        let less = self.finish(order_numbers(
            OrderingOperator::Less,
            OrderedOperands::Rationals(a, b),
            self.bounds,
            &self.storage,
        ))?;
        Ok(if less {
            Ordering::Less
        } else {
            Ordering::Greater
        })
    }

    /// `a < b`.
    ///
    /// # Errors
    ///
    /// As [`Self::cmp`].
    pub fn lt(&self, a: &Rational, b: &Rational) -> Result<bool, Fail> {
        Ok(self.cmp(a, b)?.is_lt())
    }

    /// `a <= b`.
    ///
    /// # Errors
    ///
    /// As [`Self::cmp`].
    pub fn le(&self, a: &Rational, b: &Rational) -> Result<bool, Fail> {
        Ok(self.cmp(a, b)?.is_le())
    }

    /// `a > b`.
    ///
    /// # Errors
    ///
    /// As [`Self::cmp`].
    pub fn gt(&self, a: &Rational, b: &Rational) -> Result<bool, Fail> {
        Ok(self.cmp(a, b)?.is_gt())
    }

    /// `a >= b`.
    ///
    /// # Errors
    ///
    /// As [`Self::cmp`].
    pub fn ge(&self, a: &Rational, b: &Rational) -> Result<bool, Fail> {
        Ok(self.cmp(a, b)?.is_ge())
    }

    /// The smaller of `a` and `b`, shared.
    ///
    /// # Errors
    ///
    /// As [`Self::cmp`].
    pub fn min(&self, a: &Q, b: &Q) -> Result<Q, Fail> {
        Ok(if self.le(a, b)? { a.clone() } else { b.clone() })
    }

    /// The larger of `a` and `b`, shared.
    ///
    /// # Errors
    ///
    /// As [`Self::cmp`].
    pub fn max(&self, a: &Q, b: &Q) -> Result<Q, Fail> {
        Ok(if self.ge(a, b)? { a.clone() } else { b.clone() })
    }

    /// One exact integer operation under the item's bounds.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop.
    pub fn integer_arithmetic(&self, operation: IntegerArithmetic<'_>) -> Result<Integer, Fail> {
        self.finish(evaluate_integer_arithmetic(
            operation,
            None,
            self.bounds,
            &self.storage,
        ))
    }

    /// A copy of `value` admitted against the item's bounds and storage.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop.
    pub fn copy_integer(&self, value: &Integer) -> Result<Integer, Fail> {
        self.kernel(value.checked_copy(self.bounds, &self.storage))
    }

    /// A copy of `value` admitted against the item's bounds and storage.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop.
    pub fn copy(&self, value: &Rational) -> Result<Q, Fail> {
        let copy = self.kernel(value.checked_copy(self.bounds, &self.storage))?;
        self.q(copy)
    }

    /// The floor quotient and remainder of `dividend / divisor`.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop, or the kernel's refusal of a
    /// zero divisor.
    pub fn floor_div_mod(
        &self,
        dividend: &Integer,
        divisor: &Integer,
    ) -> Result<(Integer, Integer), Fail> {
        let member = |member| {
            self.finish(divide(
                DivisionProfile::Floor,
                member,
                dividend,
                divisor,
                &IntegerDomain::Mathematical,
                self.bounds,
                &self.storage,
            ))
        };
        Ok((
            member(DivisionMember::Quotient)?,
            member(DivisionMember::Remainder)?,
        ))
    }

    /// The canonical decimal text of `value`, admitted against the item.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop.
    pub fn integer_text(&self, value: &Integer) -> Result<filament_exact::DecimalText, Fail> {
        self.kernel(value.to_decimal_text(self.bounds, &self.storage))
    }

    /// The integer of a canonical decimal spelling, admitted against the item.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop, or the semantic refusal of a
    /// non-canonical spelling.
    pub fn parse_integer(&self, spelling: &str) -> Result<Integer, Fail> {
        self.kernel(Integer::parse_canonical(
            spelling,
            self.bounds,
            &self.storage,
        ))
    }
}

/// Whether `value` is above zero.
#[must_use]
pub fn is_positive(value: &Rational) -> bool {
    !value.is_zero() && !value.numerator().is_negative()
}

/// Whether `value` is below zero.
#[must_use]
pub fn is_negative(value: &Rational) -> bool {
    !value.is_zero() && value.numerator().is_negative()
}

/// The setting a byte stop of the item's builder storage names.
pub const STORAGE_SETTING: &str = "exact_prob.storage_bytes";

/// The value bounds of one probability item, owned by the route root that
/// creates the item: the engine's own rational size ceiling as the integer-bit
/// limit, and the caller's cancellation handle. A standalone check builds its
/// own and so starts every count fresh.
#[derive(Debug)]
pub struct ItemBounds {
    bounds: Bounds,
    storage_bytes: u64,
    max_state_edge_visits: u64,
}

impl ItemBounds {
    /// Bound an item by `limits` and the caller's `cancel` handle.
    #[must_use]
    pub fn new(limits: &ExactProbLimits, cancel: &Cancel) -> Self {
        Self {
            bounds: Bounds::new(
                ValueLimits {
                    integer_bits: limits.max_rational_bits,
                    decimal_digits: u64::MAX,
                    scale_expansion: u64::MAX,
                    text_input_bytes: u64::MAX,
                    text_scalars: u64::MAX,
                    normalized_scalars: u64::MAX,
                    unit_edges: u64::MAX,
                    value_occurrences: u64::MAX,
                },
                cancel.clone(),
            ),
            storage_bytes: limits.document.storage_bytes,
            max_state_edge_visits: limits.max_state_edge_visits,
        }
    }

    /// The item over these bounds: its counts start at zero.
    #[must_use]
    pub fn exec(&self) -> ItemExec<'_> {
        let ctx = EvalContext::route_root(
            &self.bounds,
            StorageLimits {
                pending_bytes: self.storage_bytes,
                builder_bytes: self.storage_bytes,
            },
            StorageSettings {
                builder: STORAGE_SETTING,
                pending: STORAGE_SETTING,
            },
        );
        ItemExec::new(ctx, self.max_state_edge_visits)
    }
}

/// A stopped item carried through an error type. Two stops are equal when
/// they name the same cause, setting and bound; the position and the step
/// count are diagnostic.
#[derive(Clone, Debug, thiserror::Error)]
#[error("the item stopped: {0:?}")]
pub struct Stopped(pub Box<StopRecord>);

impl PartialEq for Stopped {
    fn eq(&self, other: &Self) -> bool {
        self.0.cause == other.0.cause
            && self.0.setting == other.0.setting
            && self.0.bound == other.0.bound
    }
}

impl Eq for Stopped {}

impl From<Box<StopRecord>> for Stopped {
    fn from(record: Box<StopRecord>) -> Self {
        Self(record)
    }
}

/// Test fixtures: an item over generous value bounds. The bounds are leaked so
/// a fixture is `'static`; a test process is short-lived.
#[cfg(any(test, feature = "test-support"))]
pub(super) mod fixture {
    use super::ItemExec;
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel, ValueLimits};
    use fsl_eval::context::{EvalContext, StorageSettings};

    /// Value limits no test model reaches.
    pub(in crate::exact_probabilistic) const LIMITS: ValueLimits = ValueLimits {
        integer_bits: 1 << 20,
        decimal_digits: 1 << 20,
        scale_expansion: 1 << 20,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 10,
        value_occurrences: 1 << 20,
    };

    /// The storage a fixture item reserves from.
    pub(in crate::exact_probabilistic) const STORAGE: StorageLimits = StorageLimits {
        pending_bytes: 1 << 30,
        builder_bytes: 1 << 30,
    };

    const SETTINGS: StorageSettings = StorageSettings {
        builder: "exact_prob.storage_bytes",
        pending: "exact_prob.storage_bytes",
    };

    /// An item with the given cancel handle and visit bound.
    pub(in crate::exact_probabilistic) fn item_with(
        cancel: Cancel,
        max_state_edge_visits: u64,
    ) -> ItemExec<'static> {
        let bounds: &'static Bounds = Box::leak(Box::new(Bounds::new(LIMITS, cancel)));
        ItemExec::new(
            EvalContext::route_root(bounds, STORAGE, SETTINGS),
            max_state_edge_visits,
        )
    }

    /// An item no test model exhausts.
    pub(in crate::exact_probabilistic) fn item() -> ItemExec<'static> {
        item_with(Cancel::new(), u64::MAX)
    }

    /// A leaked item with the given cancel handle, visit bound and
    /// integer-bit value limit. A view opened with `admission` borrows the
    /// item for its own lifetime, so a test that opens one needs the item
    /// `'static`.
    pub(in crate::exact_probabilistic) fn shared_with(
        cancel: Cancel,
        max_state_edge_visits: u64,
        integer_bits: u64,
    ) -> &'static ItemExec<'static> {
        let bounds: &'static Bounds = Box::leak(Box::new(Bounds::new(
            ValueLimits {
                integer_bits,
                ..LIMITS
            },
            cancel,
        )));
        Box::leak(Box::new(ItemExec::new(
            EvalContext::route_root(bounds, STORAGE, SETTINGS),
            max_state_edge_visits,
        )))
    }

    /// A lexical identifier admitted under `item`.
    pub(in crate::exact_probabilistic) fn identifier(
        item: &ItemExec<'_>,
        text: &str,
    ) -> filament_exact::Identifier {
        item.kernel(filament_exact::Identifier::construct(
            text.to_owned(),
            item.bounds(),
            item.storage(),
        ))
        .expect("a fixture identifier is lexical")
    }

    /// A structural fixture node identity named by `seed`.
    pub(in crate::exact_probabilistic) fn node_key(
        item: &ItemExec<'_>,
        seed: &str,
    ) -> filament_exact::NodeKey {
        item.kernel(filament_exact::NodeKey::construct(
            "fixture".to_owned(),
            vec![filament_exact::PathSegment::Text(seed.to_owned())],
            0,
            item.bounds(),
            item.storage(),
        ))
        .expect("a fixture node identity is well formed")
    }

    /// A structural fixture object reference: universe and effective type
    /// named by `seed`, and the object identity `object`.
    pub(in crate::exact_probabilistic) fn object_reference(
        item: &ItemExec<'_>,
        seed: &str,
        object: &str,
    ) -> filament_exact::ObjectReference {
        let universe = item
            .kernel(filament_exact::UniverseId::construct(
                node_key(item, seed),
                item.bounds(),
                item.storage(),
            ))
            .expect("a fixture universe");
        let original = item
            .kernel(filament_exact::OriginalDeclarationKey::construct(
                "fixture".to_owned(),
                seed.to_owned(),
                item.bounds(),
                item.storage(),
            ))
            .expect("a fixture declaration");
        let effective = item
            .kernel(filament_exact::EffectiveId::construct(
                None,
                original,
                item.bounds(),
                item.storage(),
            ))
            .expect("a fixture effective type");
        let object = item
            .kernel(filament_exact::ObjectId::construct(
                object.to_owned(),
                item.bounds(),
                item.storage(),
            ))
            .expect("a fixture object identity");
        item.kernel(filament_exact::ObjectReference::construct(
            universe,
            effective,
            object,
            item.bounds(),
            item.storage(),
        ))
        .expect("a fixture object reference")
    }

    /// A leaked item no scenario exhausts, stopped only by `cancel`.
    pub(in crate::exact_probabilistic) fn shared(cancel: Cancel) -> &'static ItemExec<'static> {
        shared_with(cancel, u64::MAX, LIMITS.integer_bits)
    }
}

#[cfg(test)]
mod tests {
    use super::fixture::item_with;
    use super::MAX_STATE_EDGE_VISITS;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    #[trace("FR-203-AC-13")]
    #[test]
    fn visits_up_to_the_bound_pass_and_one_over_stops_with_a_search_limit() {
        let item = item_with(Cancel::new(), 3);
        for _ in 0..3 {
            item.visit().expect("a visit within the bound");
        }
        let record = item
            .visit()
            .expect_err("the fourth visit exceeds the bound");
        assert_eq!(record.cause, StopCause::SearchLimit);
        assert_eq!(record.setting, Some(MAX_STATE_EDGE_VISITS));
        assert_eq!(record.bound, Some(3));
    }

    #[trace("FR-203-AC-41")]
    #[test]
    fn a_cancel_or_deadline_is_a_stop_never_a_search_limit() {
        for (cause, expected) in [
            (CancelCause::Requested, StopCause::Cancelled),
            (CancelCause::Deadline, StopCause::Deadline),
        ] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let item = item_with(cancel, u64::MAX);
            assert_eq!(item.visit().expect_err("stopped").cause, expected);
            assert_eq!(item.poll().expect_err("stopped").cause, expected);
        }
    }

    #[trace("FR-203-AC-13")]
    #[test]
    fn one_count_is_shared_by_every_borrower_of_the_item() {
        let item = item_with(Cancel::new(), 2);
        item.visit().expect("first phase");
        item.visit().expect("second phase");
        assert_eq!(
            item.visit()
                .expect_err("a later phase finds the count spent")
                .cause,
            StopCause::SearchLimit
        );
    }
}
