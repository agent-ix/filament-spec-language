// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bounds and counting context of one hybrid replay or certificate check
//! (FR-751, FR-203).
//!
//! A check starts its own [`Exec`], so its counts are fresh: the boxes,
//! constraints and witness evaluations it visits are its own, never a share of
//! a caller's total. A reached count stops the check with the common stop
//! record; it is never a rejection and never a verdict. A cancel or deadline
//! is polled inside arithmetic and stops the check the same way.

use std::cell::Cell;

use filament_exact::{
    Bounds, Cancel, Integer, Needed, Rational, RationalArithmetic, Stop, StorageBudget,
    StorageClass, ValueLimits,
};
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::stop_record::{RoutePosition, StopRecord};

use super::HybridReplayRefusal;

/// The setting that bounds checked boxes.
pub const MAX_BOXES: &str = "hybrid.max_boxes";
/// The setting that bounds checked constraints.
pub const MAX_CONSTRAINTS: &str = "hybrid.max_constraints";
/// The setting that bounds witness evaluations.
pub const MAX_WITNESSES: &str = "hybrid.max_witnesses";
/// The setting that bounds the bits of an exact coefficient.
pub const MAX_COEFFICIENT_BITS: &str = "hybrid.max_coefficient_bits";
/// The setting that bounds the steps of static and exact trace replay.
pub const MAX_REPLAY_STEPS: &str = "hybrid.max_replay_steps";
/// The setting a byte stop of a hybrid check names.
const STORAGE_SETTING: &str = "storage.hybrid_bytes";
/// Working bytes a hybrid check may hold live.
const WORKSPACE_BYTES: u64 = 1 << 30;

/// The caller's finite counts and size cap for a certificate check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HybridCheckLimits {
    /// `hybrid.max_boxes`.
    pub max_boxes: u64,
    /// `hybrid.max_constraints`.
    pub max_constraints: u64,
    /// `hybrid.max_witnesses`.
    pub max_witnesses: u64,
    /// `hybrid.max_coefficient_bits`.
    pub max_coefficient_bits: u64,
}

fn value_limits(coefficient_bits: u64) -> ValueLimits {
    ValueLimits {
        integer_bits: coefficient_bits,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
    }
}

/// The bounds a certificate check runs under: its counts, its coefficient size
/// cap and the caller's cancellation handle. The check counts from zero.
#[derive(Clone, Debug)]
pub struct HybridCheckBounds {
    limits: HybridCheckLimits,
    bounds: Bounds,
    storage: StorageBudget,
}

impl HybridCheckBounds {
    /// Bound a check by `limits` and the caller's `cancel` handle.
    #[must_use]
    pub fn new(limits: HybridCheckLimits, cancel: Cancel) -> Self {
        Self {
            limits,
            bounds: Bounds::new(value_limits(limits.max_coefficient_bits), cancel),
            storage: StorageBudget::new(StorageClass::Workspace, WORKSPACE_BYTES),
        }
    }

    /// The counts and size cap.
    #[must_use]
    pub const fn limits(&self) -> HybridCheckLimits {
        self.limits
    }
}

/// The bounds a static or exact trace replay runs under: its step count and the
/// caller's cancellation handle. The replay counts from zero.
#[derive(Clone, Debug)]
pub struct HybridReplayBounds {
    steps: u64,
    bounds: Bounds,
    storage: StorageBudget,
}

impl HybridReplayBounds {
    /// Bound a replay by `steps` visits and the caller's `cancel` handle.
    #[must_use]
    pub fn new(steps: u64, cancel: Cancel) -> Self {
        Self {
            steps,
            bounds: Bounds::new(value_limits(u64::MAX), cancel),
            storage: StorageBudget::new(StorageClass::Workspace, WORKSPACE_BYTES),
        }
    }
}

/// How one context counts the visits its steps make.
#[derive(Clone, Copy, Debug)]
enum Counting {
    /// Static and exact replay: every step is one visit under one bound.
    Replay { steps: u64 },
    /// A certificate check: the boxes, constraints and witnesses it names are
    /// counted by the callers that visit them; a step only polls.
    Check(HybridCheckLimits),
}

/// The context of one hybrid replay or certificate check.
pub struct HybridCheck<'a> {
    exec: Exec<'a>,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    counting: Counting,
    boxes: Cell<u64>,
    constraints: Cell<u64>,
    witnesses: Cell<u64>,
}

fn stopped(record: Box<StopRecord>) -> HybridReplayRefusal {
    HybridReplayRefusal::Stopped { stop: record }
}

fn kernel_stop(exec: &Exec<'_>, stop: Stop) -> HybridReplayRefusal {
    match exec.stop_record(stop) {
        Ok(record) => stopped(record),
        Err(not_a_stop) => HybridReplayRefusal::Arithmetic(not_a_stop.0),
    }
}

impl<'a> HybridCheck<'a> {
    /// Start a replay with its own counts.
    #[must_use]
    pub fn replay(bounds: &'a HybridReplayBounds) -> Self {
        Self::start(
            &bounds.bounds,
            &bounds.storage,
            Counting::Replay {
                steps: bounds.steps,
            },
        )
    }

    /// Start a certificate check with its own counts.
    #[must_use]
    pub fn certificate(bounds: &'a HybridCheckBounds) -> Self {
        Self::start(
            &bounds.bounds,
            &bounds.storage,
            Counting::Check(bounds.limits),
        )
    }

    fn start(bounds: &'a Bounds, storage: &'a StorageBudget, counting: Counting) -> Self {
        let owner = StorageOwner::new(storage.clone(), STORAGE_SETTING);
        Self {
            exec: Exec::route_root(bounds, owner),
            bounds,
            storage,
            counting,
            boxes: Cell::new(0),
            constraints: Cell::new(0),
            witnesses: Cell::new(0),
        }
    }

    /// Poll the caller's cancellation and deadline.
    ///
    /// # Errors
    ///
    /// [`HybridReplayRefusal::Stopped`] with a `cancelled` or `deadline` record.
    pub fn poll(&self) -> Result<(), HybridReplayRefusal> {
        self.exec.poll().map_err(stopped)
    }

    /// One replay step: polls, and counts a visit under the replay bound.
    /// In a certificate check a step only polls.
    ///
    /// # Errors
    ///
    /// A stop record for a cancel, a deadline or the reached step bound.
    pub(crate) fn visit(&self) -> Result<(), HybridReplayRefusal> {
        self.poll()?;
        match self.counting {
            Counting::Replay { steps } => self.exec.visit(MAX_REPLAY_STEPS, steps).map_err(stopped),
            Counting::Check(_) => Ok(()),
        }
    }

    fn count(
        &self,
        setting: &'static str,
        bound: impl FnOnce(HybridCheckLimits) -> u64,
        kind: &'static str,
        ordinal: &Cell<u64>,
    ) -> Result<(), HybridReplayRefusal> {
        self.poll()?;
        let Counting::Check(limits) = self.counting else {
            return Ok(());
        };
        self.exec.set_position(RoutePosition {
            kind,
            index: ordinal.get(),
        });
        ordinal.set(ordinal.get().saturating_add(1));
        self.exec.visit(setting, bound(limits)).map_err(stopped)
    }

    /// Visit the next certificate box (`hybrid.max_boxes`).
    ///
    /// # Errors
    ///
    /// A `search-limit` stop naming the setting, the bound and the needed count.
    pub(crate) fn visit_box(&self) -> Result<(), HybridReplayRefusal> {
        self.count(MAX_BOXES, |l| l.max_boxes, "certificate-box", &self.boxes)
    }

    /// Visit one constraint evaluation (`hybrid.max_constraints`).
    ///
    /// # Errors
    ///
    /// A `search-limit` stop naming the setting, the bound and the needed count.
    pub(crate) fn visit_constraint(&self) -> Result<(), HybridReplayRefusal> {
        self.count(
            MAX_CONSTRAINTS,
            |l| l.max_constraints,
            "certificate-constraint",
            &self.constraints,
        )
    }

    /// Visit one witness evaluation (`hybrid.max_witnesses`).
    ///
    /// # Errors
    ///
    /// A `search-limit` stop naming the setting, the bound and the needed count.
    pub(crate) fn visit_witness(&self) -> Result<(), HybridReplayRefusal> {
        self.count(
            MAX_WITNESSES,
            |l| l.max_witnesses,
            "certificate-witness",
            &self.witnesses,
        )
    }

    /// Exact `a op b` under the coefficient cap, polling the cancellation and
    /// deadline inside the arithmetic. A coefficient over the cap stops the
    /// check; it is never a verdict.
    ///
    /// # Errors
    ///
    /// A stop record for the cap, a byte bound, a cancel or a deadline; a
    /// division by zero is [`HybridReplayRefusal::Arithmetic`].
    pub(crate) fn arithmetic(
        &self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, HybridReplayRefusal> {
        match filament_exact::evaluate_rational_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ) {
            filament_exact::Outcome::Completed(value) => Ok(value),
            filament_exact::Outcome::Stopped(stop) => Err(kernel_stop(&self.exec, stop)),
        }
    }

    /// `a + b`.
    pub(crate) fn add(&self, a: &Rational, b: &Rational) -> Result<Rational, HybridReplayRefusal> {
        self.arithmetic(RationalArithmetic::Add(a, b))
    }

    /// `a - b`.
    pub(crate) fn sub(&self, a: &Rational, b: &Rational) -> Result<Rational, HybridReplayRefusal> {
        self.arithmetic(RationalArithmetic::Subtract(a, b))
    }

    /// `a * b`.
    pub(crate) fn mul(&self, a: &Rational, b: &Rational) -> Result<Rational, HybridReplayRefusal> {
        self.arithmetic(RationalArithmetic::Multiply(a, b))
    }

    /// `a / b`; a zero divisor is a refusal of the checked model.
    pub(crate) fn div(&self, a: &Rational, b: &Rational) -> Result<Rational, HybridReplayRefusal> {
        self.arithmetic(RationalArithmetic::Divide(a, b))
    }

    /// `-a`.
    pub(crate) fn neg(&self, a: &Rational) -> Result<Rational, HybridReplayRefusal> {
        self.arithmetic(RationalArithmetic::Negate(a))
    }

    /// `a / 10^exponent`, under the coefficient cap and the scale bound.
    pub(crate) fn divided_by_power_of_ten(
        &self,
        a: &Rational,
        exponent: u64,
    ) -> Result<Rational, HybridReplayRefusal> {
        self.poll()?;
        a.divided_by_power_of_ten(exponent, self.bounds, self.storage)
            .map_err(|stop| kernel_stop(&self.exec, stop))
    }

    /// The check's bounds and storage, for the wire readers and writers.
    pub(crate) fn wire(&self) -> fsl_foundation::identity_text::WireLimits<'_> {
        fsl_foundation::identity_text::WireLimits {
            bounds: self.bounds,
            storage: self.storage,
        }
    }

    /// A kernel stop met in this check, as the check's refusal: a bound,
    /// cancel or storage stop is its stop record; a semantic or physical
    /// refusal stays [`HybridReplayRefusal::Arithmetic`].
    pub(crate) fn stop(&self, stop: Stop) -> HybridReplayRefusal {
        kernel_stop(&self.exec, stop)
    }

    /// A copy of `a` under the check's bounds and storage.
    pub(crate) fn copy(&self, a: &Rational) -> Result<Rational, HybridReplayRefusal> {
        self.poll()?;
        crate::certificate::exact_ops::copy_rational(a, self).map_err(|stop| self.stop(stop))
    }

    /// A copy of `a` under the check's bounds and storage.
    pub(crate) fn copy_integer(&self, a: &Integer) -> Result<Integer, HybridReplayRefusal> {
        self.poll()?;
        crate::certificate::exact_ops::copy_integer(a, self).map_err(|stop| self.stop(stop))
    }

    /// Admit `extra` more entries of `values` against the check's storage
    /// before the vector grows.
    pub(crate) fn growth<T>(
        &self,
        values: &mut Vec<T>,
        extra: usize,
    ) -> Result<(), HybridReplayRefusal> {
        crate::certificate::exact_ops::growth(values, extra, self).map_err(|stop| self.stop(stop))
    }

    /// Run a kernel operation under the check's bounds and storage; its
    /// stop is the check's refusal.
    pub(crate) fn kernel<T>(
        &self,
        operation: impl FnOnce(&Bounds, &StorageBudget) -> Result<T, Stop>,
    ) -> Result<T, HybridReplayRefusal> {
        self.poll()?;
        operation(self.bounds, self.storage).map_err(|stop| self.stop(stop))
    }

    /// The exact rational value of a decimal representation.
    pub(crate) fn decimal(
        &self,
        value: &filament_exact::DecimalRepresentation,
    ) -> Result<Rational, HybridReplayRefusal> {
        self.poll()?;
        value
            .to_rational(self.bounds, self.storage)
            .map_err(|stop| self.stop(stop))
    }

    /// How `a` orders against `b`, under the check's bounds.
    pub(crate) fn compare(
        &self,
        a: &Rational,
        b: &Rational,
    ) -> Result<std::cmp::Ordering, HybridReplayRefusal> {
        let difference = self.sub(a, b)?;
        Ok(if difference.is_zero() {
            std::cmp::Ordering::Equal
        } else if difference.numerator().is_negative() {
            std::cmp::Ordering::Less
        } else {
            std::cmp::Ordering::Greater
        })
    }

    /// The greater of `a` and `b`, copied.
    pub(crate) fn max(&self, a: &Rational, b: &Rational) -> Result<Rational, HybridReplayRefusal> {
        if self.compare(a, b)? == std::cmp::Ordering::Less {
            self.copy(b)
        } else {
            self.copy(a)
        }
    }

    /// The lesser of `a` and `b`, copied.
    pub(crate) fn min(&self, a: &Rational, b: &Rational) -> Result<Rational, HybridReplayRefusal> {
        if self.compare(a, b)? == std::cmp::Ordering::Greater {
            self.copy(b)
        } else {
            self.copy(a)
        }
    }

    /// `|a|`.
    pub(crate) fn abs(&self, a: &Rational) -> Result<Rational, HybridReplayRefusal> {
        if a.numerator().is_negative() {
            self.neg(a)
        } else {
            self.copy(a)
        }
    }

    /// `numerator / denominator` reduced, under the coefficient cap.
    ///
    /// # Errors
    ///
    /// A stop for the cap, a byte bound, a cancel or a deadline; a zero
    /// denominator is [`HybridReplayRefusal::Arithmetic`].
    pub(crate) fn ratio(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Rational, HybridReplayRefusal> {
        self.poll()?;
        Rational::from_parts(numerator, denominator, self.bounds, self.storage)
            .map_err(|stop| kernel_stop(&self.exec, stop))
    }

    /// The rational `value / 1`.
    pub(crate) fn integer(&self, value: &Integer) -> Result<Rational, HybridReplayRefusal> {
        self.ratio(value, &Integer::one())
    }

    /// The rational `value / 1`.
    pub(crate) fn rational_i64(&self, value: i64) -> Result<Rational, HybridReplayRefusal> {
        self.integer(&Integer::from(value))
    }

    /// The rational `value / 1`.
    pub(crate) fn rational_u64(&self, value: u64) -> Result<Rational, HybridReplayRefusal> {
        self.integer(&Integer::from(value))
    }

    /// The rational `value / 1`.
    pub(crate) fn rational_usize(&self, value: usize) -> Result<Rational, HybridReplayRefusal> {
        self.integer(&Integer::from(value))
    }

    /// The greatest common divisor of two integers, never negative. The
    /// kernel offers no integer gcd, so it is read off the reduced quotient:
    /// `a / b` reduces to `(a/g) / (b/g)`, and `a` over that numerator is
    /// `±g`.
    pub(crate) fn gcd(&self, a: &Integer, b: &Integer) -> Result<Integer, HybridReplayRefusal> {
        let (a, b) = (self.integer(a)?, self.integer(b)?);
        if a.is_zero() {
            return self.copy_integer(self.abs(&b)?.numerator());
        }
        if b.is_zero() {
            return self.copy_integer(self.abs(&a)?.numerator());
        }
        let reduced = self.div(&a, &b)?;
        let divisor = self.integer(reduced.numerator())?;
        let common = self.div(&a, &divisor)?;
        self.copy_integer(self.abs(&common)?.numerator())
    }

    /// The positive rational that scales `values` to the primitive integer
    /// polynomial: the least common multiple of their denominators over the
    /// greatest common divisor of their numerators. `None` when every value is
    /// zero.
    pub(crate) fn primitive_factor<'v>(
        &self,
        values: impl IntoIterator<Item = &'v Rational>,
    ) -> Result<Option<Rational>, HybridReplayRefusal> {
        let mut divisor = Integer::zero();
        let mut multiple = Integer::one();
        for value in values {
            divisor = self.gcd(&divisor, value.numerator())?;
            let shared = self.gcd(&multiple, value.denominator())?;
            let step = self.div(&self.integer(&multiple)?, &self.integer(&shared)?)?;
            let scaled = self.mul(&step, &self.integer(value.denominator())?)?;
            multiple = self.copy_integer(scaled.numerator())?;
        }
        if divisor.is_zero() {
            return Ok(None);
        }
        self.ratio(&multiple, &divisor).map(Some)
    }

    /// Admit a coefficient read from a certificate against
    /// `hybrid.max_coefficient_bits` before any rule uses it.
    ///
    /// # Errors
    ///
    /// A `value-limit` stop naming the setting, the bound and the needed bits.
    pub(crate) fn admit_coefficient(&self, value: &Rational) -> Result<(), HybridReplayRefusal> {
        self.poll()?;
        let bits = value.max_part_bits();
        let bound = self.bounds.limits().integer_bits;
        if bits > bound {
            let stop = Stop::ValueLimit {
                limit: filament_exact::LimitKind::IntegerBits,
                bound,
                needed: Needed::Exact(bits),
            };
            return Err(match self.exec.stop_record(stop) {
                Ok(mut record) => {
                    record.setting = Some(MAX_COEFFICIENT_BITS);
                    stopped(record)
                }
                Err(not_a_stop) => HybridReplayRefusal::Arithmetic(not_a_stop.0),
            });
        }
        Ok(())
    }
}

impl fsl_replay_base::hybrid_replay::poly::ExactOps for HybridCheck<'_> {
    type Error = HybridReplayRefusal;

    fn poll(&self) -> Result<(), Self::Error> {
        HybridCheck::poll(self)
    }

    fn add(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error> {
        HybridCheck::add(self, a, b)
    }

    fn sub(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error> {
        HybridCheck::sub(self, a, b)
    }

    fn mul(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error> {
        HybridCheck::mul(self, a, b)
    }

    fn div(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error> {
        HybridCheck::div(self, a, b)
    }

    fn neg(&self, a: &Rational) -> Result<Rational, Self::Error> {
        HybridCheck::neg(self, a)
    }

    fn integer(&self, value: i64) -> Result<Rational, Self::Error> {
        self.rational_i64(value)
    }

    fn copy(&self, a: &Rational) -> Result<Rational, Self::Error> {
        HybridCheck::copy(self, a)
    }

    fn compare(&self, a: &Rational, b: &Rational) -> Result<std::cmp::Ordering, Self::Error> {
        HybridCheck::compare(self, a, b)
    }
}

impl crate::certificate::exact_ops::Route for HybridCheck<'_> {
    fn bounds(&self) -> &Bounds {
        self.bounds
    }

    fn storage(&self) -> &StorageBudget {
        self.storage
    }
}

/// A rational `numerator / denominator` for a value read off the wire or a
/// request, which has no check context yet. Its size is admitted afterwards
/// against the coefficient cap. `None` for a zero denominator.
pub(crate) fn wire_ratio(
    numerator: &Integer,
    denominator: &Integer,
) -> Result<Option<Rational>, Stop> {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    match Rational::from_parts(numerator, denominator, bounds, storage) {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// The rational `n`, for a test fixture.
#[cfg(test)]
pub(crate) fn q(n: i64) -> Rational {
    wire_ratio(&Integer::from(n), &Integer::one())
        .ok()
        .flatten()
        .expect("an integer is a rational")
}

/// The rational `numerator / denominator`, for a test fixture.
#[cfg(test)]
pub(crate) fn ratio_of(numerator: i64, denominator: i64) -> Rational {
    wire_ratio(&Integer::from(numerator), &Integer::from(denominator))
        .ok()
        .flatten()
        .expect("a nonzero denominator")
}

/// The bounds of a hybrid item's replay and its certificate check. Each starts
/// its own counts.
#[derive(Clone, Copy, Debug)]
pub struct HybridBounds<'a> {
    /// Bounds of static and exact trace replay.
    pub replay: &'a HybridReplayBounds,
    /// Bounds of the certificate check.
    pub check: &'a HybridCheckBounds,
}

#[cfg(test)]
impl HybridReplayBounds {
    /// A replay bound no test reaches.
    pub(crate) fn unlimited() -> Self {
        Self::new(u64::MAX, Cancel::new())
    }
}

/// Replay and check bounds that all count to `count`: `u64::MAX` reaches none.
#[cfg(test)]
pub(crate) fn test_bounds(count: u64) -> (HybridReplayBounds, HybridCheckBounds) {
    let limits = HybridCheckLimits {
        max_boxes: count,
        max_constraints: count,
        max_witnesses: count,
        max_coefficient_bits: u64::MAX,
    };
    (
        HybridReplayBounds::new(count, Cancel::new()),
        HybridCheckBounds::new(limits, Cancel::new()),
    )
}

/// Owned replay and check bounds a test borrows as [`HybridBounds`].
#[cfg(test)]
pub(crate) struct OwnedBounds(HybridReplayBounds, HybridCheckBounds);

#[cfg(test)]
impl OwnedBounds {
    /// Bounds no test reaches.
    pub(crate) fn unlimited() -> Self {
        let (replay, check) = test_bounds(u64::MAX);
        Self(replay, check)
    }

    pub(crate) fn bounds(&self) -> HybridBounds<'_> {
        HybridBounds {
            replay: &self.0,
            check: &self.1,
        }
    }
}

#[cfg(test)]
mod tests {
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("FR-751-AC-3")]
    fn gcd_and_the_primitive_factor_follow_the_integers() {
        let bounds = HybridReplayBounds::unlimited();
        let check = HybridCheck::replay(&bounds);
        let gcd = check
            .gcd(&fixture_integer_value(-12), &fixture_integer_value(18))
            .expect("a gcd");
        assert_eq!(gcd, fixture_integer_value(6));
        let values = [ratio_of(2, 3), ratio_of(4, 9)];
        let factor = check.primitive_factor(&values).expect("a factor");
        assert_eq!(factor, Some(ratio_of(9, 2)));
        assert_eq!(check.primitive_factor(&[q(0)]).expect("a factor"), None);
    }
}
