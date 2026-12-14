// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-226's caller work bound for the original reserved Rational constructor.

use ix_trace_rs::implements;

use filament_exact::{
    Cancel, Charge, ChargePoint, Integer, IntegerReserveError, LimitKind, Meter, Rational,
    RationalReserveError, Reservation, ReservationDenied,
};
use fsl_foundation::budget::{diagnostic_configured_limit, BudgetStop, DiagnosticStop};

use super::caller::{AdmissionStopped, ReaderProvision};

struct Plan {
    bits: u64,
    work: u64,
}

/// Count a conservative envelope of the consumed native algorithm's digit
/// visits and bounded control steps; do not run a second normalizer.
///
/// Exact FR-416 explicitly delegates finite work prepayment to its caller.
/// In its original reserved owner (integer/reserved.rs), binary gcd removes
/// powers of two before each subtraction. A nonterminal subtraction/shift
/// strictly decreases the positive operands' summed bit lengths, so at most
/// bn+bd steps occur. Each operand/work block fits D padded 64-bit digits.
///
/// The 24D+16 envelope covers the native trim/compare scans (at most 10D
/// u32-limb visits), subtract/trailing-zero/shift/drain/trim passes (at most
/// 8D), and the remaining fixed control/metadata work. Two additional such
/// envelopes cover initialization and finalization, including zero filling,
/// copies and the final common-power shift. The same envelope also covers
/// binary_gcd_u128; its limbs are inline, but its subtraction loop is not free.
///
/// For one exact division Q=(D+1)(2D+16)+12D+16: one quotient digit visits at
/// most D divisor digits in multiply/subtract and one D-digit add-back, with
/// at most two Knuth-D estimate corrections after divisor normalization.
/// Actual multi-digit quotient width is at most D-2 (D includes padding),
/// leaving three paid digit envelopes for copy/shift/zero/finalization passes
/// beyond 12D+16. Short division is linear and falls below the same bound.
/// There are two quotients. Optional sign multiplication has a one-digit
/// factor and costs at most 8D+8, including its zero/copy/trim passes.
///
/// These are digit/control bounds, not physical reservations. Changes to the
/// consumed native gcd/division/multiplication algorithms require rechecking
/// this source proof; their semantic output alone does not certify the bound.
#[implements("FR-226-AC-18")]
fn plan(
    numerator: &Integer,
    denominator: &Integer,
    caller: &dyn ReaderProvision,
) -> Result<Plan, AdmissionStopped> {
    plan_with(
        numerator,
        denominator,
        &mut |units| caller.work(usize::try_from(units).map_err(|_| caller.overflow())?),
        &mut || caller.overflow(),
    )
}

#[implements("FR-226-AC-18")]
fn plan_with<E>(
    numerator: &Integer,
    denominator: &Integer,
    work: &mut impl FnMut(u64) -> Result<(), E>,
    overflow: &mut impl FnMut() -> E,
) -> Result<Plan, E> {
    // Integers returned by the original native parser have canonical private
    // magnitude blocks. The public bit query borrows that representation and
    // allocates no pending walk or arbitrary-precision image.
    work(1)?;
    let numerator_bits = numerator.magnitude_bits();
    work(1)?;
    let denominator_bits = denominator.magnitude_bits();
    work(1)?;
    let bits = numerator_bits.max(denominator_bits);
    if numerator.is_zero() || denominator.is_zero() {
        return Ok(Plan { bits, work: 1 });
    }
    work(1)?;
    let digits = u128::from(bits).div_ceil(64) + 1;
    let gcd = (u128::from(numerator_bits) + u128::from(denominator_bits) + 2)
        .checked_mul(24 * digits + 16)
        .ok_or_else(|| overflow())?;
    let quotient = (digits + 1)
        .checked_mul(2 * digits + 16)
        .and_then(|value| value.checked_add(12 * digits + 16))
        .ok_or_else(|| overflow())?;
    let planned_work = gcd
        .checked_add(quotient.checked_mul(2).ok_or_else(|| overflow())?)
        .and_then(|value| value.checked_add(8 * digits + 8))
        .and_then(|value| u64::try_from(value).ok())
        .ok_or_else(|| overflow())?;
    Ok(Plan {
        bits,
        work: planned_work,
    })
}

#[implements("FR-226-AC-17")]
fn stop(record: filament_exact::Incomplete, meter: &Meter) -> DiagnosticStop {
    match meter.cancel().and_then(Cancel::tripped) {
        Some(source) => DiagnosticStop::Budget(BudgetStop::Cancelled(source)),
        None => DiagnosticStop::KernelAccounting {
            configured_limit: diagnostic_configured_limit(meter, &record),
            record: Box::new(record),
        },
    }
}

#[implements("FR-226-AC-17")]
fn cancellation(
    meter: &Meter,
    caller: &dyn ReaderProvision,
) -> Result<Option<filament_exact::CancelCause>, AdmissionStopped> {
    let Some(cancel) = meter.cancel() else {
        return Err(caller.fail(
            DiagnosticStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "diagnostic-rational-preparation",
                "the-original-invocation-cancellation-handle-is-present",
            ))
            .into(),
        ));
    };
    Ok(if cancel.poll() {
        cancel.tripped()
    } else {
        None
    })
}

/// The reserved Integer/Rational factories call their original limb-block
/// owner: each request initializes the requested u32 array, so its owned
/// temporary buffer LENGTH is known from that same request. Keep its explicit
/// logical ownership admission separate from actual allocation permission.
/// This is not a generic conversion of an arbitrary SDK capacity into bytes.
pub(super) struct LimbReservation<'a>(pub(super) &'a dyn ReaderProvision);
impl Reservation for LimbReservation<'_> {
    #[implements("FR-226-AC-17")]
    fn reserve(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        self.0.storage(requested).map_err(|_| ReservationDenied)?;
        self.0
            .permit_allocation(requested)
            .map_err(|_| ReservationDenied)
    }
}

/// Construct with the same actual invocation meter/cancel and request owner.
/// None retains the original literal reader's zero-denominator no-projection
/// policy. Every resource failure remains in the caller's unchanged side slot.
#[implements("FR-226-AC-17")]
#[doc(hidden)]
pub fn construct(
    numerator: &Integer,
    denominator: &Integer,
    meter: &mut Meter,
    caller: &dyn ReaderProvision,
) -> Result<Option<Rational>, AdmissionStopped> {
    if let Some(source) = cancellation(meter, caller)? {
        return Err(caller.fail(DiagnosticStop::Budget(BudgetStop::Cancelled(source)).into()));
    }
    let plan = plan(numerator, denominator, caller)?;
    meter
        .charge(
            Charge::new(ChargePoint::RationalArithmeticOperands)
                .size(LimitKind::IntegerBits, plan.bits),
        )
        .map_err(|record| caller.fail(stop(record, meter).into()))?;
    meter
        .charge(
            Charge::new(ChargePoint::RationalArithmeticNormalize).work(Integer::from(plan.work)),
        )
        .map_err(|record| caller.fail(stop(record, meter).into()))?;
    let result = Rational::new_reserved(numerator, denominator, &mut LimbReservation(caller));
    let cancelled = cancellation(meter, caller)?;
    match result {
        // A returned original native error predates the after-call poll.
        Err(RationalReserveError::ZeroDenominator(_)) => Ok(None),
        Err(RationalReserveError::Reserve(IntegerReserveError::Denied)) => Err(AdmissionStopped),
        Err(RationalReserveError::Reserve(IntegerReserveError::Allocation { requested })) => {
            Err(caller.fail(DiagnosticStop::Allocation { requested }.into()))
        }
        Ok(value) => match cancelled {
            Some(source) => {
                Err(caller.fail(DiagnosticStop::Budget(BudgetStop::Cancelled(source)).into()))
            }
            None => Ok(Some(value)),
        },
    }
}

struct NativeLimbs<'a, 'b>(&'a mut crate::input_preparation::InputPreparation<'b>);
impl Reservation for NativeLimbs<'_, '_> {
    #[implements("FR-940-AC-67", "FR-940-AC-76", "FR-226-AC-18")]
    fn reserve(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        // Same reserved limb owner as LimbReservation above: every requested
        // limb block is initialized LENGTH, not unused allocation capacity.
        self.0
            .storage(requested as u128, requested as u128)
            .map_err(|_| ReservationDenied)?;
        self.0.reserve(requested)
    }
}

impl crate::input_preparation::InputPreparation<'_> {
    #[implements("FR-940-AC-67", "FR-940-AC-76", "FR-226-AC-18")]
    pub(crate) fn rational(
        &mut self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Option<Rational>, crate::input_preparation::InputPreparationFailure> {
        use crate::input_preparation::InputPreparationFailure as Failure;
        use fsl_package_base::wire_id::WireGraphPreparationError as Codec;
        self.work(0)?;
        let plan = plan_with(
            numerator,
            denominator,
            &mut |units| self.work(u128::from(units)).map_err(Failure::from),
            &mut || Failure::Codec(Codec::SizeOverflow),
        )?;
        self.work(u128::from(plan.work))?;
        let result = Rational::new_reserved(numerator, denominator, &mut NativeLimbs(self));
        let after = self.work(0);
        match result {
            Err(RationalReserveError::ZeroDenominator(_)) => Ok(None),
            Err(RationalReserveError::Reserve(IntegerReserveError::Denied)) => {
                match self.first_stop() {
                    Some(original) => Err(original.into()),
                    None => Err(Failure::Codec(Codec::Integer(IntegerReserveError::Denied))),
                }
            }
            Err(RationalReserveError::Reserve(error)) => Err(Failure::Codec(Codec::Integer(error))),
            Ok(value) => {
                after?;
                Ok(Some(value))
            }
        }
    }
}
