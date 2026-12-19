// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact tick-word preparation under the current plan evaluation meter.

use std::cell::RefCell;

use filament_checked::model::temporal::{CheckedFormula, CheckedInterval, FormulaNode};
use filament_exact::{
    Charge, ChargePoint, Incomplete, Integer, IntegerReserveError, Meter, NonZeroInteger, Rational,
    Reservation, ReservationDenied, ValueFundingError, ValueFundingRequest,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

use super::{Stop, TemporalRefusal, TimedLoop, TimedTrace, Tri, VISIT};

fn too_long() -> Stop {
    Stop::Refused(TemporalRefusal::TraceTooLong)
}

fn allocation(requested: usize) -> Stop {
    Stop::Refused(TemporalRefusal::Encoding(EncodingRefusal::Allocation {
        requested,
    }))
}

fn storage(meter: &mut Meter, bytes: usize) -> Result<(), Incomplete> {
    meter.charge(
        Charge::new(ChargePoint::ModelCandidate)
            .work(Integer::zero())
            .results(u64::try_from(bytes).unwrap_or(u64::MAX)),
    )
}

fn work(meter: &mut Meter, units: u64) -> Result<(), Incomplete> {
    meter.charge(Charge::new(ChargePoint::ModelCandidate).work(Integer::from(units)))
}

pub(super) fn number<T>(
    meter: &mut Meter,
    apply: impl FnOnce(
        &mut dyn FnMut(ValueFundingRequest) -> Result<(), Stop>,
    ) -> Result<T, ValueFundingError<Stop>>,
) -> Result<T, Stop> {
    let meter = RefCell::new(meter);
    apply(&mut |event| {
        fsl_foundation::budget::admit_value_funding_request_using(
            event,
            &mut |units| work(*meter.borrow_mut(), units).map_err(Stop::from),
            &mut |_| Ok(()),
            &mut |bytes| storage(*meter.borrow_mut(), bytes).map_err(Stop::from),
            &mut too_long,
        )
    })
    .map_err(|error| match error {
        ValueFundingError::Policy(original) => original,
        ValueFundingError::Allocation { requested } => allocation(requested),
        ValueFundingError::Capacity { .. } => too_long(),
    })
}

struct Division<'a> {
    meter: &'a mut Meter,
    first: Option<Incomplete>,
}

impl Division<'_> {
    fn record(&mut self, charge: Result<(), Incomplete>) -> Result<(), ReservationDenied> {
        charge.map_err(|original| {
            self.first.get_or_insert(original);
            ReservationDenied
        })
    }
}

impl Reservation for Division<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let charge = storage(self.meter, bytes);
        self.record(charge)
    }

    fn mechanical_work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        let charge = work(self.meter, units);
        self.record(charge)
    }
}

fn periods(ratio: &Rational, meter: &mut Meter) -> Result<u64, Stop> {
    let denominator = NonZeroInteger::try_from(ratio.denominator()).map_err(|_| too_long())?;
    let mut funded = Division { meter, first: None };
    let result = ratio
        .numerator()
        .div_mod_floor_reserved(denominator, &mut funded);
    if let Some(original) = funded.first {
        return Err(original.into());
    }
    let (whole, _) = result.map_err(|error| match error {
        IntegerReserveError::Allocation { requested } => allocation(requested),
        IntegerReserveError::Denied => too_long(),
    })?;
    whole.to_u64().ok_or_else(too_long)
}

fn buffer<T>(capacity: usize, meter: &mut Meter) -> Result<Vec<T>, Stop> {
    let bytes = capacity
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(too_long)?;
    let mut result = Vec::new();
    if bytes != 0 {
        storage(meter, bytes)?;
        result
            .try_reserve_exact(capacity)
            .map_err(|_| allocation(bytes))?;
    }
    Ok(result)
}

pub(super) fn copy_trace(trace: &TimedTrace, meter: &mut Meter) -> Result<Vec<Rational>, Stop> {
    stamps(trace, None, 0, meter)
}

pub(super) fn copy_stamp(stamp: &Rational, meter: &mut Meter) -> Result<Rational, Stop> {
    let zero = Rational::from_integer(Integer::zero());
    number(meter, |mut fund| stamp.add_with_funding(&zero, &mut fund))
}

fn stamps(
    trace: &TimedTrace,
    looping: Option<&TimedLoop>,
    copies: usize,
    meter: &mut Meter,
) -> Result<Vec<Rational>, Stop> {
    let repeats = looping.map_or(&[][..], |looping| &trace.stamps[looping.start..]);
    let count = copies
        .checked_mul(repeats.len())
        .and_then(|extra| trace.stamps.len().checked_add(extra))
        .ok_or_else(too_long)?;
    let mut result = buffer(count, meter)?;
    let zero = Rational::from_integer(Integer::zero());
    for stamp in &trace.stamps {
        result.push(copy_stamp(stamp, meter)?);
    }
    if let Some(looping) = looping {
        let mut shift = zero;
        for _ in 0..copies {
            shift = number(meter, |mut fund| {
                shift.add_with_funding(&looping.delay, &mut fund)
            })?;
            for stamp in repeats {
                meter.charge(Charge::new(VISIT))?;
                result.push(number(meter, |mut fund| {
                    stamp.add_with_funding(&shift, &mut fund)
                })?);
            }
        }
    }
    Ok(result)
}

fn repeat_count(
    looping: &TimedLoop,
    formula: &CheckedFormula,
    meter: &mut Meter,
) -> Result<usize, Stop> {
    let mut reach = Rational::from_integer(Integer::zero());
    let mut temporal = 0;
    for node in formula.nodes() {
        meter.charge(Charge::new(VISIT))?;
        if let FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } = node {
            temporal += 1;
            if let Some(CheckedInterval::Timed(interval)) = interval {
                let bound = interval.upper().unwrap_or(interval.lower());
                reach = number(meter, |mut fund| reach.add_with_funding(bound, &mut fund))?;
            }
        }
    }
    let ratio = number(meter, |mut fund| {
        reach.div_with_funding(&looping.delay, &mut fund)
    })?
    .ok_or_else(too_long)?;
    usize::try_from(periods(&ratio, meter)?)
        .map_err(|_| too_long())?
        .checked_add(temporal)
        .and_then(|copies| copies.checked_add(3))
        .ok_or_else(too_long)
}

pub(super) fn position_count(
    trace: &TimedTrace,
    looping: &TimedLoop,
    formula: &CheckedFormula,
    meter: &mut Meter,
) -> Result<usize, Stop> {
    let copies = repeat_count(looping, formula, meter)?;
    let represented = trace.stamps.len();
    copies
        .checked_mul(represented - looping.start)
        .and_then(|extra| represented.checked_add(extra))
        .ok_or_else(too_long)
}

#[implements("FR-1011-AC-2", "FR-1012-AC-23")]
pub(super) fn unroll(
    trace: &TimedTrace,
    looping: &TimedLoop,
    formula: &CheckedFormula,
    meter: &mut Meter,
) -> Result<Vec<Rational>, Stop> {
    let copies = repeat_count(looping, formula, meter)?;
    stamps(trace, Some(looping), copies, meter)
}

pub(super) fn table(
    nodes: usize,
    positions: usize,
    meter: &mut Meter,
) -> Result<Vec<Vec<Tri>>, Stop> {
    let mut rows = buffer(nodes, meter)?;
    for _ in 0..nodes {
        let mut row = buffer(positions, meter)?;
        work(meter, u64::try_from(positions).map_err(|_| too_long())?)?;
        row.resize(positions, Tri::Unknown);
        rows.push(row);
    }
    Ok(rows)
}
