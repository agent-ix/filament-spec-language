// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission for result domain traversal, encoding and ordering.

use std::cmp::Ordering;

use filament_exact::{
    Cancel, Charge, ChargePoint, IdentityCopyError, Incomplete, Integer, IntegerDecimalBudget,
    LimitKind, Reservation, ReservationDenied, Value, ValueFundingRequest,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

use super::{ExpansionStop, Walk, BROKEN, RESULT_ORDER_LIMIT};
use crate::simulation::model::encode::SingleOwnerRunBudget;
use crate::simulation::model::{EvaluationMeter, ModelKeyBudget, ModelKeyError, EXHAUSTED};
use crate::simulation::ExpansionLimit;

const UPDATE_BLOCK: u64 = 256;
const CAPACITY_BLOCK: u64 = 512;
// Reference order slots hold the ordinal and a reference to the encoded key.
const ORDER_SLOT_BYTES: u64 = 16;

struct Admission<'a> {
    meter: EvaluationMeter<'a>,
    cancel: Cancel,
    compute_remaining: u64,
    denied: Option<Incomplete>,
}

impl Admission<'_> {
    fn charge(&mut self, point: ChargePoint) -> Result<(), ReservationDenied> {
        self.meter
            .charge(Charge::new(point).work(Integer::one()))
            .map_err(|denied| {
                self.denied = Some(denied);
                ReservationDenied
            })
    }

    fn fund(&mut self, request: ValueFundingRequest) -> Result<(), ReservationDenied> {
        match request {
            ValueFundingRequest::Work { units } => self.work(units),
            ValueFundingRequest::Reserve { bytes } => self.reserve(bytes),
            ValueFundingRequest::InitializeInteger { .. }
            | ValueFundingRequest::InitializePayload { .. } => Ok(()),
        }
    }

    fn stop(&self) -> ExpansionStop {
        super::super::walk::exhausted(ExpansionLimit::EvaluationMeter(
            self.denied
                .as_ref()
                .map_or(LimitKind::WorkUnits, |denied| denied.limit_kind),
        ))
    }
}

impl Reservation for Admission<'_> {
    fn reserve(&mut self, _bytes: usize) -> Result<(), ReservationDenied> {
        if self.cancel.poll() {
            Err(ReservationDenied)
        } else {
            Ok(())
        }
    }
}

impl IntegerDecimalBudget for Admission<'_> {
    fn work(&mut self, mut units: u64) -> Result<(), ReservationDenied> {
        while units > self.compute_remaining {
            units -= self.compute_remaining;
            self.charge(ChargePoint::OrderingArithmetic)?;
            self.compute_remaining = UPDATE_BLOCK;
        }
        self.compute_remaining -= units;
        Ok(())
    }
}

impl ModelKeyBudget for Admission<'_> {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.meter
            .charge(
                Charge::new(ChargePoint::OrderingOperands)
                    .size(LimitKind::IntegerBits, value.magnitude_bits())
                    .work(Integer::zero()),
            )
            .map_err(|denied| {
                self.denied = Some(denied);
                ReservationDenied
            })
    }
}

struct Entry {
    bytes: Vec<u8>,
    value: Value,
    ordinal: usize,
}

#[implements("FR-120-AC-36", "FSpec-FR-804-AC-6", "FSpec-FR-804-AC-9")]
pub(super) fn admitted(
    walk: &Walk<'_, '_>,
    count: u128,
    mut values: impl Iterator<Item = Result<Value, ExpansionStop>>,
) -> Result<Vec<Value>, ExpansionStop> {
    if count > RESULT_ORDER_LIMIT {
        return Err(super::stop(EXHAUSTED));
    }
    let count = usize::try_from(count).map_err(|_| super::stop(EXHAUSTED))?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut meter = walk.system.evaluation_meter();
    if let Some(cancel) = &walk.cancel {
        meter = meter.with_cancel(cancel.clone());
    }
    let cancel = meter.cancel().cloned().unwrap_or_default();
    let mut admission = Admission {
        meter,
        cancel: cancel.clone(),
        compute_remaining: 0,
        denied: None,
    };
    let result = (|| {
        for _ in 0..filament_exact::length_amount(count)
            .saturating_mul(ORDER_SLOT_BYTES)
            .div_ceil(CAPACITY_BLOCK)
        {
            admission
                .charge(ChargePoint::OrderingArithmetic)
                .map_err(|_| admission.stop())?;
        }
        let mut keyed = Vec::new();
        keyed
            .try_reserve_exact(count)
            .map_err(|_| allocation(count.saturating_mul(std::mem::size_of::<Entry>())))?;
        for ordinal in 0..count {
            admission
                .charge(ChargePoint::CollectionVisit)
                .map_err(|_| admission.stop())?;
            let value = values.next().ok_or_else(|| super::stop(BROKEN))??;
            let bytes = super::super::encode::bounded::value_bytes(
                &value,
                walk.system.typing(),
                walk.system.identity_limits(),
                &mut SingleOwnerRunBudget::new(&mut admission),
                &cancel,
            )
            .map_err(|error| match error {
                ModelKeyError::Denied | ModelKeyError::Cancelled(_) => admission.stop(),
                ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }) => {
                    allocation(requested)
                }
                _ => super::stop(BROKEN),
            })?;
            keyed.push(Entry {
                bytes,
                value,
                ordinal,
            });
        }
        heap_sort(&mut keyed, &mut admission)?;
        let mut ordered = Vec::new();
        ordered
            .try_reserve_exact(count)
            .map_err(|_| allocation(count.saturating_mul(std::mem::size_of::<Value>())))?;
        let mut previous: Option<Vec<u8>> = None;
        for entry in keyed {
            if let Some(bytes) = &previous {
                if compare_bytes(bytes, &entry.bytes, &mut admission)? == Ordering::Equal {
                    continue;
                }
            }
            admission.work(1).map_err(|_| admission.stop())?;
            previous = Some(entry.bytes);
            ordered.push(entry.value);
        }
        Ok(ordered)
    })();
    if let Some(denied) = admission.denied.take() {
        drop(admission);
        walk.record_scalar_stop(fsl_foundation::budget::BudgetStop::Accounting(denied).into());
    }
    result
}

fn allocation(requested: usize) -> ExpansionStop {
    ExpansionStop {
        allocation_requested: Some(requested),
        ..super::stop(EXHAUSTED)
    }
}

fn funding_stop(
    error: IdentityCopyError<ReservationDenied>,
    admission: &Admission<'_>,
) -> ExpansionStop {
    match error {
        IdentityCopyError::Policy(_) => admission.stop(),
        IdentityCopyError::Capacity { requested } | IdentityCopyError::Allocation { requested } => {
            allocation(requested)
        }
    }
}

fn compare_bytes(
    left: &[u8],
    right: &[u8],
    admission: &mut Admission<'_>,
) -> Result<Ordering, ExpansionStop> {
    filament_exact::compare_bytes_with_funding(left, right, &mut |request| admission.fund(request))
        .map_err(|error| funding_stop(error, admission))
}

fn compare(
    left: &Entry,
    right: &Entry,
    admission: &mut Admission<'_>,
) -> Result<Ordering, ExpansionStop> {
    let order = match (&left.value, &right.value) {
        (Value::Float(left), Value::Float(right)) => {
            admission.work(1).map_err(|_| admission.stop())?;
            left.total_order_key().cmp(&right.total_order_key())
        }
        (left, right) => filament_exact::compare_keys_with_funding(left, right, &mut |request| {
            admission.fund(request)
        })
        .map_err(|error| funding_stop(error, admission))?
        .ok_or_else(|| super::stop(BROKEN))?,
    };
    if !order.is_eq() {
        return Ok(order);
    }
    let bytes = compare_bytes(&left.bytes, &right.bytes, admission)?;
    if !bytes.is_eq() {
        return Ok(bytes);
    }
    admission.work(1).map_err(|_| admission.stop())?;
    Ok(left.ordinal.cmp(&right.ordinal))
}

// Fix the comparison and movement order independently of the library sort.
fn heap_sort(entries: &mut [Entry], admission: &mut Admission<'_>) -> Result<(), ExpansionStop> {
    for root in (0..entries.len() / 2).rev() {
        sift(entries, root, admission)?;
    }
    for end in (1..entries.len()).rev() {
        admission.work(1).map_err(|_| admission.stop())?;
        entries.swap(0, end);
        sift(&mut entries[..end], 0, admission)?;
    }
    Ok(())
}

fn sift(
    entries: &mut [Entry],
    mut root: usize,
    admission: &mut Admission<'_>,
) -> Result<(), ExpansionStop> {
    while root < entries.len() / 2 {
        let left = 2 * root + 1;
        let right = left + 1;
        let largest = if right < entries.len()
            && compare(&entries[left], &entries[right], admission)?.is_lt()
        {
            right
        } else {
            left
        };
        if !compare(&entries[root], &entries[largest], admission)?.is_lt() {
            break;
        }
        admission.work(1).map_err(|_| admission.stop())?;
        entries.swap(root, largest);
        root = largest;
    }
    Ok(())
}
