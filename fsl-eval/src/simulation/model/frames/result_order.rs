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
use crate::simulation::model::{
    identity_limits, key_budget, EvaluationMeter, ModelKeyBudget, ModelKeyError, ModelSystem,
    EXHAUSTED,
};
use crate::simulation::ExpansionLimit;

const UPDATE_BLOCK: u64 = 256;
const CAPACITY_BLOCK: u64 = 512;
// Reference order slots hold the ordinal and a reference to the encoded key.
const ORDER_SLOT_BYTES: u64 = 16;
// A reference to a result in the ordered output.
const RESULT_SLOT_BYTES: u64 = 8;
// A reference traversal slot contains a node cursor or a borrowed literal.
const REFERENCE_SLOT_BYTES: u64 = 16;

pub(in crate::simulation::model) struct Admission<'a> {
    meter: EvaluationMeter<'a>,
    probability_order: bool,
    cancel: Cancel,
    compute_remaining: u64,
    kernel_capacity_remaining: u64,
    denied: Option<Incomplete>,
}

impl Admission<'_> {
    #[implements("FR-120-AC-36", "FSpec-FR-804-AC-8")]
    fn charge(&mut self, point: ChargePoint) -> Result<(), ReservationDenied> {
        // The probability item's work allowance counts candidate units and
        // clause evaluation. Fund the finite result-order preparation from
        // its per-reading result allowance.
        let charge = if self.probability_order {
            Charge::new(point).work(Integer::zero()).results(1)
        } else {
            Charge::new(point).work(Integer::one())
        };
        self.meter.charge(charge).map_err(|denied| {
            self.denied = Some(denied);
            ReservationDenied
        })
    }

    pub(in crate::simulation::model) fn visit(&mut self) -> Result<(), ExpansionStop> {
        self.charge(ChargePoint::CollectionVisit)
            .map_err(|_| self.stop())
    }

    pub(in crate::simulation::model) fn capacity(
        &mut self,
        bytes: u64,
    ) -> Result<(), ReservationDenied> {
        for _ in 0..bytes.div_ceil(CAPACITY_BLOCK) {
            self.charge(ChargePoint::OrderingArithmetic)?;
        }
        Ok(())
    }

    pub(in crate::simulation::model) fn reference_capacity(
        &mut self,
        remaining: &mut u64,
        mut bytes: u64,
    ) -> Result<(), ReservationDenied> {
        while bytes > *remaining {
            bytes -= *remaining;
            self.charge(ChargePoint::OrderingArithmetic)?;
            *remaining = CAPACITY_BLOCK;
        }
        *remaining -= bytes;
        Ok(())
    }

    fn kernel_storage(&mut self, bytes: u64) -> Result<(), ReservationDenied> {
        if self.cancel.poll() {
            return Err(ReservationDenied);
        }
        let mut remaining = self.kernel_capacity_remaining;
        let result = self.reference_capacity(&mut remaining, bytes);
        self.kernel_capacity_remaining = remaining;
        result
    }

    // Charge the canonical slot representation before requesting the native
    // backing buffer. A failed allocator does not change the paid prefix.
    fn reserve_slots<T>(
        &mut self,
        buffer: &mut Vec<T>,
        count: usize,
        slot_bytes: u64,
    ) -> Result<(), ExpansionStop> {
        let bytes = u64::try_from(count)
            .ok()
            .and_then(|count| count.checked_mul(slot_bytes))
            .ok_or_else(|| super::stop(EXHAUSTED))?;
        self.capacity(bytes).map_err(|_| self.stop())?;
        let requested = count
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(|| super::stop(EXHAUSTED))?;
        buffer
            .try_reserve_exact(count - buffer.len())
            .map_err(|_| allocation(requested))
    }

    pub(in crate::simulation::model) fn meter(&mut self) -> &mut filament_exact::Meter {
        &mut self.meter
    }

    pub(in crate::simulation::model) fn cancel_handle(&self) -> Cancel {
        self.cancel.clone()
    }

    pub(in crate::simulation::model) fn record_incomplete(&mut self, denied: Incomplete) {
        self.denied.get_or_insert(denied);
    }

    pub(in crate::simulation::model) fn admits(
        &mut self,
        value_type: &filament_exact::ValueType,
        value: &Value,
    ) -> Result<bool, ExpansionStop> {
        value_type
            .admits_with_funding(value, &mut |request| self.fund_comparison(request))
            .map_err(|error| funding_stop(error, self))
    }

    pub(in crate::simulation::model) fn copy_value(
        &mut self,
        value: &Value,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Value, ExpansionStop> {
        self.admit_copy(value, identity, key_budget::admit_value_clone)?;
        Ok(value.clone())
    }

    pub(in crate::simulation::model) fn copy_reference(
        &mut self,
        value: &filament_exact::ObjectReference,
    ) -> Result<filament_exact::ObjectReference, ExpansionStop> {
        self.admit_copy(value, identity_limits(), key_budget::admit_reference_clone)?;
        value
            .try_clone_with_funding(&mut |_| self.reserve(0))
            .map_err(|error| funding_stop(error, self))
    }

    pub(in crate::simulation::model) fn copy_type(
        &mut self,
        value: &filament_exact::ValueType,
    ) -> Result<filament_exact::ValueType, ExpansionStop> {
        self.admit_copy(value, identity_limits(), key_budget::admit_type_clone)?;
        value
            .try_clone_with_funding(&mut |_| self.reserve(0))
            .map_err(|error| funding_stop(error, self))
    }

    pub(in crate::simulation::model) fn copy_unit(
        &mut self,
        value: &filament_exact::UnitId,
    ) -> Result<filament_exact::UnitId, ExpansionStop> {
        self.work(1).map_err(|_| self.stop())?;
        self.admit_copy(value, identity_limits(), key_budget::admit_unit_clone)?;
        Ok(value.clone())
    }

    fn admit_copy<T>(
        &mut self,
        value: &T,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        admit: impl FnOnce(&T, Option<&dyn key_budget::KeyPolicy>) -> Result<(), ExpansionStop>,
    ) -> Result<(), ExpansionStop> {
        let cancel = self.cancel.clone();
        let scope = key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(&mut *self),
            cancel: &cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = admit(value, Some(&scope));
        let result = scope.finish_key(result);
        drop(scope);
        result.map_err(|error| key_stop(error, self))
    }

    /// Read-only membership and comparison use one canonical cursor cell
    /// per initialized task or sort-index event. Numeric scratch reports
    /// its actual initialized base-2^32 limbs separately.
    pub(in crate::simulation::model) fn fund_comparison(
        &mut self,
        request: ValueFundingRequest,
    ) -> Result<(), ReservationDenied> {
        match request {
            ValueFundingRequest::Work { units } => self.work(units),
            ValueFundingRequest::Reserve { .. } => self.reserve(0),
            ValueFundingRequest::InitializeInteger {
                previous_limbs32,
                initialized_limbs32,
            } => self.initialize_integer(previous_limbs32, initialized_limbs32),
            ValueFundingRequest::InitializePayload { .. } => self.kernel_storage(32),
        }
    }

    pub(in crate::simulation::model) fn stop(&self) -> ExpansionStop {
        super::super::walk::exhausted(ExpansionLimit::EvaluationMeter(
            self.denied
                .as_ref()
                .map_or(LimitKind::WorkUnits, |denied| denied.limit_kind),
        ))
    }
}

impl Reservation for Admission<'_> {
    fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
        if self.cancel.poll() {
            Err(ReservationDenied)
        } else {
            Ok(())
        }
    }

    fn initialize_integer(
        &mut self,
        _: usize,
        initialized_limbs32: usize,
    ) -> Result<(), ReservationDenied> {
        let bytes = u64::try_from(initialized_limbs32)
            .ok()
            .and_then(|limbs| limbs.checked_mul(4))
            .ok_or(ReservationDenied)?;
        self.kernel_storage(bytes)
    }

    fn initialize_payload(
        &mut self,
        _: filament_exact::ValueRetention,
        initialized_bytes: usize,
    ) -> Result<(), ReservationDenied> {
        // The direct native numeric/UTF-8 factories initialize octet
        // payloads, not native task or descriptor records.
        self.kernel_storage(u64::try_from(initialized_bytes).map_err(|_| ReservationDenied)?)
    }

    fn mechanical_work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.work(units)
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
    fn reference_key_storage(&mut self, bytes: u64) -> Result<(), ReservationDenied> {
        self.kernel_storage(bytes)
    }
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

// The borrowed key encoder reports its canonical arena, cursor and byte
// storage before the native allocation. Only that reference envelope
// contributes capacity grants, even when the allocator grows early.
struct OrderKeyBudget<'a, 'meter> {
    admission: &'a mut Admission<'meter>,
    capacity_remaining: u64,
}

impl Reservation for OrderKeyBudget<'_, '_> {
    fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
        if self.admission.cancel.poll() {
            Err(ReservationDenied)
        } else {
            Ok(())
        }
    }
}

impl IntegerDecimalBudget for OrderKeyBudget<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.admission.work(units)
    }
}

impl ModelKeyBudget for OrderKeyBudget<'_, '_> {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.admission.integer(value)
    }

    fn reference_key_storage(&mut self, bytes: u64) -> Result<(), ReservationDenied> {
        self.admission
            .reference_capacity(&mut self.capacity_remaining, bytes)
    }
}

/// A reference buffer whose growth schedule is independent of the native
/// allocator's returned capacity. Traversal stacks and literal handles use
/// fixed reference slots, including when rejected clauses are inspected.
pub(in crate::simulation::model) struct ReferenceBuffer<T> {
    values: Vec<T>,
    capacity: usize,
}

impl<T> ReferenceBuffer<T> {
    pub(in crate::simulation::model) fn new() -> Self {
        Self {
            values: Vec::new(),
            capacity: 0,
        }
    }

    pub(in crate::simulation::model) fn push(
        &mut self,
        value: T,
        admission: &mut Admission<'_>,
    ) -> Result<(), ExpansionStop> {
        if self.values.len() == self.capacity {
            let capacity = self
                .capacity
                .max(1)
                .checked_mul(2)
                .ok_or_else(|| super::stop(EXHAUSTED))?;
            admission.reserve_slots(&mut self.values, capacity, REFERENCE_SLOT_BYTES)?;
            self.capacity = capacity;
        }
        self.values.push(value);
        Ok(())
    }

    pub(in crate::simulation::model) fn pop(&mut self) -> Option<T> {
        self.values.pop()
    }

    pub(in crate::simulation::model) fn into_values(self) -> Vec<T> {
        self.values
    }

    pub(in crate::simulation::model) fn len(&self) -> usize {
        self.values.len()
    }
}

struct Entry {
    bytes: Vec<u8>,
    value: Value,
    ordinal: usize,
}

pub(in crate::simulation::model) fn with_admission<T, E>(
    system: &ModelSystem<'_>,
    cancellation: Option<&Cancel>,
    record: impl FnOnce(fsl_foundation::budget::DiagnosticStop),
    read: impl FnOnce(&mut Admission<'_>) -> Result<T, E>,
) -> Result<T, E> {
    let mut meter = system.evaluation_meter();
    if let Some(cancel) = cancellation {
        meter = meter.with_cancel(cancel.clone());
    }
    let cancel = meter.cancel().cloned().unwrap_or_default();
    let probability_order =
        system.probability_work.is_some() && matches!(meter, EvaluationMeter::Local(_));
    let mut admission = Admission {
        meter,
        probability_order,
        cancel,
        compute_remaining: 0,
        kernel_capacity_remaining: 0,
        denied: None,
    };
    let result = read(&mut admission);
    if let Some(denied) = admission.denied.take() {
        drop(admission);
        record(fsl_foundation::budget::BudgetStop::Accounting(denied).into());
    }
    result
}

#[implements("FR-120-AC-36")]
#[cfg(test)]
pub(super) fn admitted(
    walk: &Walk<'_, '_>,
    count: u128,
    mut values: impl Iterator<Item = Result<Value, ExpansionStop>>,
) -> Result<Vec<Value>, ExpansionStop> {
    with_admission(
        walk.system,
        walk.cancel.as_ref(),
        |stop| walk.record_scalar_stop(stop),
        |admission| {
            order(walk.system, admission, count, |_, _| {
                values.next().ok_or_else(|| super::stop(BROKEN))?
            })
        },
    )
}

#[implements("FR-120-AC-36")]
pub(super) fn admitted_domain(
    walk: &Walk<'_, '_>,
    domain: &super::Domain,
) -> Result<Vec<Value>, ExpansionStop> {
    with_admission(
        walk.system,
        walk.cancel.as_ref(),
        |stop| walk.record_scalar_stop(stop),
        |admission| {
            let count = domain.len_for_order(admission)?;
            order(walk.system, admission, count, |ordinal, admission| {
                domain.nth_for_order(ordinal as u128, admission)
            })
        },
    )
}

#[implements("FR-120-AC-36", "FSpec-FR-804-AC-6", "FSpec-FR-804-AC-9")]
pub(super) fn order(
    system: &ModelSystem<'_>,
    admission: &mut Admission<'_>,
    count: u128,
    mut value_at: impl FnMut(usize, &mut Admission<'_>) -> Result<Value, ExpansionStop>,
) -> Result<Vec<Value>, ExpansionStop> {
    if count > RESULT_ORDER_LIMIT {
        return Err(super::stop(EXHAUSTED));
    }
    let count = usize::try_from(count).map_err(|_| super::stop(EXHAUSTED))?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let cancel = admission.cancel.clone();
    let mut keyed = Vec::new();
    admission.reserve_slots(&mut keyed, count, ORDER_SLOT_BYTES)?;
    for ordinal in 0..count {
        admission.visit()?;
        let value = value_at(ordinal, admission)?;
        let mut key_budget = OrderKeyBudget {
            admission: &mut *admission,
            capacity_remaining: 0,
        };
        let bytes = super::super::encode::bounded::value_bytes(
            &value,
            system.typing(),
            system.identity_limits(),
            &mut SingleOwnerRunBudget::new(&mut key_budget),
            &cancel,
        )
        .map_err(|error| key_stop(error, admission))?;
        keyed.push(Entry {
            bytes,
            value,
            ordinal,
        });
    }
    heap_sort(&mut keyed, admission)?;
    let mut ordered = Vec::new();
    admission.reserve_slots(&mut ordered, count, RESULT_SLOT_BYTES)?;
    let mut previous: Option<Vec<u8>> = None;
    for entry in keyed {
        if let Some(bytes) = &previous {
            if compare_bytes(bytes, &entry.bytes, admission)? == Ordering::Equal {
                continue;
            }
        }
        admission.work(1).map_err(|_| admission.stop())?;
        previous = Some(entry.bytes);
        ordered.push(entry.value);
    }
    Ok(ordered)
}

pub(in crate::simulation::model) fn key_stop(
    error: ModelKeyError,
    admission: &Admission<'_>,
) -> ExpansionStop {
    match error {
        ModelKeyError::Denied | ModelKeyError::Cancelled(_) => admission.stop(),
        ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }) => allocation(requested),
        _ => super::stop(BROKEN),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::sampled::world::{self, World};
    use ix_trace_rs::trace;

    #[trace("FR-120-AC-36")]
    #[test]
    fn result_order_capacity_denies_before_key_and_output_buffer_growth() {
        let world = World::new(&world::link());
        let system = world.system();
        let mut limits = system.meter_limits();
        limits.work_units = 1;

        system.share_evaluation_meter(limits);
        with_admission(
            &system,
            None,
            |_| {},
            |admission| {
                let mut budget = OrderKeyBudget {
                    admission,
                    capacity_remaining: 0,
                };
                budget
                    .reserve(65_536)
                    .expect("native allocation permission doesn't debit reference work");
                assert!(budget.reference_key_storage(513).is_err());
                assert_eq!(
                    budget.admission.stop().limit,
                    Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
                );
                Ok::<(), ExpansionStop>(())
            },
        )
        .expect("the capacity denial is observed");
        assert_eq!(system.evaluation_meter().consumed(LimitKind::WorkUnits), 1);

        system.share_evaluation_meter(limits);
        let mut output = Vec::<Value>::new();
        let stopped = with_admission(
            &system,
            None,
            |_| {},
            |admission| admission.reserve_slots(&mut output, 65, RESULT_SLOT_BYTES),
        )
        .expect_err("the second output capacity block is unfunded");
        assert_eq!(
            stopped.limit,
            Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
        );
        assert_eq!(system.evaluation_meter().consumed(LimitKind::WorkUnits), 1);
        assert_eq!(output.capacity(), 0);
    }

    #[trace("FR-120-AC-36")]
    #[test]
    fn reference_and_descriptor_copies_pay_canonical_chain_slots() {
        use filament_exact::{
            EffectiveId, ObjectId, ObjectReference, OriginalDeclarationKey, ValueType,
        };
        let world = World::new(&world::link());
        let system = world.system();
        let mut limits = system.meter_limits();
        limits.work_units = 2;
        let mut effective = None;
        for _ in 0..16 {
            effective = Some(EffectiveId::new(
                effective,
                OriginalDeclarationKey::new("p", "n"),
            ));
        }
        let effective = effective.expect("a sixteen-entry owner chain");
        let reference = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            effective.clone(),
            ObjectId::new("o").expect("an object key"),
        );
        let value = Value::Reference(reference.clone());
        let value_type = ValueType::Reference(effective);
        // One compute block and one capacity block: a sixteen-entry
        // canonical chain is 16 * 16 bytes plus its thirty-two text bytes.
        for route in [0, 1, 2] {
            system.share_evaluation_meter(limits);
            with_admission(
                &system,
                None,
                |_| {},
                |admission| {
                    match route {
                        0 => assert_eq!(admission.copy_reference(&reference)?, reference),
                        1 => {
                            let Value::Reference(copied) =
                                admission.copy_value(&value, system.identity_limits())?
                            else {
                                panic!("the copied value must retain its reference variant");
                            };
                            assert_eq!(copied, reference);
                        }
                        _ => assert_eq!(admission.copy_type(&value_type)?, value_type),
                    }
                    Ok::<(), ExpansionStop>(())
                },
            )
            .expect("the canonical owned-copy grants cover this chain");
            assert_eq!(system.evaluation_meter().consumed(LimitKind::WorkUnits), 2);
        }
    }

    #[trace("FR-120-AC-36")]
    #[test]
    fn comparison_slot_grants_ignore_the_native_request_size() {
        let world = World::new(&world::link());
        let system = world.system();
        let mut limits = system.meter_limits();
        limits.work_units = 1;
        for native in [32, 65_536] {
            system.share_evaluation_meter(limits);
            with_admission(
                &system,
                None,
                |_| {},
                |admission| {
                    admission
                        .fund_comparison(ValueFundingRequest::InitializePayload {
                            retention: filament_exact::ValueRetention::Temporary,
                            initialized_bytes: native,
                        })
                        .map_err(|_| admission.stop())?;
                    admission
                        .fund_comparison(ValueFundingRequest::Reserve { bytes: native })
                        .map_err(|_| admission.stop())?;
                    Ok::<(), ExpansionStop>(())
                },
            )
            .expect("one canonical cursor cell fits");
            assert_eq!(system.evaluation_meter().consumed(LimitKind::WorkUnits), 1);
        }
    }

    #[trace("FR-120-AC-36")]
    #[test]
    fn singleton_result_domain_funds_the_nested_rank_before_materialization() {
        use filament_exact::{CollectionKind, CollectionType, ValueType};
        let world = World::new(&world::link());
        let system = world.system();
        let mut limits = system.meter_limits();
        limits.work_units = 256;
        system.share_evaluation_meter(limits);
        let domain = super::super::Domain::Sequence {
            collection: CollectionType::new(CollectionKind::Sequence, ValueType::Boolean, None),
            element: Box::new(super::super::Domain::Listed(vec![Value::Boolean(false)])),
            min: 1024,
            max: 1024,
        };
        let stopped = with_admission(
            &system,
            None,
            |_| {},
            |admission| {
                assert_eq!(domain.len_for_order(admission)?, 1);
                domain.nth_for_order(0, admission)
            },
        )
        .expect_err("one result still needs every nested rank and construction grant");
        assert_eq!(
            stopped.limit,
            Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
        );
        assert_eq!(
            system.evaluation_meter().consumed(LimitKind::WorkUnits),
            256
        );
    }
}

pub(in crate::simulation::model) fn allocation(requested: usize) -> ExpansionStop {
    ExpansionStop {
        allocation_requested: Some(requested),
        ..super::stop(EXHAUSTED)
    }
}

pub(in crate::simulation::model) fn funding_stop(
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
    filament_exact::compare_bytes_with_funding(left, right, &mut |request| {
        admission.fund_comparison(request)
    })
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
            admission.fund_comparison(request)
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
