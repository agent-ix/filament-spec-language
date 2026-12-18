// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference result-order cursor's access to the shared native ranker.

use super::values::Values;
use crate::simulation::model::frames::result_order::{
    allocation, funding_stop, key_stop, Admission,
};
use crate::simulation::model::{identity_limits, key_budget, walk::stop, BROKEN, EXHAUSTED};
use crate::simulation::ExpansionStop;
use filament_exact::{
    ClockPlaceReference, Integer, IntegerDecimalBudget, IntegerReserveError, NodeKey,
    NonZeroInteger, ObjectReference, Rational, Reservation, ReservationDenied, TextType, UnitId,
    Value, ValueFundingRequest, ValueType, VariantId,
};

/// A reference cursor appends logical cells, irrespective of the storage
/// representation selected by the native domain implementation.
const CELL_BYTES: u64 = 16;

pub(super) struct OrderValues<'a, 'meter> {
    pub admission: &'a mut Admission<'meter>,
    pub stopped: Option<ExpansionStop>,
    pub capacity_remaining: u64,
}

impl OrderValues<'_, '_> {
    fn finish<T>(&mut self, result: Result<T, ExpansionStop>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => {
                self.stopped.get_or_insert(error);
                None
            }
        }
    }

    fn denied<T>(&mut self, result: Result<T, ReservationDenied>) -> Option<T> {
        let result = result.map_err(|_| self.admission.stop());
        self.finish(result)
    }

    pub fn work(&mut self, units: u64) -> Option<()> {
        let result = self.admission.work(units);
        self.denied(result)
    }

    pub fn visit(&mut self) -> Option<()> {
        let result = self.admission.visit();
        self.finish(result)
    }

    pub fn storage(&mut self, bytes: usize) -> Option<()> {
        let bytes = u64::try_from(bytes).ok()?;
        let result = self
            .admission
            .reference_capacity(&mut self.capacity_remaining, bytes);
        self.denied(result)
    }

    pub fn capacity<T>(&mut self, _len: usize) -> Option<Vec<T>> {
        // Allocate on the first admitted append, not for a future child.
        Some(Vec::new())
    }

    pub fn room<T>(&mut self, values: &mut Vec<T>, count: usize) -> Option<()> {
        let bytes = u64::try_from(count).ok()?.checked_mul(CELL_BYTES)?;
        let result = self
            .admission
            .reference_capacity(&mut self.capacity_remaining, bytes);
        self.denied(result)?;
        let requested = values
            .len()
            .checked_add(count)?
            .checked_mul(std::mem::size_of::<T>())?;
        let result = values.try_reserve(count).map_err(|_| allocation(requested));
        self.finish(result)
    }

    pub fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Option<()> {
        self.work(1)?;
        self.room(values, 1)?;
        values.push(value);
        Some(())
    }

    pub fn payload(&mut self) -> Option<()> {
        self.storage(256)?;
        self.storage(8)
    }

    pub fn text_room(&mut self, value: &str) -> Option<()> {
        self.work(u64::try_from(value.len()).ok()?)?;
        self.storage(value.len())
    }

    pub fn push_char(&mut self, text: &mut String, character: char) -> Option<()> {
        let bytes = character.len_utf8();
        self.work(bytes as u64)?;
        self.storage(bytes)?;
        let result = text
            .try_reserve(bytes)
            .map_err(|_| allocation(text.len().saturating_add(bytes)));
        self.finish(result)?;
        text.push(character);
        Some(())
    }

    pub fn node_copy_room(&mut self, _: &NodeKey) -> Option<()> {
        self.work(1)?;
        self.storage(8)
    }

    pub fn variant_copy(&mut self, value: &VariantId) -> Option<()> {
        self.node_copy_room(value.owner())?;
        self.text_room(value.case())
    }

    pub fn copy_type(&mut self, value: &ValueType) -> Option<ValueType> {
        let result = value
            .try_clone_with_funding(&mut |request| self.admission.fund(request))
            .map_err(|error| funding_stop(error, self.admission));
        self.finish(result)
    }

    pub fn copied_value(&mut self, value: &Value) -> Option<Value> {
        let cancel = self.admission.cancel_handle();
        let scope = key_budget::KeyScope {
            identity: identity_limits(),
            budget: std::cell::RefCell::new(&mut *self.admission),
            cancel: &cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = key_budget::admit_value_clone(value, Some(&scope)).map(|()| value.clone());
        let result = scope.finish_key(result);
        drop(scope);
        let result = result.map_err(|error| key_stop(error, self.admission));
        self.finish(result)
    }

    pub fn reference_copy(&mut self, value: &ObjectReference) -> Option<ObjectReference> {
        let result = value
            .try_clone_with_funding(&mut |request| self.admission.fund(request))
            .map_err(|error| funding_stop(error, self.admission));
        self.finish(result)
    }

    pub fn clock_copy(&mut self, value: &ClockPlaceReference) -> Option<ClockPlaceReference> {
        self.text_room(value.text())?;
        self.node_copy_room(value.universe().root_type())?;
        Some(value.clone())
    }

    fn integer_room(&mut self, value: &Integer) -> Option<()> {
        let limbs = value.magnitude_bits().div_ceil(32);
        self.work(limbs.max(1))?;
        self.storage(usize::try_from(limbs.checked_mul(4)?).ok()?)
    }

    pub fn integer_copy(&mut self, value: &Integer) -> Option<Integer> {
        self.integer_room(value)?;
        Some(value.clone())
    }

    fn integer_result<T>(&mut self, result: Result<T, IntegerReserveError>) -> Option<T> {
        let result = result.map_err(|error| match error {
            IntegerReserveError::Denied => self.admission.stop(),
            IntegerReserveError::Allocation { requested } => allocation(requested),
        });
        self.finish(result)
    }

    pub fn integer_add(&mut self, left: &Integer, right: &Integer) -> Option<Integer> {
        let result = left.add_reserved(right, self.admission);
        self.integer_result(result)
    }
    pub fn integer_sub(&mut self, left: &Integer, right: &Integer) -> Option<Integer> {
        let result = left.sub_reserved(right, self.admission);
        self.integer_result(result)
    }
    pub fn integer_mul(&mut self, left: &Integer, right: &Integer) -> Option<Integer> {
        let result = left.mul_reserved(right, self.admission);
        self.integer_result(result)
    }
    pub fn integer_pow(&mut self, left: &Integer, right: &Integer) -> Option<Integer> {
        let result = left.pow_reserved(right, self.admission);
        self.integer_result(result)
    }
    pub fn integer_div_mod_floor(
        &mut self,
        value: &Integer,
        divisor: NonZeroInteger<'_>,
    ) -> Option<(Integer, Integer)> {
        let result = value.div_mod_floor_reserved(divisor, self.admission);
        self.integer_result(result)
    }
    pub fn integer_order(&mut self, left: &Integer, right: &Integer) -> Option<std::cmp::Ordering> {
        let result = left
            .compare_with_funding(right, &mut |request| self.admission.fund(request))
            .map_err(|error| funding_stop(error, self.admission));
        self.finish(result)
    }

    pub fn count_u128(&mut self, value: &Integer) -> Option<u128> {
        let result = value
            .try_to_decimal_string_with_budget(usize::MAX, self.admission)
            .map_err(|error| match error {
                filament_exact::IntegerDecimalBudgetError::Denied => self.admission.stop(),
                filament_exact::IntegerDecimalBudgetError::Decimal(
                    filament_exact::IntegerDecimalError::Allocation { requested },
                ) => allocation(requested),
                _ => stop(EXHAUSTED),
            });
        let text = self.finish(result)?;
        self.work(u64::try_from(text.len()).ok()?)?;
        Some(text.parse().unwrap_or(u128::MAX))
    }
    pub fn integer_u64(&mut self, value: &Integer) -> Option<Option<u64>> {
        if value.is_negative() || value.magnitude_bits() > 64 {
            self.work(1)?;
            return Some(None);
        }
        Some(u64::try_from(self.count_u128(value)?).ok())
    }
    pub fn index_integer(&mut self, index: u128) -> Option<Integer> {
        let digits = index.checked_ilog10().map_or(1, |n| n + 1);
        self.work(u64::from(digits))?;
        self.storage(digits as usize)?;
        let result = Integer::parse_reserved(&index.to_string(), self.admission);
        match result {
            Ok(value) => Some(value),
            Err(filament_exact::IntegerParseError::Reserve(error)) => {
                self.integer_result(Err(error))
            }
            Err(_) => self.finish(Err(stop(BROKEN))),
        }
    }

    pub fn integral_rational(&mut self, value: &Integer) -> Option<Rational> {
        match Rational::new_reserved(value, &Integer::one(), self.admission) {
            Ok(value) => Some(value),
            Err(filament_exact::RationalReserveError::Reserve(error)) => {
                self.integer_result(Err(error))
            }
            Err(_) => self.finish(Err(stop(BROKEN))),
        }
    }

    pub fn copied_unit(&mut self, unit: &UnitId) -> Option<UnitId> {
        self.work(1)?;
        if let UnitId::Compound(terms) = unit {
            self.storage(terms.len().checked_mul(CELL_BYTES as usize)?)?;
            for (node, exponent) in terms.iter() {
                self.node_copy_room(node)?;
                self.integer_room(exponent)?;
            }
        } else if let UnitId::Declared(node) = unit {
            self.node_copy_room(node)?;
        }
        Some(unit.clone())
    }

    pub fn admitted_text(&mut self, text_type: &TextType, text: &str) -> Option<Value> {
        self.text_room(text)?;
        let result =
            filament_exact::TextPayload::from_utf8_reserved(text.as_bytes(), self.admission)
                .map_err(|error| match error {
                    filament_exact::TextPayloadError::Reservation(
                        filament_exact::TextReservationError::Denied,
                    ) => self.admission.stop(),
                    filament_exact::TextPayloadError::Reservation(
                        filament_exact::TextReservationError::Allocation { requested },
                    ) => allocation(requested),
                    _ => stop(BROKEN),
                });
        let payload = self.finish(result)?;
        match filament_exact::admit_text(&payload, text_type, self.admission.meter()) {
            filament_exact::Outcome::Completed(value) => Some(Value::Text(value)),
            filament_exact::Outcome::Incomplete(denied) => {
                self.admission.record_incomplete(denied);
                self.finish(Err(self.admission.stop()))
            }
            _ => self.finish(Err(stop(BROKEN))),
        }
    }

    fn fold_event(&mut self, request: ValueFundingRequest) -> Result<(), ()> {
        match request {
            ValueFundingRequest::Work { units } => self.work(units),
            // Fold's initialized payload event represents one reference cell.
            ValueFundingRequest::InitializePayload { .. } => self.storage(CELL_BYTES as usize),
            ValueFundingRequest::InitializeInteger { .. } => Some(()),
            ValueFundingRequest::Reserve { .. } => {
                if self.admission.cancel_handle().poll() {
                    self.finish(Err(self.admission.stop()))
                } else {
                    Some(())
                }
            }
        }
        .ok_or(())
    }
}

/// Both cursors use the original ranker's control flow. Diagnostic
/// construction has origin custody; result ordering has reference grants.
pub(super) enum ChoiceValues<'a, 'meter> {
    Diagnostic(&'a mut Values<'meter>),
    Order(OrderValues<'a, 'meter>),
}

macro_rules! forward {
    ($(fn $name:ident($($arg:ident: $ty:ty),*) -> $out:ty;)*) => {$(
        pub(super) fn $name(&mut self, $($arg: $ty),*) -> $out {
            match self {
                Self::Diagnostic(values) => values.$name($($arg),*),
                Self::Order(values) => values.$name($($arg),*),
            }
        }
    )*};
}

impl ChoiceValues<'_, '_> {
    forward! {
        fn work(units: u64) -> Option<()>;
        fn storage(bytes: usize) -> Option<()>;
        fn payload() -> Option<()>;
        fn copied_value(value: &Value) -> Option<Value>;
        fn integer_add(left: &Integer, right: &Integer) -> Option<Integer>;
        fn integer_sub(left: &Integer, right: &Integer) -> Option<Integer>;
        fn integer_mul(left: &Integer, right: &Integer) -> Option<Integer>;
        fn integer_pow(left: &Integer, right: &Integer) -> Option<Integer>;
        fn integer_div_mod_floor(value: &Integer, divisor: NonZeroInteger<'_>) -> Option<(Integer, Integer)>;
        fn integer_order(left: &Integer, right: &Integer) -> Option<std::cmp::Ordering>;
        fn integer_copy(value: &Integer) -> Option<Integer>;
        fn push_char(text: &mut String, character: char) -> Option<()>;
        fn count_u128(value: &Integer) -> Option<u128>;
        fn index_integer(index: u128) -> Option<Integer>;
        fn integer_u64(value: &Integer) -> Option<Option<u64>>;
        fn reference_copy(value: &ObjectReference) -> Option<ObjectReference>;
        fn clock_copy(value: &ClockPlaceReference) -> Option<ClockPlaceReference>;
        fn admitted_text(text_type: &TextType, text: &str) -> Option<Value>;
        fn variant_copy(value: &VariantId) -> Option<()>;
        fn node_copy_room(value: &NodeKey) -> Option<()>;
        fn text_room(value: &str) -> Option<()>;
        fn integral_rational(value: &Integer) -> Option<Rational>;
        fn copied_unit(unit: &UnitId) -> Option<UnitId>;
    }

    pub(super) fn visit(&mut self) -> Option<()> {
        match self {
            Self::Diagnostic(values) => values.work(1),
            Self::Order(values) => values.visit(),
        }
    }

    pub(super) fn copy_type(&mut self, value: &ValueType) -> Option<ValueType> {
        match self {
            Self::Diagnostic(values) => values.type_copy(value).map(|()| value.clone()),
            Self::Order(values) => values.copy_type(value),
        }
    }

    pub(super) fn capacity<T>(&mut self, len: usize) -> Option<Vec<T>> {
        match self {
            Self::Diagnostic(values) => values.capacity(len),
            Self::Order(values) => values.capacity(len),
        }
    }
    pub(super) fn room<T>(&mut self, target: &mut Vec<T>, count: usize) -> Option<()> {
        match self {
            Self::Diagnostic(values) => values.room(target, count),
            Self::Order(values) => values.room(target, count),
        }
    }
    pub(super) fn push<T>(&mut self, target: &mut Vec<T>, value: T) -> Option<()> {
        match self {
            Self::Diagnostic(values) => values.push(target, value),
            Self::Order(values) => values.push(target, value),
        }
    }

    pub(super) fn fold_event(&mut self, request: ValueFundingRequest) -> Result<(), ()> {
        match self {
            Self::Diagnostic(values) => super::fold_event(values, request),
            Self::Order(values) => values.fold_event(request),
        }
    }
    pub(super) fn fold_overflow(&mut self) {
        match self {
            Self::Diagnostic(values) => super::fold_overflow(values),
            Self::Order(values) => {
                values.stopped.get_or_insert_with(|| stop(EXHAUSTED));
            }
        }
    }
    pub(super) fn fold_failure(&mut self, original: filament_exact::ValueFundingError<()>) {
        match self {
            Self::Diagnostic(values) => super::fold_native_failure(values, original),
            Self::Order(values) => {
                if values.stopped.is_none() {
                    values.stopped = Some(match original {
                        filament_exact::ValueFundingError::Policy(()) => values.admission.stop(),
                        filament_exact::ValueFundingError::Allocation { requested }
                        | filament_exact::ValueFundingError::Capacity { requested } => {
                            allocation(requested)
                        }
                    });
                }
            }
        }
    }
}
