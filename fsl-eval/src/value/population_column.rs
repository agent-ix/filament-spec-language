// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only integer columns and ordered sum proofs.

use std::ops::Range;
use std::sync::LazyLock;

use filament_exact::{
    evaluate_integer_arithmetic, Bounds, Cancel, FieldValue, Integer, IntegerArithmetic, Outcome,
    StorageBudget, StorageClass, Value, ValueType,
};
use filament_semantic_value::declaration::{FieldRef, TypeEnvironment};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

/// An immutable view of already-admitted scalar elements or required integer
/// fields. Projection has no evidence logging or caller budget charges.
#[derive(Clone, Copy)]
pub struct IntegerColumn<'a> {
    rows: &'a [Value],
    field: Option<NamedField<'a>>,
}

#[derive(Clone, Copy)]
struct NamedField<'a> {
    objects: &'a ObjectEnvironment,
    types: &'a TypeEnvironment,
    field: &'a FieldRef,
}

/// Exact bounds for a contiguous range of the column. The fields are private
/// so a consumer can only obtain a subtotal by reading the column or joining
/// adjacent subtotals.
#[derive(Clone)]
pub struct IntegerSubtotal<'a> {
    column: IntegerColumn<'a>,
    rows: Range<usize>,
    negative: i128,
    positive: i128,
}

/// Schedule pure reads and reduce the column, returning a complete subtotal
/// or leaving the original fold to the evaluator.
pub type IntegerColumnReducer =
    for<'a> fn(IntegerColumn<'a>, &Bounds) -> Option<IntegerSubtotal<'a>>;

impl<'a> IntegerColumn<'a> {
    /// View the already-admitted elements of an ordinary scalar collection.
    pub fn scalars(rows: &'a [Value]) -> Self {
        Self { rows, field: None }
    }

    pub(crate) fn named_field(
        rows: &'a [Value],
        objects: &'a ObjectEnvironment,
        types: &'a TypeEnvironment,
        field: &'a FieldRef,
    ) -> Self {
        Self {
            rows,
            field: Some(NamedField {
                objects,
                types,
                field,
            }),
        }
    }

    /// Number of rows, in canonical order.
    pub fn len(self) -> usize {
        self.rows.len()
    }

    /// Whether the column has no rows.
    pub fn is_empty(self) -> bool {
        self.rows.is_empty()
    }

    fn same_source(self, other: IntegerColumn<'_>) -> bool {
        std::ptr::eq(self.rows, other.rows)
            && match (self.field, other.field) {
                (None, None) => true,
                (Some(left), Some(right)) => {
                    std::ptr::eq(left.objects, right.objects)
                        && std::ptr::eq(left.types, right.types)
                        && std::ptr::eq(left.field, right.field)
                }
                _ => false,
            }
    }

    /// Read a range without semantic side effects. A missing, non-integer or
    /// out-of-word cell declines the proposal.
    pub fn subtotal(self, rows: Range<usize>) -> Option<IntegerSubtotal<'a>> {
        self.project_subtotal(rows, |_| {})
    }

    /// Feed the projected signed words to staging while proving the same rows.
    /// A failed projection can leave a prefix in staging. Discard it on failure.
    pub fn project_subtotal(
        self,
        rows: Range<usize>,
        mut stage_word: impl FnMut(i64),
    ) -> Option<IntegerSubtotal<'a>> {
        let mut negative = 0_i128;
        let mut positive = 0_i128;
        for value in self.rows.get(rows.clone())? {
            let value = match self.field {
                Some(named) => {
                    let Value::Reference(reference) = value else {
                        return None;
                    };
                    let FieldValue::Present(value) =
                        named
                            .objects
                            .attribute(named.types, reference, named.field)?
                    else {
                        return None;
                    };
                    value
                }
                None => value,
            };
            let Value::Integer(integer) = value else {
                return None;
            };
            let word = integer_word(integer)?;
            negative = negative.checked_add(i128::from(word.min(0)))?;
            positive = positive.checked_add(i128::from(word.max(0)))?;
            stage_word(word);
        }
        Some(IntegerSubtotal {
            column: self,
            rows,
            negative,
            positive,
        })
    }

    /// Settle a complete proof for this column if every operand and partial
    /// sum fits the fixed-width path, value limits and declared domain.
    #[implements("FR-1077-AC-2")]
    pub fn exact_total(
        self,
        subtotal: IntegerSubtotal<'_>,
        value_type: &ValueType,
        bounds: &Bounds,
    ) -> Option<i64> {
        if self.is_empty()
            || !self.same_source(subtotal.column)
            || subtotal.rows != (0..self.len())
            || bounds.limits().value_occurrences == 0
        {
            return None;
        }
        let low = Integer::from(i64::try_from(subtotal.negative).ok()?);
        let high = Integer::from(i64::try_from(subtotal.positive).ok()?);
        if low.magnitude_bits().max(high.magnitude_bits()) > bounds.limits().integer_bits {
            return None;
        }
        match value_type {
            ValueType::Integer => {}
            ValueType::Int(interval) if interval.lower() <= &low && &high <= interval.upper() => {}
            _ => return None,
        }
        i64::try_from(subtotal.negative.checked_add(subtotal.positive)?).ok()
    }
}

impl IntegerSubtotal<'_> {
    /// Check a proposed signed subtotal against this host-proven range.
    #[must_use]
    pub fn matches_word(&self, proposed: i64) -> bool {
        self.negative.checked_add(self.positive) == Some(i128::from(proposed))
    }

    /// Compose adjacent, disjoint ranges of the same admitted column.
    pub fn join(self, right: Self) -> Option<Self> {
        if self.rows.end != right.rows.start || !self.column.same_source(right.column) {
            return None;
        }
        Some(Self {
            column: self.column,
            rows: self.rows.start..right.rows.end,
            negative: self.negative.checked_add(right.negative)?,
            positive: self.positive.checked_add(right.positive)?,
        })
    }
}

fn integer_word(integer: &Integer) -> Option<i64> {
    if let Some(positive) = integer.to_u64() {
        return i64::try_from(positive).ok();
    }
    if !integer.is_negative() || integer.magnitude_bits() > 64 {
        return None;
    }
    // An inline negation needs no workspace. Use a private bounds owner, so
    // a speculative conversion never polls a semantic cancellation handle.
    static BOUNDS: LazyLock<Bounds> = LazyLock::new(|| {
        Bounds::new(
            fsl_foundation::setting::default_value_limits(),
            Cancel::new(),
        )
    });
    static STORAGE: LazyLock<StorageBudget> =
        LazyLock::new(|| StorageBudget::new(StorageClass::Workspace, 0));
    let Outcome::Completed(magnitude) =
        evaluate_integer_arithmetic(IntegerArithmetic::Negate(integer), None, &BOUNDS, &STORAGE)
    else {
        return None;
    };
    i64::try_from(-i128::from(magnitude.to_u64()?)).ok()
}
