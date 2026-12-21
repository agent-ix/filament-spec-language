// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-149's first-match conversion classes, based only on declared types.
use super::exact_ops::Exact;
use filament_exact::{Integer, Stop, ValueType};
use filament_semantic_value::declaration::admits_equality_conversion;
use filament_semantic_value::quantity::{UnitScope, UnitTable};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Class {
    Exact,
    ScaleReduction,
    RationalNarrowing,
    RangeNarrowing,
}

/// The class of converting `source` to `target`, the exact-equality test run
/// under `exact`.
///
/// # Errors
///
/// The [`Stop`] of the equality-conversion test.
pub(super) fn classify(
    source: &ValueType,
    target: &ValueType,
    exact: Exact<'_>,
) -> Result<Option<Class>, Stop> {
    use ValueType::{Decimal, Int, Integer as UnboundedInteger, Rational};
    if !matches!(source, UnboundedInteger | Int(_) | Rational(_) | Decimal(_))
        || !matches!(target, UnboundedInteger | Int(_) | Rational(_) | Decimal(_))
    {
        return Ok(None);
    }
    if admits_equality_conversion(
        source,
        target,
        &UnitScope::new(&UnitTable::default()),
        exact.bounds(),
        exact.storage(),
    )? {
        return Ok(Some(Class::Exact));
    }
    Ok(match (source, target) {
        (Decimal(from), Decimal(to)) if from.max_scale() > to.max_scale() => {
            Some(Class::ScaleReduction)
        }
        (Rational(from), Decimal(_)) if from.denominator().upper() > &Integer::one() => {
            Some(Class::ScaleReduction)
        }
        (Rational(_), Rational(_)) => Some(Class::RationalNarrowing),
        (UnboundedInteger | Int(_), _)
        | (Decimal(_), Rational(_) | Decimal(_))
        | (Rational(_), UnboundedInteger | Int(_))
        | (Rational(_), Decimal(_)) => Some(Class::RangeNarrowing),
        (Decimal(from), UnboundedInteger | Int(_)) if from.max_scale() == 0 => {
            Some(Class::RangeNarrowing)
        }
        _ => None,
    })
}
