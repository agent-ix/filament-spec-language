// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact scalar conversion for an already checked and read operand.

use std::collections::BTreeMap;

use filament_exact::{Bounds, CheckedInvariantCause, Refusal, SemanticStop, Stop, StorageBox};
use filament_exact::{StorageBudget, Value, ValueType};
use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::declaration::{
    admits_equality_conversion, operand_value, EqualityOperand, OperandValue, TypeEnvironment,
};
use filament_semantic_value::quantity::UnitScope;
use ix_trace_rs::implements;

use crate::value_stop::refused;

/// An exact rational cannot be placed in unbounded `Integer`. The target
/// has no interval for a kernel domain-refusal payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NonintegralNarrowing;

impl CatalogCoded for NonintegralNarrowing {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("undefined_expression", "unproved-range")
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::new())
    }

    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        _output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        Ok(Some(()))
    }
}

/// Why an already checked exact scalar conversion stopped.
pub enum ScalarConversionStop {
    /// A typed exact kernel stop.
    Kernel(Stop),
    /// Fractional narrowing to the unbounded Integer type has no target interval.
    Nonintegral(NonintegralNarrowing),
}

impl From<Stop> for ScalarConversionStop {
    fn from(stop: Stop) -> Self {
        Self::Kernel(stop)
    }
}

/// Evaluate a standalone scalar conversion for an already read operand.
///
/// # Errors
/// Returns the original kernel stop or the typed standalone narrowing refusal.
#[implements("FR-093-AC-67", "FR-563-AC-23")]
pub fn convert_exact_scalar<'a>(
    types: &TypeEnvironment,
    operand: &EqualityOperand,
    value: &'a Value,
    source_type: &ValueType,
    target_type: &ValueType,
    units: &UnitScope<'_>,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<OperandValue<'a>, ScalarConversionStop> {
    if matches!(target_type, ValueType::Integer)
        && source_type.admits(value, bounds, storage)?
        && matches!(value, Value::Rational(value) if !value.is_integer())
    {
        return Err(ScalarConversionStop::Nonintegral(NonintegralNarrowing));
    }
    let converted = operand_value(types, operand, value, units, bounds, storage);
    if let Some(stop) =
        standalone_refusal(&converted, source_type, target_type, units, bounds, storage)?
    {
        return Err(stop.into());
    }
    converted.map_err(Into::into)
}

/// Standalone narrowing in Kernel mode exposes the refused target domain.
#[implements("FR-093-AC-67")]
fn standalone_refusal<T>(
    result: &Result<T, Stop>,
    source_type: &ValueType,
    target_type: &ValueType,
    units: &UnitScope<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Stop>, Stop> {
    let Some(stop) = result.as_ref().err() else {
        return Ok(None);
    };
    let numeric_source = matches!(
        source_type,
        ValueType::Integer | ValueType::Int(_) | ValueType::Rational(_) | ValueType::Decimal(_)
    );
    let narrowing = numeric_source
        && !admits_equality_conversion(source_type, target_type, units, bounds, storage)?;
    Ok(Some(match (stop, target_type) {
        (
            Stop::Semantic(SemanticStop::Refused(Refusal::CheckedInvariant {
                cause:
                    CheckedInvariantCause::EqualityOperandTargetNotAdmitted
                    | CheckedInvariantCause::EqualityConversionShapeMismatch,
            })),
            ValueType::Int(target),
        ) if narrowing => refused(Refusal::IntegerOutOfDomain {
            target: StorageBox::admitted(target.checked_copy(bounds, storage)?, bounds, storage)?,
        }),
        (
            Stop::Semantic(SemanticStop::Refused(Refusal::CheckedInvariant {
                cause: CheckedInvariantCause::EqualityOperandTargetNotAdmitted,
            })),
            ValueType::Rational(target),
        ) if narrowing => refused(Refusal::RationalOutOfDomain {
            target: StorageBox::admitted(target.checked_copy(bounds, storage)?, bounds, storage)?,
        }),
        (
            Stop::Semantic(SemanticStop::Refused(Refusal::CheckedInvariant {
                cause: CheckedInvariantCause::EqualityOperandTargetNotAdmitted,
            })),
            ValueType::Decimal(target),
        ) if narrowing => refused(Refusal::DecimalOutOfDomain {
            target: StorageBox::admitted(target.checked_copy(bounds, storage)?, bounds, storage)?,
        }),
        _ => return Ok(None),
    }))
}
