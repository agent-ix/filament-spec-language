// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked IEEE conversions through the Exact owner.

use filament_contract_model::{LawRole, OperationModeKind};
use filament_exact::{
    convert_ieee_width, exact_to_ieee, ieee_to_exact, Bounds, ExactScalar, FloatType, IeeeFlags,
    IeeeWidth, Outcome, RoundingMode, Stop, StorageBudget, Value, ValueType, IEEE_DEFINITION,
};

use super::{CatalogLaw, OperationId, ScalarObservation};

pub(super) fn has_checked_profile(law: &CatalogLaw<'_>) -> bool {
    let Ok(checked) = law.checked().read() else {
        return false;
    };
    let [profile] = checked.laws else {
        return false;
    };
    profile.role == LawRole::IeeeProfile
        && profile.definition.authority.as_ref() == "agent-ix"
        && profile.definition.identity.as_ref() == IEEE_DEFINITION
}

pub(super) fn checked_rounding(law: &CatalogLaw<'_>) -> Option<RoundingMode> {
    let mode = law.checked().read().ok()?.mode?;
    (mode.kind == OperationModeKind::Rounding)
        .then(|| RoundingMode::from_code(mode.value))
        .flatten()
}

#[derive(Clone, Copy)]
pub(crate) enum IeeeConversion {
    Narrow(RoundingMode),
    Widen,
    FromExact(RoundingMode),
    ToRational,
}

impl IeeeConversion {
    pub(super) fn from_checked(law: &CatalogLaw<'_>) -> Option<Self> {
        let checked = law.checked().read().ok()?;
        if !has_checked_profile(law) {
            return None;
        }
        let rounding = || checked_rounding(law);
        match law.operation() {
            OperationId::IeeeToFloat32 => rounding().map(Self::Narrow),
            OperationId::IeeeToFloat64 if checked.mode.is_none() => Some(Self::Widen),
            OperationId::IeeeFromExact => rounding().map(Self::FromExact),
            OperationId::IeeeToRational if checked.mode.is_none() => Some(Self::ToRational),
            _ => None,
        }
    }

    fn float_target(self, target: &ValueType) -> Option<FloatType> {
        let ValueType::Float(target) = target else {
            return None;
        };
        let valid = match self {
            Self::Narrow(mode) => {
                target.width() == IeeeWidth::Binary32 && target.rounding() == mode
            }
            Self::Widen => target.width() == IeeeWidth::Binary64,
            Self::FromExact(mode) => target.rounding() == mode,
            Self::ToRational => false,
        };
        valid.then_some(*target)
    }

    pub(super) fn admits(self, source: &ValueType, target: &ValueType) -> bool {
        match self {
            Self::Narrow(_) => {
                matches!(source, ValueType::Float(source) if source.width() == IeeeWidth::Binary64)
                    && self.float_target(target).is_some()
            }
            Self::Widen => {
                matches!(source, ValueType::Float(source) if source.width() == IeeeWidth::Binary32)
                    && self.float_target(target).is_some()
            }
            Self::FromExact(_) => {
                matches!(
                    source,
                    ValueType::Integer
                        | ValueType::Int(_)
                        | ValueType::Rational(_)
                        | ValueType::Decimal(_)
                ) && self.float_target(target).is_some()
            }
            Self::ToRational => {
                matches!(source, ValueType::Float(_)) && matches!(target, ValueType::Rational(_))
            }
        }
    }

    pub(super) fn evaluate(
        self,
        source: &Value,
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(Value, Option<ScalarObservation>)>, Stop> {
        if let Self::ToRational = self {
            let (Value::Float(value), ValueType::Rational(domain)) = (source, target) else {
                return Ok(None);
            };
            return match ieee_to_exact(*value, domain, bounds, storage) {
                Outcome::Completed(result) => Ok(Some((
                    Value::Rational(result.value().checked_copy(bounds, storage)?),
                    result.loss().map(ScalarObservation::IeeeExactLoss),
                ))),
                Outcome::Stopped(stop) => Err(stop),
            };
        }
        let Some(target) = self.float_target(target) else {
            return Ok(None);
        };
        let outcome = match (self, source) {
            (Self::Narrow(_), Value::Float(value)) if value.width() == IeeeWidth::Binary64 => {
                convert_ieee_width(*value, target.width(), target.rounding(), bounds, storage)
            }
            (Self::Widen, Value::Float(value)) if value.width() == IeeeWidth::Binary32 => {
                convert_ieee_width(*value, target.width(), target.rounding(), bounds, storage)
            }
            (Self::FromExact(_), source) => {
                let scalar = match source {
                    Value::Integer(value) => ExactScalar::Integer(value),
                    Value::Rational(value) => ExactScalar::Rational(value),
                    Value::Decimal(value) => ExactScalar::Decimal(value),
                    _ => return Ok(None),
                };
                exact_to_ieee(scalar, target.width(), target.rounding(), bounds, storage)
            }
            _ => return Ok(None),
        };
        match outcome {
            Outcome::Completed(result) => Ok(Some((
                Value::Float(result.value()),
                (result.flags() != IeeeFlags::EMPTY)
                    .then_some(ScalarObservation::IeeeFlags(result.flags())),
            ))),
            Outcome::Stopped(stop) => Err(stop),
        }
    }
}
