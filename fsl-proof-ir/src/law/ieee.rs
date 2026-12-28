// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked IEEE operations through the Exact owner.

use filament_contract_model::LawRole;
use filament_exact::{
    compare_ieee, convert_ieee_width, evaluate_ieee, exact_to_ieee, ieee_to_exact, Bounds,
    ExactScalar, FloatType, IeeeComparison, IeeeFlags, IeeeOperation, IeeeResult, IeeeWidth,
    Outcome, RoundingMode, Stop, StorageBudget, Value, ValueType, IEEE_DEFINITION,
};
use ix_trace_rs::implements;

use super::{CatalogLaw, OperationId, ScalarEvaluation, ScalarObservation};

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
        let rounding = || law.rounding_mode();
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
            Outcome::Completed(result) => Ok(Some((Value::Float(result.value()), flags(result)))),
            Outcome::Stopped(stop) => Err(stop),
        }
    }
}

fn flags(result: IeeeResult) -> Option<ScalarObservation> {
    (result.flags() != IeeeFlags::EMPTY).then_some(ScalarObservation::IeeeFlags(result.flags()))
}

#[derive(Clone, Copy)]
pub(crate) enum IeeeApplication {
    Arithmetic(IeeeArithmetic),
    Compare(IeeeComparison),
}

#[derive(Clone, Copy)]
pub(crate) struct IeeeArithmetic {
    width: IeeeWidth,
    operation: IeeeOperation<()>,
    mode: Option<RoundingMode>,
}

impl IeeeApplication {
    #[implements("FSpec-FR-840-AC-1")]
    pub(super) fn from_checked(law: &CatalogLaw<'_>) -> Option<Self> {
        use IeeeOperation::{
            Add, Divide, FusedMultiplyAdd, Multiply, Negate, SquareRoot, Subtract,
        };
        use IeeeWidth::{Binary32, Binary64};
        let comparison = match law.operation() {
            OperationId::IeeeNumericEqual => Some(IeeeComparison::NumericEqual),
            OperationId::IeeeTotalOrder => Some(IeeeComparison::TotalOrder),
            OperationId::IeeeBitIdentical => Some(IeeeComparison::BitIdentical),
            _ => None,
        };
        if let Some(comparison) = comparison {
            return (has_checked_profile(law) && law.checked().read().ok()?.mode.is_none())
                .then_some(Self::Compare(comparison));
        }
        let (width, operation) = match law.operation() {
            OperationId::IeeeFloat32Add => (Binary32, Add((), ())),
            OperationId::IeeeFloat32Sub => (Binary32, Subtract((), ())),
            OperationId::IeeeFloat32Mul => (Binary32, Multiply((), ())),
            OperationId::IeeeFloat32Div => (Binary32, Divide((), ())),
            OperationId::IeeeFloat32Sqrt => (Binary32, SquareRoot(())),
            OperationId::IeeeFloat32Fma => (Binary32, FusedMultiplyAdd((), (), ())),
            OperationId::IeeeFloat32Negate => (Binary32, Negate(())),
            OperationId::IeeeFloat64Add => (Binary64, Add((), ())),
            OperationId::IeeeFloat64Sub => (Binary64, Subtract((), ())),
            OperationId::IeeeFloat64Mul => (Binary64, Multiply((), ())),
            OperationId::IeeeFloat64Div => (Binary64, Divide((), ())),
            OperationId::IeeeFloat64Sqrt => (Binary64, SquareRoot(())),
            OperationId::IeeeFloat64Fma => (Binary64, FusedMultiplyAdd((), (), ())),
            OperationId::IeeeFloat64Negate => (Binary64, Negate(())),
            _ => return None,
        };
        if !has_checked_profile(law) {
            return None;
        }
        let mode = if matches!(operation, Negate(())) {
            if law.checked().read().ok()?.mode.is_some() {
                return None;
            }
            None
        } else {
            Some(law.rounding_mode()?)
        };
        Some(Self::Arithmetic(IeeeArithmetic {
            width,
            operation,
            mode,
        }))
    }

    pub(super) fn admits<'a>(
        self,
        mut operands: impl ExactSizeIterator<Item = &'a ValueType>,
        target: &ValueType,
    ) -> bool {
        match self {
            Self::Arithmetic(arithmetic) => {
                arithmetic.target(target).is_some()
                    && operands.len() == arithmetic.arity()
                    && operands.all(|operand| operand == target)
            }
            Self::Compare(_) => {
                matches!(target, ValueType::Boolean)
                    && operands.len() == 2
                    && matches!((operands.next(), operands.next()),
                        (Some(ValueType::Float(left)), Some(ValueType::Float(right)))
                        if left.width() == right.width())
            }
        }
    }

    #[implements("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
    pub(super) fn evaluate(
        self,
        operands: &[&Value],
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ScalarEvaluation>, Stop> {
        match self {
            Self::Arithmetic(arithmetic) => arithmetic.evaluate(operands, target, bounds, storage),
            Self::Compare(comparison) => {
                let ([Value::Float(left), Value::Float(right)], ValueType::Boolean) =
                    (operands, target)
                else {
                    return Ok(None);
                };
                match compare_ieee(comparison, *left, *right, bounds, storage) {
                    Ok(Outcome::Completed(value)) => {
                        Ok(Some(ScalarEvaluation::Value(Value::Boolean(value), None)))
                    }
                    Ok(Outcome::Stopped(stop)) => Err(stop),
                    Err(_) => Ok(None),
                }
            }
        }
    }
}

impl IeeeArithmetic {
    fn arity(self) -> usize {
        match self.operation {
            IeeeOperation::Negate(()) | IeeeOperation::SquareRoot(()) => 1,
            IeeeOperation::Add((), ())
            | IeeeOperation::Subtract((), ())
            | IeeeOperation::Multiply((), ())
            | IeeeOperation::Divide((), ()) => 2,
            IeeeOperation::FusedMultiplyAdd((), (), ()) => 3,
        }
    }

    fn target(self, target: &ValueType) -> Option<FloatType> {
        let ValueType::Float(target) = target else {
            return None;
        };
        (self.width == target.width() && self.mode.is_none_or(|mode| mode == target.rounding()))
            .then_some(*target)
    }

    fn evaluate(
        self,
        operands: &[&Value],
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ScalarEvaluation>, Stop> {
        let Some(target) = self.target(target) else {
            return Ok(None);
        };
        if !operands
            .iter()
            .all(|operand| matches!(operand, Value::Float(value) if value.width() == self.width))
        {
            return Ok(None);
        }
        let operation = match (self.operation, operands) {
            (IeeeOperation::Negate(()), [Value::Float(a)]) => IeeeOperation::Negate(*a),
            (IeeeOperation::SquareRoot(()), [Value::Float(a)]) => IeeeOperation::SquareRoot(*a),
            (IeeeOperation::Add((), ()), [Value::Float(a), Value::Float(b)]) => {
                IeeeOperation::Add(*a, *b)
            }
            (IeeeOperation::Subtract((), ()), [Value::Float(a), Value::Float(b)]) => {
                IeeeOperation::Subtract(*a, *b)
            }
            (IeeeOperation::Multiply((), ()), [Value::Float(a), Value::Float(b)]) => {
                IeeeOperation::Multiply(*a, *b)
            }
            (IeeeOperation::Divide((), ()), [Value::Float(a), Value::Float(b)]) => {
                IeeeOperation::Divide(*a, *b)
            }
            (
                IeeeOperation::FusedMultiplyAdd((), (), ()),
                [Value::Float(a), Value::Float(b), Value::Float(c)],
            ) => IeeeOperation::FusedMultiplyAdd(*a, *b, *c),
            _ => return Ok(None),
        };
        match evaluate_ieee(operation, target.rounding(), bounds, storage) {
            Ok(Outcome::Completed(result)) => Ok(Some(ScalarEvaluation::Value(
                Value::Float(result.value()),
                flags(result),
            ))),
            Ok(Outcome::Stopped(stop)) => Err(stop),
            Err(_) => Ok(None),
        }
    }
}
