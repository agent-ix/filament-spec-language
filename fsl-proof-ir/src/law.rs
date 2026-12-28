// SPDX-License-Identifier: AGPL-3.0-or-later
//! The immutable law of a checked application or structural operation.

use filament_contract_model::{CheckedApplicationOperation, LawRole, OperationModeKind};
use filament_exact::{
    divide, evaluate_integer_arithmetic, modulo, order_numbers, planned_equality, Bounds,
    CollectionKind, ComparisonOperator, DivisionMember, DivisionProfile, IeeeExactLoss, IeeeFlags,
    IntegerArithmetic, IntegerDomain, OrderedOperands, OrderingOperator, Outcome, Refusal,
    SemanticStop, Stop, StorageBox, StorageBudget, Value, ValueType,
};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::quantity::UnitScope;
use ix_trace_rs::implements;

pub use fsl_eval_kernel::collections::Visit as CollectionVisit;

use crate::term::{AdmittedEnumMembers, Instantiation, Occurrence, Profile, ShapeId};

mod decimal;
mod ieee;
mod quantity;
mod rational;
mod text;
use decimal::DecimalApplication;
use ieee::{IeeeApplication, IeeeConversion};
use quantity::{QuantityApplication, QuantitySource};
use rational::RationalApplication;
use text::TextApplication;

/// An observation retained by a reached scalar primitive in the proof program.
#[derive(Debug, Eq, PartialEq)]
pub enum ScalarObservation {
    /// The IEEE operation's nonempty exception flags.
    IeeeFlags(IeeeFlags),
    /// Information lost when converting an IEEE value to an exact rational.
    IeeeExactLoss(IeeeExactLoss),
    /// Rounding loss retained by the checked quantity's Decimal carrier.
    DecimalLoss(filament_exact::DecimalLoss),
}

pub(crate) enum ScalarEvaluation {
    Value(Value, Option<ScalarObservation>),
    Quantity(fsl_eval_kernel::quantity_conversion::QuantityConversion),
    IncompleteCollection(usize),
}

impl ScalarEvaluation {
    pub(crate) fn take_observation(
        &mut self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ScalarObservation>, Stop> {
        match self {
            Self::Value(_, event) => Ok(event.take()),
            Self::IncompleteCollection(_) => Ok(None),
            Self::Quantity(conversion) => Ok(conversion
                .copy_loss(bounds, storage)?
                .map(ScalarObservation::DecimalLoss)),
        }
    }

    pub(crate) fn into_value(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Value, Stop> {
        match self {
            Self::Value(value, _) => Ok(value),
            Self::IncompleteCollection(_) => {
                unreachable!("the original incomplete collection is settled first")
            }
            Self::Quantity(conversion) => conversion
                .into_quantity(bounds, storage)
                .map(Value::Quantity),
        }
    }
}

/// The semantic recipes in ADR-005 §5.2.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Recipe {
    /// Ordered Boolean evaluation.
    Boolean,
    /// Exact integer arithmetic and division laws.
    Integral,
    /// Reduced rational arithmetic.
    Fraction,
    /// Decimal placement, checks and loss.
    Decimal,
    /// Quantity arithmetic and checked unit conversion.
    Quantity,
    /// IEEE operations and observed exceptions.
    Ieee,
    /// Text and string conversions.
    Text,
    /// Equality, identity, transport and native bytes.
    Identity,
    /// Checked selection, narrowing and control.
    Control,
    /// Collection construction and finite iteration.
    Collection,
    /// Bound access, dispatch and invocation.
    Invocation,
    /// Protocol, state and temporal primitives.
    Temporal,
}

/// One cross-operand constraint of the published signature.
#[derive(Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct SignatureConstraint {
    /// The catalog's constraint kind.
    pub kind: &'static str,
    /// Checked operand positions in order.
    pub operands: &'static [u32],
    /// A catalog family when the constraint requires one.
    pub family: Option<&'static str>,
}

/// An immutable signature generated from the authoritative catalog entry.
#[derive(Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct Signature {
    /// Exact operation identity.
    pub identity: &'static str,
    /// The operator class.
    pub operator: &'static str,
    /// The catalog families for the fixed operands, in application order.
    pub operands: &'static [&'static str],
    /// The optional family of all remaining operands.
    pub rest: Option<&'static str>,
    /// The result form.
    pub result: &'static str,
    /// Required checked law roles.
    pub laws: &'static [&'static str],
    /// Required mode family.
    pub mode: Option<&'static str>,
    /// Required semantic member kind.
    pub member: Option<&'static str>,
    /// Ordered cross-operand conditions.
    pub constraints: &'static [SignatureConstraint],
    /// The source of recursively compared leaves, when applicable.
    pub leaves: Option<&'static str>,
}

include!(concat!(env!("OUT_DIR"), "/catalog.rs"));

/// A non-catalog operation with a closed structural meaning.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operator {
    /// Run only the selected branch.
    Branch,
    /// Read the currently active sum arm.
    ActiveArm,
    /// Read a value under the declared binding.
    Read,
}

/// A catalog law with its actual checked mode, members and constraints.
#[derive(Debug)]
pub struct CatalogLaw<'a> {
    operation: OperationId,
    checked: &'a CheckedApplicationOperation,
    profile: Option<Profile>,
    quantity: Option<QuantitySource<'a>>,
    enum_members: Option<AdmittedEnumMembers<'a>>,
}

impl<'a> CatalogLaw<'a> {
    /// Bind the law to the operation admitted by the checked package reader.
    #[implements("FSpec-FR-840-AC-1")]
    pub fn from_checked(
        checked: &'a CheckedApplicationOperation,
        profile: Profile,
    ) -> Option<Self> {
        let operation = OperationId::from_identity(checked.read().ok()?.identity)?;
        Some(Self {
            operation,
            checked,
            profile: Some(profile),
            quantity: None,
            enum_members: None,
        })
    }

    /// Bind an admitted operation with an exact, profile-independent evaluator.
    #[implements("FSpec-FR-840-AC-1")]
    pub(crate) fn exact(checked: &'a CheckedApplicationOperation) -> Option<Self> {
        let operation = OperationId::from_identity(checked.read().ok()?.identity)?;
        let law = Self {
            operation,
            checked,
            profile: None,
            quantity: None,
            enum_members: None,
        };
        law.exact_application()?;
        Some(law)
    }

    /// Bind the catalog's lexical scope operation to its admitted arguments.
    pub(crate) fn scoped_binding(checked: &'a CheckedApplicationOperation) -> Option<Self> {
        let operation = OperationId::from_identity(checked.read().ok()?.identity)?;
        (operation == OperationId::ControlLet).then_some(Self {
            operation,
            checked,
            profile: None,
            quantity: None,
            enum_members: None,
        })
    }

    pub(crate) fn collection_query(checked: &'a CheckedApplicationOperation) -> Option<Self> {
        let operation = OperationId::from_identity(checked.read().ok()?.identity)?;
        let law = Self {
            operation,
            checked,
            profile: None,
            quantity: None,
            enum_members: None,
        };
        (law.collection_visit().is_some() || law.accumulation()).then_some(law)
    }

    /// Whether the original collection application accumulates a total.
    pub fn accumulation(&self) -> bool {
        matches!(
            self.operation,
            OperationId::CollectionFold | OperationId::CollectionReduce
        )
    }

    /// The checked query's native visit, including the map stage of `flatMap`.
    pub fn collection_visit(&self) -> Option<CollectionVisit> {
        match self.operation {
            OperationId::CollectionCount => Some(CollectionVisit::Count),
            OperationId::CollectionExists => Some(CollectionVisit::Exists),
            OperationId::CollectionFilter => Some(CollectionVisit::Filter),
            OperationId::CollectionForall => Some(CollectionVisit::Forall),
            OperationId::CollectionMap | OperationId::CollectionFlatMap => {
                Some(CollectionVisit::Map)
            }
            OperationId::CollectionSumInteger
            | OperationId::CollectionSumRational
            | OperationId::CollectionSumDecimal
            | OperationId::CollectionSumFloat32
            | OperationId::CollectionSumFloat64
            | OperationId::CollectionSumQuantity
            | OperationId::CollectionSumCarriedQuantity => Some(CollectionVisit::Sum),
            _ => None,
        }
    }

    pub(crate) fn admits_flat_map(
        &self,
        source: &ValueType,
        body: &ValueType,
        result: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        let (
            ValueType::Collection(source),
            ValueType::Collection(inner),
            ValueType::Collection(result),
        ) = (source, body, result)
        else {
            return Ok(false);
        };
        Ok(self.operation == OperationId::CollectionFlatMap
            && source.kind() == result.kind()
            && (!source.kind().is_ordered() || inner.kind().is_ordered())
            && inner
                .element()
                .try_eq_bounded(result.element(), bounds, storage)?)
    }

    pub(crate) fn admits_sum(
        &self,
        summand: &ValueType,
        total: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        Ok(match self.operation {
            OperationId::CollectionSumInteger => matches!(
                (summand, total),
                (
                    ValueType::Integer | ValueType::Int(_),
                    ValueType::Integer | ValueType::Int(_)
                )
            ),
            OperationId::CollectionSumRational => {
                matches!(
                    (summand, total),
                    (ValueType::Rational(_), ValueType::Rational(_))
                )
            }
            OperationId::CollectionSumDecimal => {
                matches!(
                    (summand, total),
                    (ValueType::Decimal(_), ValueType::Decimal(total))
                        if self.rounding_mode() == Some(total.rounding())
                )
            }
            OperationId::CollectionSumFloat32 | OperationId::CollectionSumFloat64 => {
                let (ValueType::Float(summand), ValueType::Float(total)) = (summand, total) else {
                    return Ok(false);
                };
                let width = if self.operation == OperationId::CollectionSumFloat32 {
                    filament_exact::IeeeWidth::Binary32
                } else {
                    filament_exact::IeeeWidth::Binary64
                };
                summand == total
                    && total.width() == width
                    && self.has_ieee_sum_profile()
                    && self.rounding_mode() == Some(total.rounding())
            }
            OperationId::CollectionSumQuantity | OperationId::CollectionSumCarriedQuantity => {
                let Some(source) = self.quantity else {
                    return Ok(false);
                };
                let rounding = match (self.operation, total) {
                    (OperationId::CollectionSumQuantity, ValueType::Quantity(_)) => {
                        filament_exact::RoundingMode::Exact
                    }
                    (
                        OperationId::CollectionSumCarriedQuantity,
                        ValueType::CarriedQuantity(target),
                    ) => quantity::carrier_rounding(target.carrier()),
                    _ => return Ok(false),
                };
                self.rounding_mode() == Some(rounding)
                    && source.domain.try_eq_bounded(summand, bounds, storage)?
                    && summand.try_eq_bounded(total, bounds, storage)?
            }
            _ => false,
        })
    }

    pub(crate) fn quantity_sum(&self) -> bool {
        matches!(
            self.operation,
            OperationId::CollectionSumQuantity | OperationId::CollectionSumCarriedQuantity
        )
    }

    pub(crate) fn sum_units(&self) -> Option<UnitScope<'a>> {
        let source = self.quantity?;
        (self.operation == OperationId::CollectionSumQuantity)
            .then(|| UnitScope::new(source.units.table()))
    }

    fn rounding_mode(&self) -> Option<filament_exact::RoundingMode> {
        let mode = self.checked().read().ok()?.mode?;
        (mode.kind == OperationModeKind::Rounding)
            .then(|| filament_exact::RoundingMode::from_code(mode.value))
            .flatten()
    }

    pub(crate) fn has_ieee_sum_profile(&self) -> bool {
        matches!(
            self.operation,
            OperationId::CollectionSumFloat32 | OperationId::CollectionSumFloat64
        ) && ieee::has_checked_profile(self)
    }

    /// The operation's original catalog identity.
    pub const fn operation(&self) -> OperationId {
        self.operation
    }

    /// The original checked member, law, mode and leaves.
    pub const fn checked(&self) -> &'a CheckedApplicationOperation {
        self.checked
    }

    /// The checked evaluation profile when the operation depends on one.
    pub const fn profile(&self) -> Option<Profile> {
        self.profile
    }

    pub(crate) fn bind_quantity(
        &mut self,
        domain: &'a ValueType,
        units: &'a fsl_package_base::unit_world::AdmittedUnitWorld<'a>,
    ) {
        self.quantity = Some(QuantitySource { domain, units });
    }

    pub(crate) fn bind_enum_members(&mut self, members: AdmittedEnumMembers<'a>) {
        self.enum_members = Some(members);
    }

    pub(crate) fn exact_application(&self) -> Option<ExactApplication<'a>> {
        match self.operation {
            OperationId::EnumLt => Some(ExactApplication::EnumOrder(
                ComparisonOperator::Less,
                self.enum_members,
            )),
            OperationId::EnumLe => Some(ExactApplication::EnumOrder(
                ComparisonOperator::LessOrEqual,
                self.enum_members,
            )),
            OperationId::EnumGt => Some(ExactApplication::EnumOrder(
                ComparisonOperator::Greater,
                self.enum_members,
            )),
            OperationId::EnumGe => Some(ExactApplication::EnumOrder(
                ComparisonOperator::GreaterOrEqual,
                self.enum_members,
            )),
            OperationId::QuantityConvert => {
                QuantityApplication::from_checked(self).map(ExactApplication::QuantityConvert)
            }
            OperationId::CollectionRemoveOne => Some(ExactApplication::CollectionRemoveOne),
            OperationId::IeeeToFloat32
            | OperationId::IeeeToFloat64
            | OperationId::IeeeToRational
            | OperationId::IeeeFromExact => {
                IeeeConversion::from_checked(self).map(ExactApplication::Ieee)
            }
            OperationId::IntegerDiv | OperationId::IntegerRem => {
                let [law] = self.checked.read().ok()?.laws else {
                    return None;
                };
                // The reader authenticated the complete definition against the catalog.
                if law.role != LawRole::IntegerDivision {
                    return None;
                }
                let profile = DivisionProfile::ALL.into_iter().find(|profile| {
                    profile.definition_identity() == law.definition.identity.as_ref()
                })?;
                let member = if self.operation == OperationId::IntegerDiv {
                    DivisionMember::Quotient
                } else {
                    DivisionMember::Remainder
                };
                Some(ExactApplication::IntegerDivision(profile, member))
            }
            operation => STRICT_EXACT
                .iter()
                .find(|(id, _)| *id == operation)
                .map(|(_, evaluator)| *evaluator)
                .or_else(|| {
                    RationalApplication::from_operation(operation).map(ExactApplication::Rational)
                })
                .or_else(|| DecimalApplication::from_checked(self).map(ExactApplication::Decimal))
                .or_else(|| {
                    IeeeApplication::from_checked(self).map(ExactApplication::IeeeOperation)
                })
                .or_else(|| TextApplication::from_checked(self).map(ExactApplication::Text)),
        }
    }
}

/// The strict exact operations currently connected to their native evaluator.
#[derive(Clone, Copy)]
pub(crate) enum ExactApplication<'a> {
    IntegerOrder(OrderingOperator),
    EnumOrder(ComparisonOperator, Option<AdmittedEnumMembers<'a>>),
    IntegerNegate,
    IntegerBinary(IntegerBinary),
    IntegerDivision(DivisionProfile, DivisionMember),
    IntegerModulus,
    BooleanNot,
    BooleanEquality(EqualityOperator),
    IntegerEquality(EqualityOperator),
    StringEquality(EqualityOperator),
    BytesEquality(EqualityOperator),
    JsonObjectEquality(EqualityOperator),
    ReferenceEquality(EqualityOperator),
    UuidEquality(EqualityOperator),
    TimestampEquality(EqualityOperator),
    OptionPresent,
    OptionValue,
    Rational(RationalApplication),
    RationalNarrow,
    Decimal(DecimalApplication),
    QuantityConvert(QuantityApplication<'a>),
    Text(TextApplication<'a>),
    ReferenceUpcast,
    CollectionLiteral(CollectionKind),
    CollectionSize,
    BytesLength,
    CollectionContains,
    CollectionConvert,
    CollectionFlatten,
    CollectionDropFirst(CollectionKind),
    CollectionRemoveOne,
    Ieee(IeeeConversion),
    IeeeOperation(IeeeApplication),
}

#[derive(Clone, Copy)]
pub(crate) enum IntegerBinary {
    Add,
    Subtract,
    Multiply,
}

impl ExactApplication<'_> {
    pub(crate) fn admits_domains<'a>(
        self,
        mut operands: impl ExactSizeIterator<Item = &'a ValueType>,
        result: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        let is_integer =
            |operand: &ValueType| matches!(operand, ValueType::Integer | ValueType::Int(_));
        Ok(match self {
            Self::IntegerOrder(_) => {
                result == &ValueType::Boolean && operands.len() == 2 && operands.all(is_integer)
            }
            Self::EnumOrder(_, _) if result == &ValueType::Boolean && operands.len() == 2 => {
                match (operands.next(), operands.next()) {
                    (Some(left @ ValueType::Enum(shape)), Some(right @ ValueType::Enum(_))) => {
                        shape.is_ordered() && left.try_eq_bounded(right, bounds, storage)?
                    }
                    _ => false,
                }
            }
            Self::EnumOrder(_, _) => false,
            Self::IntegerNegate => {
                result == &ValueType::Integer && operands.len() == 1 && operands.all(is_integer)
            }
            Self::IntegerBinary(_) => {
                result == &ValueType::Integer && operands.len() == 2 && operands.all(is_integer)
            }
            Self::IntegerDivision(_, _) | Self::IntegerModulus => {
                is_integer(result) && operands.len() == 2 && operands.all(is_integer)
            }
            Self::BooleanNot => {
                result == &ValueType::Boolean
                    && operands.len() == 1
                    && operands.next() == Some(&ValueType::Boolean)
            }
            Self::BooleanEquality(_)
            | Self::StringEquality(_)
            | Self::BytesEquality(_)
            | Self::JsonObjectEquality(_)
            | Self::UuidEquality(_)
            | Self::TimestampEquality(_) => {
                let domain = match self {
                    Self::BooleanEquality(_) => ValueType::Boolean,
                    Self::StringEquality(_) => ValueType::String,
                    Self::BytesEquality(_) => ValueType::Bytes,
                    Self::JsonObjectEquality(_) => ValueType::JsonObject,
                    Self::UuidEquality(_) => ValueType::Uuid,
                    Self::TimestampEquality(_) => ValueType::Timestamp,
                    _ => unreachable!("only fixed equality domains select this arm"),
                };
                result == &ValueType::Boolean
                    && operands.len() == 2
                    && operands.all(|operand| operand == &domain)
            }
            Self::IntegerEquality(_) if result == &ValueType::Boolean && operands.len() == 2 => {
                match (operands.next(), operands.next()) {
                    (Some(left), Some(right)) if is_integer(left) && is_integer(right) => {
                        left.try_eq_bounded(right, bounds, storage)?
                    }
                    _ => false,
                }
            }
            Self::ReferenceEquality(_) => {
                result == &ValueType::Boolean
                    && operands.len() == 2
                    && operands.all(|operand| matches!(operand, ValueType::Reference(_)))
            }
            Self::OptionPresent => {
                result == &ValueType::Boolean
                    && operands.len() == 1
                    && matches!(operands.next(), Some(ValueType::Option(_)))
            }
            Self::BytesLength => {
                result == &ValueType::Integer
                    && operands.len() == 1
                    && operands.next() == Some(&ValueType::Bytes)
            }
            Self::OptionValue if operands.len() == 1 => match operands.next() {
                Some(ValueType::Option(option)) => {
                    option.payload().try_eq_bounded(result, bounds, storage)?
                }
                _ => false,
            },
            Self::Rational(application) => application.admits(operands, result),
            Self::Decimal(application) => {
                return application.admits(operands, result, bounds, storage);
            }
            Self::RationalNarrow => {
                matches!(result, ValueType::Rational(_))
                    && operands.len() == 1
                    && matches!(operands.next(), Some(ValueType::Rational(_)))
            }
            Self::QuantityConvert(conversion) => {
                operands.len() == 1
                    && operands
                        .next()
                        .is_some_and(|source| conversion.admits(source, result))
            }
            Self::Text(conversion) => {
                operands.len() == 1
                    && operands
                        .next()
                        .is_some_and(|source| conversion.admits(source, result))
            }
            Self::ReferenceUpcast => {
                matches!(result, ValueType::Reference(_))
                    && operands.len() == 1
                    && matches!(operands.next(), Some(ValueType::Reference(_)))
            }
            Self::CollectionLiteral(kind) => {
                let ValueType::Collection(target) = result else {
                    return Ok(false);
                };
                if target.kind() != kind {
                    return Ok(false);
                }
                for element in operands {
                    if !element.try_eq_bounded(target.element(), bounds, storage)? {
                        return Ok(false);
                    }
                }
                true
            }
            Self::CollectionSize => {
                is_integer(result)
                    && operands.len() == 1
                    && matches!(
                        operands.next(),
                        Some(ValueType::Collection(_) | ValueType::Map(_))
                    )
            }
            Self::CollectionContains if result == &ValueType::Boolean && operands.len() == 2 => {
                match (operands.next(), operands.next()) {
                    (Some(ValueType::Collection(collection)), Some(item)) => {
                        collection.element().try_eq_bounded(item, bounds, storage)?
                    }
                    (Some(ValueType::Map(map)), Some(item)) => {
                        map.key().try_eq_bounded(item, bounds, storage)?
                    }
                    _ => false,
                }
            }
            Self::CollectionConvert if operands.len() == 1 => match (operands.next(), result) {
                (Some(ValueType::Collection(source)), ValueType::Collection(target)) => source
                    .element()
                    .try_eq_bounded(target.element(), bounds, storage)?,
                _ => false,
            },
            Self::CollectionFlatten if operands.len() == 1 => match (operands.next(), result) {
                (Some(ValueType::Collection(outer)), ValueType::Collection(target)) => {
                    match outer.element() {
                        ValueType::Collection(inner) => {
                            inner
                                .element()
                                .try_eq_bounded(target.element(), bounds, storage)?
                        }
                        _ => false,
                    }
                }
                _ => false,
            },
            Self::CollectionDropFirst(kind) if operands.len() == 1 => {
                match (operands.next(), result) {
                    (Some(ValueType::Collection(source)), ValueType::Collection(target)) => {
                        source.kind() == kind
                            && target.kind() == kind
                            && source
                                .element()
                                .try_eq_bounded(target.element(), bounds, storage)?
                    }
                    _ => false,
                }
            }
            Self::CollectionRemoveOne if operands.len() == 2 => {
                match (operands.next(), operands.next(), result) {
                    (
                        Some(ValueType::Collection(source)),
                        Some(probe),
                        ValueType::Collection(target),
                    ) => {
                        source.kind() == target.kind()
                            && source
                                .element()
                                .try_eq_bounded(target.element(), bounds, storage)?
                            && source.element().try_eq_bounded(probe, bounds, storage)?
                    }
                    _ => false,
                }
            }
            Self::CollectionDropFirst(_) | Self::CollectionRemoveOne => false,
            Self::IntegerEquality(_)
            | Self::OptionValue
            | Self::CollectionContains
            | Self::CollectionConvert
            | Self::CollectionFlatten => false,
            Self::Ieee(conversion) => {
                operands.len() == 1
                    && operands
                        .next()
                        .is_some_and(|source| conversion.admits(source, result))
            }
            Self::IeeeOperation(application) => application.admits(operands, result),
        })
    }

    pub(crate) fn evaluate(
        self,
        operands: &[&Value],
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ScalarEvaluation>, Stop> {
        use filament_eval::collection::{
            drop_first_with_bounds, remove_one_admitted, RemovalOutcome,
        };
        use fsl_eval_kernel::collections::{contains, OrderedMemberScan};

        match (self, operands) {
            (Self::CollectionContains, [Value::Collection(source), probe]) => {
                let evaluated = match contains(probe, source, &(bounds, storage))? {
                    OrderedMemberScan::Complete(index) => {
                        ScalarEvaluation::Value(Value::Boolean(index.is_some()), None)
                    }
                    OrderedMemberScan::Incomplete(unavailable) => {
                        ScalarEvaluation::IncompleteCollection(unavailable.index())
                    }
                };
                return Ok(Some(evaluated));
            }
            (Self::CollectionDropFirst(_), [Value::Collection(source)]) => {
                return match drop_first_with_bounds(source, bounds, storage) {
                    Ok(Outcome::Completed(value)) => Ok(Some(ScalarEvaluation::Value(value, None))),
                    Ok(Outcome::Stopped(stop)) => Err(stop),
                    Err(_) => Ok(None),
                };
            }
            (Self::CollectionRemoveOne, [Value::Collection(source), probe]) => {
                return match remove_one_admitted(source, probe, bounds, storage) {
                    Ok(RemovalOutcome::Kernel(Outcome::Completed(value))) => {
                        Ok(Some(ScalarEvaluation::Value(value, None)))
                    }
                    Ok(RemovalOutcome::Kernel(Outcome::Stopped(stop))) => Err(stop),
                    Ok(RemovalOutcome::Incomplete(unavailable)) => Ok(Some(
                        ScalarEvaluation::IncompleteCollection(unavailable.index()),
                    )),
                    Err(_) => Ok(None),
                };
            }
            _ => {}
        }
        if let Self::Decimal(application) = self {
            return application.evaluate(operands, target, bounds, storage);
        }
        if let Self::QuantityConvert(conversion) = self {
            let [operand] = operands else {
                return Ok(None);
            };
            return conversion.evaluate(operand, target, bounds, storage);
        }
        if let Self::Text(conversion) = self {
            let [operand] = operands else {
                return Ok(None);
            };
            return conversion.evaluate(operand, target, bounds, storage);
        }
        if let Self::Ieee(conversion) = self {
            let [operand] = operands else {
                return Ok(None);
            };
            return conversion
                .evaluate(operand, target, bounds, storage)
                .map(|result| {
                    result.map(|(value, observation)| ScalarEvaluation::Value(value, observation))
                });
        }
        if let Self::IeeeOperation(application) = self {
            return application.evaluate(operands, target, bounds, storage);
        }
        self.evaluate_value(operands, target, bounds, storage)
            .map(|result| result.map(|value| ScalarEvaluation::Value(value, None)))
    }

    #[implements("FSpec-FR-141-AC-5")]
    fn evaluate_value(
        self,
        operands: &[&Value],
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Value>, Stop> {
        bounds.poll()?;
        let arithmetic = match (self, operands) {
            (Self::EnumOrder(operator, Some(members)), [Value::Enum(left), Value::Enum(right)]) => {
                let (Some(left_rank), Some(right_rank)) = (
                    members.rank(left, bounds, storage)?,
                    members.rank(right, bounds, storage)?,
                ) else {
                    return Ok(None);
                };
                return Ok(Some(Value::Boolean(
                    operator.holds(left_rank.cmp(&right_rank)),
                )));
            }
            (Self::IntegerOrder(operator), [Value::Integer(left), Value::Integer(right)]) => {
                return match order_numbers(
                    operator,
                    OrderedOperands::Integers(left, right),
                    bounds,
                    storage,
                ) {
                    Outcome::Completed(value) => Ok(Some(Value::Boolean(value))),
                    Outcome::Stopped(stop) => Err(stop),
                };
            }
            (
                division @ (Self::IntegerDivision(_, _) | Self::IntegerModulus),
                [Value::Integer(left), Value::Integer(right)],
            ) => {
                let domain = match target {
                    ValueType::Integer => IntegerDomain::Mathematical,
                    ValueType::Int(interval) => {
                        IntegerDomain::Bounded(interval.checked_copy(bounds, storage)?)
                    }
                    _ => return Ok(None),
                };
                let outcome = if let Self::IntegerDivision(profile, member) = division {
                    divide(profile, member, left, right, &domain, bounds, storage)
                } else {
                    modulo(left, right, &domain, bounds, storage)
                };
                return match outcome {
                    Outcome::Completed(value) => Ok(Some(Value::Integer(value))),
                    Outcome::Stopped(stop) => Err(stop),
                };
            }
            (Self::BooleanNot, [Value::Boolean(value)]) => return Ok(Some(Value::Boolean(!value))),
            (
                Self::BooleanEquality(operator),
                [left @ Value::Boolean(_), right @ Value::Boolean(_)],
            )
            | (
                Self::IntegerEquality(operator),
                [left @ Value::Integer(_), right @ Value::Integer(_)],
            )
            | (
                Self::StringEquality(operator),
                [left @ Value::String(_), right @ Value::String(_)],
            )
            | (Self::BytesEquality(operator), [left @ Value::Bytes(_), right @ Value::Bytes(_)])
            | (
                Self::JsonObjectEquality(operator),
                [left @ Value::JsonObject(_), right @ Value::JsonObject(_)],
            )
            | (
                Self::ReferenceEquality(operator),
                [left @ Value::Reference(_), right @ Value::Reference(_)],
            )
            | (Self::UuidEquality(operator), [left @ Value::Uuid(_), right @ Value::Uuid(_)])
            | (
                Self::TimestampEquality(operator),
                [left @ Value::Timestamp(_), right @ Value::Timestamp(_)],
            ) => {
                return match planned_equality(left, right, bounds, storage) {
                    Outcome::Completed(equal) => {
                        Ok(Some(Value::Boolean(operator.apply_to_equality(equal))))
                    }
                    Outcome::Stopped(stop) => Err(stop),
                };
            }
            (Self::OptionPresent, [Value::Option(option)]) => {
                return Ok(Some(Value::Boolean(option.payload().is_some())));
            }
            (Self::OptionValue, [Value::Option(option)]) => {
                let payload = option
                    .payload()
                    .ok_or(Stop::Semantic(SemanticStop::Undefined(
                        filament_exact::Undefined::NoneValue,
                    )))?;
                return payload.checked_copy(bounds, storage).map(Some);
            }
            (Self::Rational(application), operands) => {
                return application.evaluate(operands, target, bounds, storage);
            }
            (Self::ReferenceUpcast, [value @ Value::Reference(_)]) => {
                return value.checked_copy(bounds, storage).map(Some);
            }
            (Self::CollectionLiteral(kind), elements) => {
                let ValueType::Collection(target) = target else {
                    return Ok(None);
                };
                if target.kind() != kind {
                    return Ok(None);
                }
                let mut held = storage.reserve(0)?;
                let mut occurrences = Vec::new();
                crate::term::storage::reserve(
                    &mut occurrences,
                    elements.len(),
                    &mut held,
                    storage,
                )?;
                for element in elements {
                    occurrences.push(element.checked_copy(bounds, storage)?);
                }
                return fsl_eval_kernel::collections::literal(
                    target,
                    occurrences,
                    &(bounds, storage),
                )
                .map(Some);
            }
            (Self::CollectionSize, [Value::Collection(collection)]) => {
                return fsl_eval_kernel::collections::size(collection, &(bounds, storage))
                    .map(Some);
            }
            (Self::BytesLength, [Value::Bytes(bytes)]) => {
                return Ok(Some(Value::Integer(filament_eval::bytes::length(
                    bytes.as_slice(),
                ))));
            }
            (Self::CollectionSize, [Value::Map(map)]) => {
                let size = fsl_eval_kernel::collections::map_size(map);
                return Ok(Some(Value::Integer(size)));
            }
            (Self::CollectionContains, [Value::Map(map), key]) => {
                return fsl_eval_kernel::collections::map_contains(map, key, bounds, storage)
                    .map(Value::Boolean)
                    .map(Some);
            }
            (Self::CollectionConvert, [Value::Collection(source)]) => {
                let ValueType::Collection(target) = target else {
                    return Ok(None);
                };
                return fsl_eval_kernel::collections::convert(
                    target,
                    source,
                    false,
                    &(bounds, storage),
                )
                .map(|(value, _)| Some(value));
            }
            (Self::CollectionFlatten, [Value::Collection(outer)]) => {
                use fsl_eval_kernel::collections::{flatten, ValueCollectionHalt};
                return match flatten(target, outer, &(bounds, storage)) {
                    Ok(value) => Ok(Some(value)),
                    Err(ValueCollectionHalt::Stop(stop)) => Err(stop),
                    Err(_) => Ok(None),
                };
            }
            (Self::RationalNarrow, [value @ Value::Rational(_)]) => {
                let ValueType::Rational(domain) = target else {
                    return Ok(None);
                };
                if target.admits(value, bounds, storage)? {
                    return Ok(Some(value.checked_copy(bounds, storage)?));
                }
                let target =
                    StorageBox::admitted(domain.checked_copy(bounds, storage)?, bounds, storage)?;
                return Err(Stop::Semantic(SemanticStop::Refused(
                    Refusal::RationalOutOfDomain { target },
                )));
            }
            (Self::IntegerNegate, [Value::Integer(operand)]) => IntegerArithmetic::Negate(operand),
            (Self::IntegerBinary(operator), [Value::Integer(left), Value::Integer(right)]) => {
                match operator {
                    IntegerBinary::Add => IntegerArithmetic::Add(left, right),
                    IntegerBinary::Subtract => IntegerArithmetic::Subtract(left, right),
                    IntegerBinary::Multiply => IntegerArithmetic::Multiply(left, right),
                }
            }
            _ => return Ok(None),
        };
        match evaluate_integer_arithmetic(arithmetic, None, bounds, storage) {
            Outcome::Completed(value) => Ok(Some(Value::Integer(value))),
            Outcome::Stopped(stop) => Err(stop),
        }
    }
}

const STRICT_EXACT: &[(OperationId, ExactApplication<'static>)] = &[
    (OperationId::IntegerNegate, ExactApplication::IntegerNegate),
    (
        OperationId::IntegerAdd,
        ExactApplication::IntegerBinary(IntegerBinary::Add),
    ),
    (
        OperationId::IntegerSub,
        ExactApplication::IntegerBinary(IntegerBinary::Subtract),
    ),
    (
        OperationId::IntegerMul,
        ExactApplication::IntegerBinary(IntegerBinary::Multiply),
    ),
    (
        OperationId::IntegerLt,
        ExactApplication::IntegerOrder(OrderingOperator::Less),
    ),
    (
        OperationId::IntegerLe,
        ExactApplication::IntegerOrder(OrderingOperator::LessOrEqual),
    ),
    (
        OperationId::IntegerGt,
        ExactApplication::IntegerOrder(OrderingOperator::Greater),
    ),
    (
        OperationId::IntegerGe,
        ExactApplication::IntegerOrder(OrderingOperator::GreaterOrEqual),
    ),
    (OperationId::BooleanNot, ExactApplication::BooleanNot),
    (
        OperationId::BooleanEq,
        ExactApplication::BooleanEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::BooleanNe,
        ExactApplication::BooleanEquality(EqualityOperator::NotEqual),
    ),
    (
        OperationId::IntegerEq,
        ExactApplication::IntegerEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::IntegerNe,
        ExactApplication::IntegerEquality(EqualityOperator::NotEqual),
    ),
    (
        OperationId::StringEq,
        ExactApplication::StringEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::StringNe,
        ExactApplication::StringEquality(EqualityOperator::NotEqual),
    ),
    (
        OperationId::BytesEq,
        ExactApplication::BytesEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::BytesNe,
        ExactApplication::BytesEquality(EqualityOperator::NotEqual),
    ),
    (
        OperationId::JsonObjectEq,
        ExactApplication::JsonObjectEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::JsonObjectNe,
        ExactApplication::JsonObjectEquality(EqualityOperator::NotEqual),
    ),
    (OperationId::BytesLength, ExactApplication::BytesLength),
    (
        OperationId::ReferenceEq,
        ExactApplication::ReferenceEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::ReferenceNe,
        ExactApplication::ReferenceEquality(EqualityOperator::NotEqual),
    ),
    (
        OperationId::UuidEq,
        ExactApplication::UuidEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::UuidNe,
        ExactApplication::UuidEquality(EqualityOperator::NotEqual),
    ),
    (
        OperationId::TimestampEq,
        ExactApplication::TimestampEquality(EqualityOperator::Equal),
    ),
    (
        OperationId::TimestampNe,
        ExactApplication::TimestampEquality(EqualityOperator::NotEqual),
    ),
    (OperationId::OptionPresent, ExactApplication::OptionPresent),
    (OperationId::OptionValue, ExactApplication::OptionValue),
    (OperationId::IntegerMod, ExactApplication::IntegerModulus),
    (
        OperationId::RationalNarrow,
        ExactApplication::RationalNarrow,
    ),
    (
        OperationId::ReferenceUpcast,
        ExactApplication::ReferenceUpcast,
    ),
    (
        OperationId::CollectionSequence,
        ExactApplication::CollectionLiteral(CollectionKind::Sequence),
    ),
    (
        OperationId::CollectionSet,
        ExactApplication::CollectionLiteral(CollectionKind::Set),
    ),
    (
        OperationId::CollectionBag,
        ExactApplication::CollectionLiteral(CollectionKind::Bag),
    ),
    (
        OperationId::CollectionOrderedSet,
        ExactApplication::CollectionLiteral(CollectionKind::OrderedSet),
    ),
    (
        OperationId::CollectionSize,
        ExactApplication::CollectionSize,
    ),
    (
        OperationId::CollectionContains,
        ExactApplication::CollectionContains,
    ),
    (
        OperationId::CollectionConvert,
        ExactApplication::CollectionConvert,
    ),
    (
        OperationId::CollectionFlatten,
        ExactApplication::CollectionFlatten,
    ),
    (
        OperationId::CollectionSequenceDropFirst,
        ExactApplication::CollectionDropFirst(CollectionKind::Sequence),
    ),
    (
        OperationId::CollectionOrderedSetDropFirst,
        ExactApplication::CollectionDropFirst(CollectionKind::OrderedSet),
    ),
];

/// A law referenced by one typed instruction.
#[derive(Debug)]
pub enum Law<'a> {
    /// A closed structural operation in a checked profile.
    Builtin(Operator, Profile),
    /// A checked catalog application.
    Catalog(CatalogLaw<'a>),
    /// A checked declaration and exact instantiation.
    Declaration(Occurrence<'a>, Instantiation<'a>),
    /// Expression equality at the given semantic shape.
    Equality(ShapeId),
    /// Expression equality between the two original checked operand domains.
    EqualityPair(ShapeId, ShapeId),
    /// Identity-preserving transport across checked shapes.
    Transport(ShapeId, ShapeId),
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_verification_contracts::operation_catalog::CHECKED_OPERATION_CATALOG_V1;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};
    use std::collections::BTreeSet;

    #[test]
    #[trace("FSpec-FR-149-AC-12")]
    fn reference_law_keeps_the_concrete_identity_through_upcast() {
        use filament_contract_model::exact_fixture as fixture;
        use filament_exact::{
            ObjectId, ObjectReference, PathSegment, UniverseId, Value as ExactValue,
        };

        let bounds = fixture::bounds();
        let storage = fixture::storage();
        let base = fixture::effective(None, fixture::original("proof-reference", "Base"));
        let child = fixture::effective(None, fixture::original("proof-reference", "Child"));
        let reference = |universe, concrete, key: &str| {
            let node =
                fixture::node_key("proof-reference", vec![PathSegment::Text(universe)], 0).unwrap();
            ExactValue::Reference(
                ObjectReference::construct(
                    UniverseId::construct(node, &bounds, &storage).unwrap(),
                    concrete,
                    ObjectId::construct(key.into(), &bounds, &storage).unwrap(),
                    &bounds,
                    &storage,
                )
                .unwrap(),
            )
        };
        let original = reference("observed".into(), child.clone(), "item");
        let upcast = ExactApplication::ReferenceUpcast
            .evaluate_value(
                &[&original],
                &ValueType::Reference(base.clone()),
                &bounds,
                &storage,
            )
            .unwrap()
            .unwrap();
        for (other, equal) in [
            (upcast, true),
            (reference("observed".into(), base, "item"), false),
            (reference("observed".into(), child.clone(), "other"), false),
        ] {
            for (operator, expected) in [
                (EqualityOperator::Equal, equal),
                (EqualityOperator::NotEqual, !equal),
            ] {
                let actual = ExactApplication::ReferenceEquality(operator)
                    .evaluate_value(&[&original, &other], &ValueType::Boolean, &bounds, &storage)
                    .unwrap();
                assert!(matches!(actual, Some(ExactValue::Boolean(result)) if result == expected));
            }
        }
        let foreign = reference("foreign".into(), child, "item");
        let (ExactValue::Reference(left), ExactValue::Reference(right)) = (&original, &foreign)
        else {
            unreachable!("both original values are references");
        };
        for operator in [EqualityOperator::Equal, EqualityOperator::NotEqual] {
            let actual = ExactApplication::ReferenceEquality(operator).evaluate_value(
                &[&original, &foreign],
                &ValueType::Boolean,
                &bounds,
                &storage,
            );
            assert!(matches!(actual,
                Err(Stop::Semantic(SemanticStop::Refused(Refusal::ForeignReference { required, supplied })))
                    if &required == left.universe() && &supplied == right.universe()));
        }
    }

    fn signature_record(signature: &Signature) -> Value {
        let constraints: Vec<_> = signature
            .constraints
            .iter()
            .map(|constraint| {
                json!({
                    "kind": constraint.kind,
                    "operands": constraint.operands,
                    "family": constraint.family,
                })
            })
            .collect();
        json!({
            "identity": signature.identity,
            "operator": signature.operator,
            "operands": signature.operands,
            "rest": signature.rest,
            "result": signature.result,
            "laws": signature.laws,
            "mode": signature.mode,
            "member": signature.member,
            "constraints": constraints,
            "leaves": signature.leaves,
        })
    }

    fn adr_recipe(ordinal: usize) -> Recipe {
        // ADR-005 §5.2 defines these spans independently of the signature rows.
        match ordinal {
            1..=6 => Recipe::Boolean,
            7..=19 => Recipe::Integral,
            20..=30 => Recipe::Fraction,
            31..=41 => Recipe::Decimal,
            42..=56 => Recipe::Quantity,
            57..=77 => Recipe::Ieee,
            78..=98 => Recipe::Text,
            99..=124 => Recipe::Identity,
            125..=139 => Recipe::Control,
            140..=167 => Recipe::Collection,
            168..=175 | 197 => Recipe::Invocation,
            176..=196 | 198 => Recipe::Temporal,
            _ => panic!("no ADR-005 recipe for row {ordinal}"),
        }
    }

    #[test]
    #[trace("FSpec-FR-840-AC-1")]
    fn rational_narrow_preserves_reduced_members_and_named_target_refusals() {
        use filament_exact::{
            Cancel, Integer, IntegerInterval, Rational, RationalDomain, StorageClass, ValueLimits,
        };

        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 128,
                decimal_digits: 128,
                scale_expansion: 128,
                text_input_bytes: 128,
                text_scalars: 128,
                normalized_scalars: 128,
                unit_edges: 128,
                value_occurrences: 128,
            },
            Cancel::new(),
        );
        let storage = StorageBudget::new(StorageClass::Workspace, 1_000_000);
        let interval = |lower: i64, upper: i64| {
            IntegerInterval::construct(lower.into(), upper.into(), &bounds, &storage).unwrap()
        };
        let domain =
            RationalDomain::construct(interval(0, 3), interval(1, 3), &bounds, &storage).unwrap();
        let target = ValueType::Rational(domain);
        let exact = |n: i64, d: i64| {
            filament_exact::Value::Rational(
                Rational::from_parts(&Integer::from(n), &Integer::from(d), &bounds, &storage)
                    .unwrap(),
            )
        };
        let evaluate = |value: &filament_exact::Value| {
            ExactApplication::RationalNarrow.evaluate(&[value], &target, &bounds, &storage)
        };
        let reduced = exact(6, 4);
        let ScalarEvaluation::Value(result, None) = evaluate(&reduced).unwrap().unwrap() else {
            panic!("rational narrowing returns an exact result without an observation");
        };
        assert!(matches!((result, reduced),
            (filament_exact::Value::Rational(result), filament_exact::Value::Rational(reduced))
            if result == reduced
        ));
        for outside in [exact(4, 1), exact(3, 4)] {
            assert!(matches!(
                evaluate(&outside),
                Err(Stop::Semantic(SemanticStop::Refused(Refusal::RationalOutOfDomain {
                    target: refused
                }))) if matches!(&target, ValueType::Rational(domain) if &*refused == domain)
            ));
        }
    }

    #[test]
    #[trace("FSpec-FR-840-AC-1")]
    fn the_generated_catalog_is_closed_and_signatures_preserve_the_row() {
        let catalog: Value = serde_json::from_str(CHECKED_OPERATION_CATALOG_V1).unwrap();
        let published = catalog["operations"].as_array().unwrap();
        assert_eq!(published.len(), OperationId::ALL.len());
        let mut identities = BTreeSet::new();
        for (position, (operation, published)) in
            OperationId::ALL.into_iter().zip(published).enumerate()
        {
            let signature = operation.signature();
            assert!(identities.insert(signature.identity));
            assert_eq!(
                operation.recipe(),
                adr_recipe(position + 1),
                "{}",
                signature.identity
            );
            let mut original = published.clone();
            for constraint in original["constraints"].as_array_mut().unwrap() {
                if constraint.get("operands").is_none() {
                    constraint["operands"] = json!([]);
                }
                if constraint.get("family").is_none() {
                    constraint["family"] = Value::Null;
                }
            }
            let record = signature_record(signature);
            assert_eq!(record, original);
            let mut changed = original;
            let constraints = changed["constraints"].as_array_mut().unwrap();
            if constraints.is_empty() {
                changed["laws"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!("different_law"));
            } else {
                constraints.pop();
            }
            assert_ne!(record, changed, "{}", signature.identity);
            assert_eq!(
                OperationId::from_identity(signature.identity),
                Some(operation)
            );
            let invented = format!("{}.changed", signature.identity);
            assert_eq!(OperationId::from_identity(&invented), None);
        }
        assert_eq!(OperationId::IntegerDiv.recipe(), Recipe::Integral);
        assert_eq!(
            OperationId::IntegerDiv.signature().laws,
            &["integer_division"]
        );
    }
}
