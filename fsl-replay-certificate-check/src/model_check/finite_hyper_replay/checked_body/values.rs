// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned retained values, conversions, comparison and composite operations.

use filament_eval::FamilyResult;
use ix_trace_rs::implements;

use super::bare_cursor::Cursor;
use super::bare_cursor::World;
use super::collections::retain_scalar;
use super::stop::poll;
use super::composite::{construct_record, construct_tuple, present_slots};
use super::hyper::Stack;
use super::ordering::Application;
use super::stop::{fault as invariant, Halt};
use super::{collections, composite, maps, ordering, text, union};
use filament_checked::node::{IndexedKind, NodeKind, OrderedKind};
use filament_exact::ValueArc;
use filament_exact::{
    admit_quantity_result, compare_ieee, compare_text, convert_ieee_width, evaluate_boolean,
    exact_to_ieee, form, ieee_to_exact, order_numbers, retain_composite, BooleanConnective,
    BoundedQuantityType, CollectionKind, CollectionValue, ComparisonOperator, FieldValue,
    FloatType, IeeeComparison, IeeeFlags, Integer, OptionValue, OrderedOperands,
    OrderingOperator, Quantity, QuantityResultInterval, Rational, Refusal, Undefined, Value,
    ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{operand_value, CompositeShape};
use filament_semantic_value::enumeration::compare_enum;
use filament_semantic_value::loss::{LocatedLoss, ValueLoss};
use filament_semantic_value::quantity::{
    compare_quantity, convert_quantity, ConvertedValue, QuantityTarget, UnitScope,
};
use filament_semantic_value::stop::{outcome_into_stop, Stop};
use fsl_foundation::exec::Exec;

pub(super) struct Values<'a, 'run> {
    pub(super) scope: World<'a>,
    pub(super) units: &'run mut UnitScope<'a>,
    pub(super) stack: Stack<'a, 'run>,
    pub(super) losses: &'run mut Vec<LocatedLoss>,
    pub(super) exec: &'run Exec<'run>,
}
fn comparison(operator: OrderingOperator) -> ComparisonOperator {
    match operator {
        OrderingOperator::Less => ComparisonOperator::Less,
        OrderingOperator::LessOrEqual => ComparisonOperator::LessOrEqual,
        OrderingOperator::Greater => ComparisonOperator::Greater,
        OrderingOperator::GreaterOrEqual => ComparisonOperator::GreaterOrEqual,
    }
}

fn bounded_result_interval(bounded: &BoundedQuantityType) -> Result<QuantityResultInterval, Halt> {
    let (Some(min), Some(max)) = (bounded.min(), bounded.max()) else {
        return Err(invariant("bounded-quantity-result-endpoints-expected"));
    };
    Ok(QuantityResultInterval::new(
        bounded.unit().clone(),
        min.magnitude().clone(),
        max.magnitude().clone(),
    ))
}

fn size_of(operand: Value) -> Result<Integer, Halt> {
    match operand {
        Value::Text(text) => Ok(Integer::from(text.length())),
        Value::Map(map) => Ok(Integer::from(map.entries().len())),
        Value::Bytes(_) => Err(unsupported_construct("bytes")),
        Value::JsonObject(_) => Err(unsupported_construct("json_object")),
        Value::Boolean(_)
        | Value::Integer(_)
        | Value::Rational(_)
        | Value::Decimal(_)
        | Value::Float(_)
        | Value::Quantity(_)
        | Value::String(_)
        | Value::Uuid(_)
        | Value::Timestamp(_)
        | Value::Enum(_)
        | Value::Population(_)
        | Value::UnavailableSequenceOccurrence
        | Value::Option(_)
        | Value::Composite(_)
        | Value::Union(_)
        | Value::ClockReference(_)
        | Value::Collection(_)
        | Value::Reference(_) => Err(invariant("collection-value-expected")),
    }
}

fn unsupported_construct(what: &'static str) -> Halt {
    Halt::Family(filament_eval::FamilyResult::Refused(Box::new(
        fsl_eval::value::UnsupportedConstruct { what },
    )))
}
fn unresolved_unit() -> Halt {
    invariant("quantity-unit-unresolved-past-admission")
}

#[implements("FR-090-AC-28")]
fn byte_concat_failure(error: filament_eval::bytes::ConcatFailure) -> Halt {
    Halt::Fault(fsl_foundation::diagnostic::FaultEnvelope::with_source(
        InternalFault::new("S6a", "bytes-concat-failed"),
        error,
    ))
}

impl<'a> Values<'a, '_> {
    #[implements("FR-049-AC-3", "FR-049-AC-6")]
    pub(super) fn apply<C: Cursor<'a>>(
        &mut self,
        node: C,
        application: Application,
    ) -> Result<Option<Value>, Halt> {
        let value = match node.kind() {
            NodeKind::TupleProject {
                operand,
                declaration,
                position,
            } => {
                if node.at(*operand).value_type() != &ValueType::Composite(declaration.clone()) {
                    return Err(invariant("tuple-project-operand-type-mismatch"));
                }
                let value = self.pop()?;
                let Value::Composite(tuple) = value else {
                    return Err(invariant("tuple-project-composite-value-expected"));
                };
                if tuple.declaration() != declaration {
                    return Err(invariant("tuple-project-declaration-mismatch"));
                }
                let positions = match self
                    .scope
                    .types()
                    .composite(declaration.clone())
                    .map(|declaration| declaration.shape())
                {
                    Some(CompositeShape::Tuple(positions)) => positions,
                    _ => return Err(invariant("tuple-project-declaration-unresolved")),
                };
                if positions.get(*position) != Some(node.value_type()) {
                    return Err(invariant("tuple-project-position-type-mismatch"));
                }
                let Some(FieldValue::Present(value)) = tuple.slots().get(*position) else {
                    return Err(invariant("tuple-project-position-unavailable"));
                };
                // FR-143: a tuple position read retains exactly like a record
                // field projection.

                value.clone()
            }
            // FSpec FR-144 "Indexing": a map entry is located by its key's
                // canonical key; selection is one step of the evaluation and
            // retains the value; an absent key has no element.
            NodeKind::Index {
                kind: IndexedKind::Map,
                ..
            } => {
                let key = self.pop()?;
                let Value::Map(map) = self.pop()? else {
                    return Err(invariant("map-value-expected"));
                };
                let value = maps::entry(&map, &key)
                    .cloned()
                    .ok_or(Stop::Undefined(Undefined::NoElement))?;
                poll(self.exec)?;
                collections::retain_accumulator(value, self.exec)?
            }
            NodeKind::Index {
                index,
                kind: kind @ (IndexedKind::Sequence | IndexedKind::OrderedSet),
                ..
            } => {
                let position = self.pop_integer()?;
                let value = self.pop()?;
                let Value::Collection(collection) = value else {
                    return Err(invariant("collection-value-expected"));
                };
                let expected_kind = match collection.collection_type().kind() {
                    CollectionKind::Sequence => IndexedKind::Sequence,
                    CollectionKind::OrderedSet => IndexedKind::OrderedSet,
                    CollectionKind::Set | CollectionKind::Bag => {
                        return Err(invariant("index-collection-kind-mismatch"));
                    }
                };
                if *kind != expected_kind
                    || node.at(*index).value_type() != &ValueType::Integer
                    || node.value_type() != collection.collection_type().element()
                {
                    return Err(invariant("index-collection-type-mismatch"));
                }
                let Some(position) = position
                    .to_u64()
                    .and_then(|position| usize::try_from(position).ok())
                else {
                    return Err(Stop::Undefined(Undefined::NoElement).into());
                };
                let Some(value) = collection.elements().get(position) else {
                    return Err(Stop::Undefined(Undefined::NoElement).into());
                };

                poll(self.exec)?;
                retain_scalar(value.clone(), self.exec)?
            }
            NodeKind::ConvertText(target, _) => {
                if matches!(target, ValueType::Float(_)) && !self.scope.has_ieee_profile() {
                    return Err(invariant("ieee-profile-unresolved"));
                }
                let source = self.pop()?;
                let (value, loss) =
                    text::convert(self.scope.types(), self.units, target, &source, self.exec)
                        .map_err(Halt::from)?;
                if let Some(loss) = loss {
                    self.record(node, loss)?;
                }
                value
            }
            // FR-322: the payload arguments are evaluated and on the stack in
            // position order; the first stopped one never reaches here. Type
            // checking proved each payload against its position (FR-317), so
            // the member is only resolved and its arity confirmed -- a
            // re-admission of each payload would walk every nested union again
            // and make a depth-n construction chain quadratic. One
            // `composite.result-retain` follows the arguments.
            NodeKind::UnionValue {
                declaration,
                member,
                arguments,
            } => {
                let payload = self.pop_many(arguments.len())?;
                union::construct(
                    self.scope.types(),
                    declaration,
                    *member,
                    payload,
                    self.exec,
                )?
            }
            NodeKind::OptionSome(_) => {
                let ValueType::Option(payload_type) = node.value_type() else {
                    return Err(invariant("option-some-result-type-invalid"));
                };
                let payload = self.pop()?;
                let value = OptionValue::from_admitted((**payload_type).clone(), Some(payload));
                outcome_into_stop(retain_composite(value, self.exec.bounds(), self.exec.storage().budget()))?
            }
            NodeKind::DropFirst(_) => {
                let source = self.pop_collection()?;
                let outcome = filament_eval::collection::drop_first(&source, self.exec)
                    .map_err(|_| invariant("collection-removal-rejected"))?;
                outcome_into_stop(outcome)?
            }
            NodeKind::RemoveOne(_, _) => {
                let probe = self.pop()?;
                let source = self.pop_collection()?;
                let outcome = filament_eval::collection::remove_one(
                    &source,
                    &probe,
                    self.scope.types(),
                    self.exec,
                )
                .map_err(|_| invariant("collection-removal-rejected"))?;
                match outcome {
                    filament_eval::collection::RemovalOutcome::Kernel(outcome) => {
                        outcome_into_stop(outcome)?
                    }
                    filament_eval::collection::RemovalOutcome::Incomplete(cause) => {
                        return Err(Halt::Family(FamilyResult::Incomplete(Box::new(cause))));
                    }
                }
            }
            NodeKind::Order(operator, kind, _, _) => {
                let right = self.pop()?;
                let left = self.pop()?;
                let result = self.order(*operator, *kind, &left, &right)?;

                Value::Boolean(result)
            }
            NodeKind::Equality(_, checked, _, _) => {
                let right = self.pop()?;
                let left = self.pop()?;
                let result = outcome_into_stop(checked.evaluate(
                    self.scope.types(),
                    &left,
                    &right,
                    self.exec.bounds(), self.exec.storage().budget(),
                ))?;
                Value::Boolean(result)
            }
            NodeKind::IeeeNumericEquality(_, _) => {
                let right = self.pop()?;
                let left = self.pop()?;
                let (Value::Float(left), Value::Float(right)) = (left, right) else {
                    return Err(Halt::Fault(
                        InternalFault::new("S6a", "typed-ieee-equality-operands-are-not-floats")
                            .into(),
                    ));
                };
                if application == Application::Standalone {
                    // A standalone `=` or `numericEqual` is the one owned
                    // core of FR-148: it is evaluated as one operation.
                    if !self.scope.has_ieee_profile() {
                        return Err(invariant("ieee-profile-unresolved"));
                    }
                    let result = outcome_into_stop(
                        compare_ieee(IeeeComparison::NumericEqual, left, right, self.exec.bounds(), self.exec.storage().budget())
                            .map_err(|_| invariant("ieee-operation-rejected"))?,
                    )?;

                    Value::Boolean(result)
                } else {
                    Value::Boolean(
                        ordering::numeric_equal(left, right)
                            .ok_or_else(|| invariant("ieee-operation-rejected"))?,
                    )
                }
            }
            NodeKind::Not(_) => {
                let operand = self.pop_boolean()?;
                Value::Boolean(outcome_into_stop(evaluate_boolean(
                    BooleanConnective::Not(operand),
                    self.exec.bounds(), self.exec.storage().budget(),
                ))?)
            }
            NodeKind::Field {
                field, optional, ..
            } => {
                let record = self.pop()?;
                composite::read_field(
                    self.scope.types(),
                    record,
                    field,
                    self.scope,
                    *optional,
                    node.value_type(),
                )
                .map_err(|fault| invariant(fault.invariant()))?
                .value
            }
            NodeKind::Present(_) => {
                let Value::Option(option) = self.pop()? else {
                    return Err(invariant("option-value-expected"));
                };
                Value::Boolean(option.payload().is_some())
            }
            NodeKind::Value(_) => {
                let Value::Option(option) = self.pop()? else {
                    return Err(invariant("option-value-expected"));
                };
                option
                    .payload()
                    .cloned()
                    .ok_or(Stop::Undefined(Undefined::NoneValue))?
            }
            NodeKind::Tuple {
                declaration,
                arguments,
            } => {
                let arguments = self.pop_many(arguments.len())?;
                let value = construct_tuple(self.scope.types(), declaration, arguments)
                    .map_err(|fault| invariant(fault.invariant()))?;
                outcome_into_stop(retain_composite(value, self.exec.bounds(), self.exec.storage().budget()))?
            }
            NodeKind::Record { declaration, slots } => {
                let values = self.pop_many(present_slots(slots))?;
                let value = construct_record(self.scope.types(), declaration, slots, values)
                    .map_err(|fault| invariant(fault.invariant()))?;
                outcome_into_stop(retain_composite(value, self.exec.bounds(), self.exec.storage().budget()))?
            }
            NodeKind::Collection {
                collection_type,
                elements,
            } => {
                let occurrences = self.pop_many(elements.len())?;
                outcome_into_stop(form(collection_type, occurrences, self.exec.bounds(), self.exec.storage().budget()))?
            }
            NodeKind::ConvertCollection { target, .. } => {
                let source = self.pop_collection()?;
                // Only a traced run reads the kept elements again.
                let (value, _kept) = collections::convert(target, &source, false, self.exec)?;

                value
            }
            NodeKind::ConvertScalar(operand, source_node) => {
                let value = self.pop()?;
                let source_type = node.at(*source_node).value_type();
                let target_type = node.value_type();
                let carried_conversion = matches!(source_type, ValueType::CarriedQuantity(_))
                    || matches!(target_type, ValueType::CarriedQuantity(_));
                if let ValueType::Float(float) = target_type {
                    self.convert_to_float(node, &value, *float)?
                } else if carried_conversion {
                    let Value::Quantity(quantity) = &value else {
                        return Err(invariant("carried-quantity-conversion-source-expected"));
                    };
                    let Some(source) = self.units.resolve(quantity) else {
                        return Err(unresolved_unit());
                    };
                    let (unit_id, target) = if let ValueType::Quantity(unit) = target_type {
                        (unit.clone(), QuantityTarget::Exact)
                    } else if let ValueType::CarriedQuantity(target) = target_type {
                        (
                            target.unit().clone(),
                            QuantityTarget::Carried(target.carrier().clone()),
                        )
                    } else {
                        return Err(invariant("carried-quantity-conversion-target-expected"));
                    };
                    if !matches!(
                        source_type,
                        ValueType::Quantity(_) | ValueType::CarriedQuantity(_)
                    ) {
                        return Err(invariant(
                            "carried-quantity-conversion-source-type-expected",
                        ));
                    }
                    let Some(unit) = self.units.get(unit_id.clone()) else {
                        return Err(unresolved_unit());
                    };
                    let conversion = convert_quantity(source, unit, &target, self.exec.bounds(), self.exec.storage().budget())
                        .map_err(|_| invariant("carried-quantity-conversion-rejected"))?;
                    let conversion = outcome_into_stop(conversion)?;
                    let magnitude = match conversion.value() {
                        ConvertedValue::Exact(exact) => exact.clone(),
                        ConvertedValue::Decimal(result) => {
                            if let Some(loss) = result.loss() {
                                self.record(node, ValueLoss::Decimal(loss.clone()))?;
                            }
                            result.value().normalized().to_rational()
                        }
                        ConvertedValue::Integer { value, loss } => {
                            if let Some(loss) = loss {
                                self.record(node, ValueLoss::Decimal(loss.clone()))?;
                            }
                            Rational::from_integer(value.value().clone())
                        }
                    };
                    Value::Quantity(Quantity::new(magnitude, unit_id))
                } else {
                    if matches!(target_type, ValueType::Integer)
                        && source_type.admits(&value)
                        && matches!(&value, Value::Rational(value) if !value.is_integer())
                    {
                        // Integer has no finite domain to put in an
                        // IntegerOutOfDomain payload. Preserve the unmet
                        // conversion obligation in the native refusal.
                        return Err(Halt::Family(FamilyResult::Refused(Box::new(
                            fsl_eval::value::NonintegralNarrowing,
                        ))));
                    }
                    let converted = operand_value(
                        self.scope.types(),
                        operand,
                        &value,
                        self.units,
                        self.exec.bounds(), self.exec.storage().budget(),
                    )
                    .map_err(|stop| {
                        // Standalone narrowing can meet an unproved obligation
                        // in Kernel mode. Equality's target-admission invariant
                        // is instead the ordinary domain refusal here.
                        use filament_exact::CheckedInvariantCause;
                        let numeric_source = matches!(
                            source_type,
                            ValueType::Integer
                                | ValueType::Int(_)
                                | ValueType::Rational(_)
                                | ValueType::Decimal(_)
                        );
                        let narrowing = numeric_source
                            && !filament_semantic_value::declaration::admits_equality_conversion(
                                source_type,
                                target_type,
                                self.units,
                            );
                        match (&stop, target_type) {
                            (
                                Stop::Refused(Refusal::CheckedInvariant {
                                    cause:
                                        CheckedInvariantCause::EqualityOperandTargetNotAdmitted
                                        | CheckedInvariantCause::EqualityConversionShapeMismatch,
                                }),
                                ValueType::Int(target),
                            ) if narrowing => Stop::Refused(Refusal::IntegerOutOfDomain {
                                target: Box::new(target.clone()),
                            }),
                            (
                                Stop::Refused(Refusal::CheckedInvariant {
                                    cause: CheckedInvariantCause::EqualityOperandTargetNotAdmitted,
                                }),
                                ValueType::Rational(target),
                            ) if narrowing => Stop::Refused(Refusal::RationalOutOfDomain {
                                target: Box::new(target.clone()),
                            }),
                            (
                                Stop::Refused(Refusal::CheckedInvariant {
                                    cause: CheckedInvariantCause::EqualityOperandTargetNotAdmitted,
                                }),
                                ValueType::Decimal(target),
                            ) if narrowing => Stop::Refused(Refusal::DecimalOutOfDomain {
                                target: Box::new(target.clone()),
                            }),
                            _ => stop,
                        }
                    })?;
                    // FSpec FR-322-AC-384: a bounded result checks the exact
                    // converted magnitude against both inclusive endpoints.
                    match (target_type, converted) {
                        (ValueType::BoundedQuantity(bounded), Value::Quantity(quantity)) => {
                            let interval = bounded_result_interval(bounded)?;
                            let admitted = admit_quantity_result(quantity, &interval, self.exec.bounds(), self.exec.storage().budget())
                                .map_err(|_| {
                                invariant("bounded-quantity-result-unit-mismatch")
                            })?;
                            Value::Quantity(outcome_into_stop(admitted)?)
                        }
                        (ValueType::BoundedQuantity(_), _) => {
                            return Err(invariant("bounded-quantity-conversion-quantity-expected"));
                        }
                        (_, converted) => converted,
                    }
                }
            }
            NodeKind::IeeeToRational(_, domain) => {
                let Value::Float(value) = self.pop()? else {
                    return Err(invariant("ieee-conversion-float-value-expected"));
                };
                if !self.scope.has_ieee_profile() {
                    return Err(invariant("ieee-profile-unresolved"));
                }
                let exact = outcome_into_stop(ieee_to_exact(value, domain, self.exec.bounds(), self.exec.storage().budget()))?;
                if let Some(loss) = exact.loss() {
                    self.record(node, ValueLoss::IeeeExact(loss))?;
                }
                Value::Rational(exact.value().clone())
            }
            NodeKind::Flatten(_) => {
                if !matches!(node.value_type(), ValueType::Collection(_)) {
                    return Err(invariant("flatten-collection-result-expected"));
                }
                let outer = self.pop_collection()?;
                collections::flatten(node.value_type(), &outer, self.exec).map_err(Halt::from)?
            }
            NodeKind::Size(_) => {
                let operand = self.pop()?;
                if let Value::Collection(collection) = &operand {
                    collections::size(collection, self.exec)?
                } else {
                    retain_scalar(Value::Integer(size_of(operand)?), self.exec)?
                }
            }
            NodeKind::BytesLength(_) => {
                let Value::Bytes(bytes) = self.pop()? else {
                    return Err(invariant("bytes-length-operand-kind"));
                };
                retain_scalar(
                    Value::Integer(filament_eval::bytes::length(&bytes)),
                    self.exec,
                )?
            }
            NodeKind::BytesConcat(_, _) => {
                let Value::Bytes(right) = self.pop()? else {
                    return Err(invariant("bytes-concat-right-kind"));
                };
                let Value::Bytes(left) = self.pop()? else {
                    return Err(invariant("bytes-concat-left-kind"));
                };
                let bytes =
                    filament_eval::bytes::concat(&left, &right).map_err(byte_concat_failure)?;
                retain_scalar(Value::Bytes(bytes), self.exec)?
            }
            NodeKind::Contains(_, _) => {
                let item = self.pop()?;
                match self.pop()? {
                    Value::Collection(collection) => {
                        collections::contains(&item, &collection, self.exec)?
                    }
                    // FSpec FR-144 "Map values": `contains(m, k)` tests keys
                    // only.
                    Value::Map(map) => {
                        let found = maps::entry(&map, &item).is_some();
                        collections::retain_scalar(Value::Boolean(found), self.exec)?
                    }
                    Value::Boolean(_)
                    | Value::Integer(_)
                    | Value::Rational(_)
                    | Value::Decimal(_)
                    | Value::Float(_)
                    | Value::Quantity(_)
                    | Value::Text(_)
                    | Value::String(_)
                    | Value::Bytes(_)
                    | Value::JsonObject(_)
                    | Value::Uuid(_)
                    | Value::Timestamp(_)
                    | Value::Enum(_)
                    | Value::Population(_)
                    | Value::UnavailableSequenceOccurrence
                    | Value::Option(_)
                    | Value::Composite(_)
                    | Value::ClockReference(_)
                    | Value::Union(_)
                    | Value::Reference(_) => return Err(invariant("collection-value-expected")),
                }
            }

            _ => return Ok(None),
        };
        Ok(Some(value))
    }
    fn convert_to_float<C: Cursor<'a>>(
        &mut self,
        node: C,
        value: &Value,
        target: FloatType,
    ) -> Result<Value, Halt> {
        if !self.scope.has_ieee_profile() {
            return Err(invariant("ieee-profile-unresolved"));
        }
        let (width, rounding) = (target.width(), target.rounding());
        let outcome = match value {
            Value::Float(float) => convert_ieee_width(*float, width, rounding, self.exec.bounds(), self.exec.storage().budget()),
            Value::Integer(integer) => exact_to_ieee(integer, width, rounding, self.exec.bounds(), self.exec.storage().budget()),
            Value::Rational(rational) => exact_to_ieee(rational, width, rounding, self.exec.bounds(), self.exec.storage().budget()),
            Value::Decimal(decimal) => exact_to_ieee(decimal, width, rounding, self.exec.bounds(), self.exec.storage().budget()),
            _ => return Err(invariant("ieee-conversion-operand-expected")),
        };
        let result = outcome_into_stop(outcome)?;
        if result.flags() != IeeeFlags::EMPTY {
            self.record(node, ValueLoss::IeeeFlags(result.flags()))?;
        }
        Ok(Value::Float(result.value()))
    }

    fn record<C: Cursor<'a>>(&mut self, node: C, loss: ValueLoss) -> Result<(), Halt> {
        if let Some(location) = node.location() {
            self.losses.push(LocatedLoss {
                location: location.clone(),
                loss,
            });
        }
        Ok(())
    }

    fn order(
        &mut self,
        operator: OrderingOperator,
        kind: OrderedKind,
        left: &Value,
        right: &Value,
    ) -> Result<bool, Halt> {
        let operands = match (kind, left, right) {
            (OrderedKind::Integers, Value::Integer(l), Value::Integer(r)) => {
                OrderedOperands::Integers(l, r)
            }
            (OrderedKind::Rationals, Value::Rational(l), Value::Rational(r)) => {
                OrderedOperands::Rationals(l, r)
            }
            (OrderedKind::Decimals, Value::Decimal(l), Value::Decimal(r)) => {
                OrderedOperands::Decimals(l, r)
            }
            (OrderedKind::Enums, Value::Enum(l), Value::Enum(r)) => {
                let (Some(l), Some(r)) = (
                    self.scope.enum_member_index().resolve(l.variant().clone()),
                    self.scope.enum_member_index().resolve(r.variant().clone()),
                ) else {
                    return Err(invariant("ordered-enumeration-variant-unresolved"));
                };
                return outcome_into_stop(
                    compare_enum(comparison(operator), l, r, self.exec.bounds(), self.exec.storage().budget())
                        .map_err(|_| invariant("ordered-enumeration-comparison-rejected"))?,
                )
                .map_err(Into::into);
            }
            (OrderedKind::Texts, Value::Text(l), Value::Text(r)) => {
                return outcome_into_stop(
                    compare_text(comparison(operator), l, r, self.exec.bounds(), self.exec.storage().budget())
                        .map_err(|_| invariant("ordered-text-comparison-rejected"))?,
                )
                .map_err(Into::into);
            }
            (OrderedKind::Quantities, Value::Quantity(l), Value::Quantity(r)) => {
                let (Some(l), Some(r)) = (self.units.resolve(l), self.units.resolve(r)) else {
                    return Err(unresolved_unit());
                };
                return outcome_into_stop(
                    compare_quantity(comparison(operator), l, r, self.exec.bounds(), self.exec.storage().budget())
                        .map_err(|_| invariant("ordered-quantity-comparison-rejected"))?,
                )
                .map_err(Into::into);
            }
            _ => return Err(invariant("ordered-operand-kind-invalid")),
        };
        outcome_into_stop(order_numbers(operator, operands, self.exec.bounds(), self.exec.storage().budget())).map_err(Into::into)
    }
    fn pop(&mut self) -> Result<Value, Halt> {
        self.stack.pop()
    }
    fn pop_many(&mut self, count: usize) -> Result<Vec<Value>, Halt> {
        self.stack.pop_many(count)
    }
    fn pop_integer(&mut self) -> Result<Integer, Halt> {
        let Value::Integer(v) = self.pop()? else {
            return Err(invariant("integer-value-expected"));
        };
        Ok(v)
    }
    fn pop_boolean(&mut self) -> Result<bool, Halt> {
        let Value::Boolean(v) = self.pop()? else {
            return Err(invariant("boolean-value-expected"));
        };
        Ok(v)
    }
    fn pop_collection(&mut self) -> Result<ValueArc<CollectionValue>, Halt> {
        let Value::Collection(v) = self.pop()? else {
            return Err(invariant("collection-value-expected"));
        };
        Ok(v)
    }
}

#[cfg(test)]
mod error_source_tests {
    use super::byte_concat_failure;
    use crate::model_check::finite_hyper_replay::checked_body::stop::Halt;
    use filament_eval::bytes::ConcatFailure;
    use ix_trace_rs::trace;

    #[trace("FR-090-AC-28")]
    #[test]
    fn byte_concat_fault_keeps_the_concrete_failure_as_a_source() {
        let Halt::Fault(fault) = byte_concat_failure(ConcatFailure::AllocationFailed) else {
            panic!("byte concatenation failure must remain a fault");
        };
        let source = std::error::Error::source(&fault).expect("concat failure is retained");
        assert_eq!(
            source.to_string(),
            "could not reserve memory for the concatenated bytes"
        );
        assert!(source.downcast_ref::<ConcatFailure>().is_some());
    }
}
