// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-561, FR-562: the kernel operation behind each shim.

use filament_checked::node::Visit;
use filament_exact::{
    charge_native_integer_schedule, evaluate_boolean, evaluate_decimal,
    evaluate_integer_arithmetic, evaluate_rational_arithmetic, form, order_numbers, retain_boolean,
    retain_composite, ArithmeticOperator, BooleanConnective, Charge, ChargePoint, Decimal,
    DecimalOperation, FieldValue, Integer, IntegerArithmetic, Meter, NativeInteger,
    NativeIntegerOperands, NativeIntegerSchedule, OrderedOperands, Rational, RationalArithmetic,
    Refusal, Undefined, Value, ValueType,
};
use filament_semantic_value::declaration::{operand_value, TypeEnvironment};
use filament_semantic_value::incomplete::UnavailableObservation;
use filament_semantic_value::loss::{LocatedLoss, ValueLoss};
use filament_semantic_value::quantity::UnitScope;
use filament_semantic_value::stop::{outcome_into_stop, Stop};

use crate::invariant::JitInvariant;
use crate::translate::{divide, NativeCharge, Op, OpKind, Repr};
use filament_checked::node::{Arithmetic, OrderedKind};
use fsl_eval::value::collections::{Absorbed, Flow, Iteration, Shape as IterationShape, Spec};
use fsl_eval::value::composite::{construct_record, construct_tuple, CompositeFault};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

#[cfg(feature = "test-support")]
std::thread_local! {
    static INTEGER_ARITHMETIC_CALLS: std::cell::RefCell<Vec<(Arithmetic, Integer, Integer)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Drain the current thread's exact integer arithmetic calls through the fixed shim.
#[cfg(feature = "test-support")]
pub fn take_integer_arithmetic_calls_for_test() -> Vec<(Arithmetic, Integer, Integer)> {
    INTEGER_ARITHMETIC_CALLS.with(|calls| std::mem::take(&mut *calls.borrow_mut()))
}

/// Why a kernel operation did not return a value.
pub(crate) enum Halt {
    /// The kernel's own stop (`Undefined`, `Refused` or `Incomplete`), passed
    /// up unchanged with the node's location.
    Stop(Stop),
    /// A collection operation could not evaluate an unavailable source value.
    FamilyIncomplete(Box<UnavailableObservation>),
    /// A backend invariant broke.
    Fault(&'static str),
}

impl From<CompositeFault> for Halt {
    fn from(fault: CompositeFault) -> Self {
        Self::Fault(fault.invariant())
    }
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

impl From<fsl_eval::value::collections::ValueCollectionHalt> for Halt {
    fn from(halt: fsl_eval::value::collections::ValueCollectionHalt) -> Self {
        iteration_halt(halt)
    }
}

#[implements("FR-560-AC-2")]
fn integer(values: &[Value], handle: i64) -> Result<Integer, Halt> {
    match value(values, handle)? {
        Value::Integer(integer) => Ok(integer),
        _ => Err(Halt::Fault("jit-integer-handle-is-valid")),
    }
}

fn integer_operand(op: &Op, values: &[Value], word: i64, position: usize) -> Result<Integer, Halt> {
    match op.operands[position] {
        Repr::Register => Ok(Integer::from(word)),
        Repr::Handle => integer(values, word),
    }
}

fn value(values: &[Value], handle: i64) -> Result<Value, Halt> {
    usize::try_from(handle)
        .ok()
        .and_then(|index| values.get(index))
        .cloned()
        .ok_or(Halt::Fault("jit-value-handle-is-valid"))
}

fn rational(values: &[Value], handle: i64) -> Result<Rational, Halt> {
    match usize::try_from(handle)
        .ok()
        .and_then(|index| values.get(index))
    {
        Some(Value::Rational(value)) => Ok(value.clone()),
        _ => Err(Halt::Fault("jit-rational-handle-is-valid")),
    }
}

fn decimal(values: &[Value], handle: i64) -> Result<Decimal, Halt> {
    match usize::try_from(handle)
        .ok()
        .and_then(|index| values.get(index))
    {
        Some(Value::Decimal(value)) => Ok(value.clone()),
        _ => Err(Halt::Fault("jit-decimal-handle-is-valid")),
    }
}

#[implements("FR-560-AC-2")]
fn store_integer(values: &mut Vec<Value>, value: Integer) -> Result<i64, Halt> {
    store_value(values, Value::Integer(value))
}

#[implements("FR-560-AC-2")]
fn store_value(values: &mut Vec<Value>, value: Value) -> Result<i64, Halt> {
    let handle =
        i64::try_from(values.len()).map_err(|_| Halt::Fault("jit-value-handle-overflow"))?;
    values.push(value);
    Ok(handle)
}

fn iteration_index(iterations: &[Option<Iteration>], handle: i64) -> Result<usize, Halt> {
    usize::try_from(handle)
        .ok()
        .filter(|index| iterations.get(*index).is_some_and(Option::is_some))
        .ok_or(Halt::Fault("jit-iteration-handle-is-valid"))
}

fn iteration_halt(halt: fsl_eval::value::collections::ValueCollectionHalt) -> Halt {
    match halt {
        fsl_eval::value::collections::ValueCollectionHalt::Stop(stop) => Halt::Stop(stop),
        fsl_eval::value::collections::ValueCollectionHalt::Fault(invariant) => {
            Halt::Fault(invariant)
        }
        fsl_eval::value::collections::ValueCollectionHalt::SumSeedOutOfDomain => {
            Halt::Stop(Stop::Undefined(Undefined::SumOutOfDomain))
        }
        fsl_eval::value::collections::ValueCollectionHalt::OnlyNotOne { .. } => {
            Halt::Fault("jit-only-cardinality-family-result-unimplemented")
        }
    }
}

fn decimal_conversion(
    operation: DecimalOperation<'_>,
    target: &filament_exact::DecimalType,
    location: &filament_semantic_value::location::ExpressionLocation,
    meter: &mut Meter,
    values: &mut Vec<Value>,
    losses: &mut Vec<LocatedLoss>,
) -> Result<i64, Halt> {
    let result = outcome_into_stop(evaluate_decimal(operation, target, meter))?;
    if let Some(loss) = result.loss() {
        losses.push(LocatedLoss {
            location: location.clone(),
            loss: ValueLoss::Decimal(loss.clone()),
        });
    }
    store_value(values, Value::Decimal(result.value().clone()))
}

/// What the kernel operations of one run read and write: the meter, the
/// checked context, and the values and stacks the operations share.
pub(crate) struct KernelState<'a> {
    meter: &'a mut Meter,
    types: &'a TypeEnvironment,
    graph: &'a SourceCheckedGraph,
    environment: Option<&'a ObjectEnvironment>,
    /// The exact values register handles index.
    pub(crate) values: Vec<Value>,
    builders: Vec<Vec<Value>>,
    call_arguments: Vec<Vec<Value>>,
    call_argument_occurrences: Vec<Vec<Integer>>,
    call_slots: Vec<Vec<i64>>,
    call_frames: Vec<(usize, u64)>,
    #[expect(
        clippy::vec_box,
        reason = "continuation addresses escape to generated code and remain stable as the vector grows"
    )]
    continuations: Vec<Box<ContinuationRecord>>,
    /// The calls entered and not yet left.
    pub(crate) frame_depth: u32,
    live_occurrences: u64,
    live_occurrence_limit: u64,
    /// The most value occurrences live at once.
    pub(crate) peak_live_occurrences: u64,
    iterations: Vec<Option<Iteration>>,
    /// The loss records produced by completed kernel operations.
    pub(crate) losses: Vec<LocatedLoss>,
}

struct ContinuationRecord {
    base_call_depth: usize,
    slots: Vec<i64>,
}

impl<'a> KernelState<'a> {
    #[implements("FR-560-AC-2", "NFR-130-AC-5")]
    fn enter_frame(&mut self, frame: i64) -> Result<i64, Halt> {
        let index = usize::try_from(frame).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
        let occurrences = self
            .call_argument_occurrences
            .get(index)
            .ok_or(Halt::Fault("jit-call-frame-index"))?;
        let occurrences = occurrences
            .iter()
            .fold(Integer::one(), |sum, occurrences| sum.add(occurrences));
        self.live_occurrences = admit_live_frame(
            self.live_occurrences,
            &occurrences,
            self.live_occurrence_limit,
        )
        .map_err(|stop| Halt::Stop(Stop::Incomplete(stop)))?;
        let occurrences = occurrences
            .to_u64()
            .ok_or(Halt::Fault("jit-admitted-frame-count-fits"))?;
        self.peak_live_occurrences = self.peak_live_occurrences.max(self.live_occurrences);
        self.frame_depth = self
            .frame_depth
            .checked_add(1)
            .ok_or(Halt::Fault("jit-frame-depth-overflow"))?;
        self.call_frames.push((index, occurrences));
        Ok(0)
    }

    /// The state before any operation, metering into `meter`.
    #[implements("NFR-130-AC-5")]
    pub(crate) fn new(
        meter: &'a mut Meter,
        graph: &'a SourceCheckedGraph,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
    ) -> Self {
        Self {
            meter,
            types: graph.scope().types(),
            graph,
            environment,
            values: Vec::new(),
            builders: Vec::new(),
            call_arguments: Vec::new(),
            call_argument_occurrences: Vec::new(),
            call_slots: Vec::new(),
            call_frames: Vec::new(),
            continuations: Vec::new(),
            frame_depth: 0,
            live_occurrences: initial_live_occurrences,
            live_occurrence_limit,
            peak_live_occurrences: initial_live_occurrences,
            iterations: Vec::new(),
            losses: Vec::new(),
        }
    }

    /// Release every activation still open after a stop or an abnormal exit.
    #[implements("FR-1056-AC-3")]
    pub(crate) fn unwind_calls(&mut self) -> Result<(), JitInvariant> {
        while let Some((index, occurrences)) = self.call_frames.pop() {
            self.frame_depth = self
                .frame_depth
                .checked_sub(1)
                .ok_or(JitInvariant::FrameDepthUnderflow)?;
            self.live_occurrences = self
                .live_occurrences
                .checked_sub(occurrences)
                .ok_or(JitInvariant::LiveOccurrencesUnderflow)?;
            self.call_arguments
                .get_mut(index)
                .ok_or(JitInvariant::CallFrameIndex)?
                .clear();
            self.call_argument_occurrences
                .get_mut(index)
                .ok_or(JitInvariant::CallFrameIndex)?
                .clear();
            self.call_slots
                .get_mut(index)
                .ok_or(JitInvariant::CallFrameIndex)?
                .clear();
        }
        self.continuations.clear();
        Ok(())
    }
}

/// Admit a root or nested frame without changing the live count on denial.
#[implements("NFR-130-AC-4", "NFR-130-AC-5")]
pub(crate) fn admit_live_frame(
    live: u64,
    next: &Integer,
    limit: u64,
) -> Result<u64, filament_exact::Incomplete> {
    next.to_u64()
        .and_then(|next| live.checked_add(next))
        .filter(|total| *total <= limit)
        .ok_or_else(|| filament_exact::Incomplete {
            limit_kind: filament_exact::LimitKind::LiveOccurrences,
            limit,
            consumed: live,
            next_charge: next.clone(),
            charge_point: ChargePoint::FunctionCall,
        })
}

/// Run `op` on the operands `a` and `b` over `state`.
#[implements(
    "FR-560-AC-2",
    "FR-1056-AC-1",
    "FR-1056-AC-2",
    "FR-1056-AC-3",
    "NFR-130-AC-5"
)]
pub(crate) fn run(op: &Op, a: i64, b: i64, state: &mut KernelState<'_>) -> Result<i64, Halt> {
    let KernelState {
        meter,
        types,
        graph,
        environment,
        values,
        builders,
        call_arguments,
        call_argument_occurrences,
        call_slots,
        call_frames,
        continuations,
        frame_depth,
        live_occurrences,
        iterations,
        losses,
        ..
    } = state;
    let meter: &mut Meter = meter;
    let (types, graph, environment) = (*types, *graph, *environment);
    match &op.kind {
        OpKind::ChargeNative(NativeCharge::Arithmetic { plan, unary }) => {
            let operands = if *unary {
                NativeIntegerOperands::Unary {
                    operand: NativeInteger::new(i128::from(a)),
                }
            } else {
                NativeIntegerOperands::Binary {
                    left: NativeInteger::new(i128::from(a)),
                    right: NativeInteger::new(i128::from(b)),
                }
            };
            let admitted = plan
                .admit(operands)
                .map_err(|_| Halt::Fault("jit-native-operands-fit-checked-intervals"))?;
            outcome_into_stop(charge_native_integer_schedule(
                NativeIntegerSchedule::Arithmetic(admitted),
                meter,
            ))?;
            Ok(0)
        }
        OpKind::Literal(value) => store_value(values, value.clone()),
        OpKind::MaterializeInteger => store_integer(values, integer_operand(op, values, a, 0)?),
        OpKind::UnboxInteger => match value(values, a)? {
            Value::Integer(integer) => crate::translate::integer_to_i64(&integer)
                .ok_or(Halt::Fault("jit-bounded-integer-fits-register")),
            _ => Err(Halt::Fault("jit-unboxed-value-is-integer")),
        },
        OpKind::FrameStart => Ok(start_frame(
            call_arguments,
            call_argument_occurrences,
            call_slots,
        )),
        OpKind::FrameArgument {
            boolean,
            integer: is_integer,
            target_boolean,
            target_integer,
            count_occurrence,
        } => {
            let index = usize::try_from(a).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
            let argument = if *boolean {
                Value::Boolean(b != 0)
            } else if *is_integer {
                Value::Integer(integer_operand(op, values, b, 1)?)
            } else {
                value(values, b)?
            };
            let slot = if *target_boolean {
                match &argument {
                    Value::Boolean(value) => i64::from(*value),
                    _ => return Err(Halt::Fault("jit-call-boolean-argument-kind")),
                }
            } else if *target_integer {
                match &argument {
                    Value::Integer(value) => crate::translate::integer_to_i64(value)
                        .ok_or(Halt::Fault("jit-call-integer-argument-fits"))?,
                    _ => return Err(Halt::Fault("jit-call-integer-argument-kind")),
                }
            } else if matches!(op.operands[1], Repr::Handle) {
                b
            } else {
                store_value(values, argument.clone())?
            };
            call_arguments
                .get_mut(index)
                .ok_or(Halt::Fault("jit-call-frame-index"))?
                .push(argument);
            call_argument_occurrences
                .get_mut(index)
                .ok_or(Halt::Fault("jit-call-frame-index"))?
                .push(if *count_occurrence {
                    call_arguments[index]
                        .last()
                        .ok_or(Halt::Fault("jit-call-argument-present"))?
                        .occ()
                } else {
                    Integer::zero()
                });
            call_slots
                .get_mut(index)
                .ok_or(Halt::Fault("jit-call-frame-index"))?
                .push(slot);
            Ok(0)
        }
        OpKind::FrameEnter => state.enter_frame(a),
        OpKind::FrameAddress => {
            let index = usize::try_from(a).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
            let slots = call_slots
                .get_mut(index)
                .ok_or(Halt::Fault("jit-call-frame-index"))?;
            Ok(i64::try_from(slots.as_mut_ptr() as usize)
                .map_err(|_| Halt::Fault("jit-call-frame-address"))?)
        }
        OpKind::ContinuationStart => {
            let mut continuation = Box::new(ContinuationRecord {
                base_call_depth: call_frames.len(),
                slots: Vec::new(),
            });
            let address = continuation.as_mut() as *mut ContinuationRecord as usize;
            let address =
                i64::try_from(address).map_err(|_| Halt::Fault("jit-continuation-address"))?;
            continuations.push(continuation);
            Ok(address)
        }
        OpKind::ContinuationStore { slot } => {
            let address =
                usize::try_from(a).map_err(|_| Halt::Fault("jit-continuation-address"))?;
            let continuation = continuations
                .iter_mut()
                .rfind(|continuation| {
                    continuation.as_ref() as *const ContinuationRecord as usize == address
                })
                .ok_or(Halt::Fault("jit-continuation-is-live"))?;
            let slots = &mut continuation.slots;
            if slots.len() <= *slot {
                slots.resize(slot + 1, 0);
            }
            slots[*slot] = b;
            Ok(0)
        }
        OpKind::ContinuationLoad { slot } => {
            let address =
                usize::try_from(a).map_err(|_| Halt::Fault("jit-continuation-address"))?;
            let continuation = continuations
                .iter()
                .rfind(|continuation| {
                    continuation.as_ref() as *const ContinuationRecord as usize == address
                })
                .ok_or(Halt::Fault("jit-continuation-is-live"))?;
            continuation
                .slots
                .get(*slot)
                .copied()
                .ok_or(Halt::Fault("jit-continuation-slot-present"))
        }
        OpKind::ContinuationRelease => {
            let address =
                usize::try_from(a).map_err(|_| Halt::Fault("jit-continuation-address"))?;
            let position = continuations
                .iter()
                .rposition(|continuation| {
                    continuation.as_ref() as *const ContinuationRecord as usize == address
                })
                .ok_or(Halt::Fault("jit-continuation-is-live"))?;
            let base_call_depth = continuations[position].base_call_depth;
            if base_call_depth > call_frames.len() {
                return Err(Halt::Fault("jit-continuation-call-depth-is-valid"));
            }
            while call_frames.len() > base_call_depth {
                let (opened_index, occurrences) = call_frames
                    .pop()
                    .ok_or(Halt::Fault("jit-call-frame-stack-present"))?;
                *frame_depth = frame_depth
                    .checked_sub(1)
                    .ok_or(Halt::Fault("jit-frame-depth-does-not-underflow"))?;
                *live_occurrences = (*live_occurrences)
                    .checked_sub(occurrences)
                    .ok_or(Halt::Fault("jit-live-occurrences-do-not-underflow"))?;
                call_arguments
                    .get_mut(opened_index)
                    .ok_or(Halt::Fault("jit-call-frame-index"))?
                    .clear();
                call_argument_occurrences
                    .get_mut(opened_index)
                    .ok_or(Halt::Fault("jit-call-frame-index"))?
                    .clear();
                call_slots
                    .get_mut(opened_index)
                    .ok_or(Halt::Fault("jit-call-frame-index"))?
                    .clear();
            }
            continuations.remove(position);
            Ok(0)
        }
        OpKind::FrameLeave => {
            let index = usize::try_from(a).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
            let (opened_index, occurrences) = call_frames
                .pop()
                .ok_or(Halt::Fault("jit-call-frame-stack-present"))?;
            if opened_index != index {
                return Err(Halt::Fault("jit-call-frame-stack-matches"));
            }
            *frame_depth = frame_depth
                .checked_sub(1)
                .ok_or(Halt::Fault("jit-frame-depth-does-not-underflow"))?;
            *live_occurrences = (*live_occurrences)
                .checked_sub(occurrences)
                .ok_or(Halt::Fault("jit-live-occurrences-do-not-underflow"))?;
            call_arguments[index].clear();
            call_argument_occurrences[index].clear();
            call_slots[index].clear();
            Ok(0)
        }
        OpKind::PopulationObjects {
            population,
            value_type,
        } => {
            let environment =
                environment.ok_or(Halt::Fault("jit-population-environment-is-present"))?;
            let members = environment
                .population_members(&PopulationKey::from_declaration(population))
                .ok_or(Halt::Fault("jit-population-members-are-observed"))?;
            let elements = members.iter().cloned().map(Value::Reference).collect();
            let ValueType::Collection(result_type) = value_type else {
                return Err(Halt::Fault("jit-population-objects-result-is-collection"));
            };
            store_value(
                values,
                outcome_into_stop(form(result_type, elements, meter))?,
            )
        }
        OpKind::NamedAllInstances {
            population,
            members,
            value_type,
        } => {
            let environment =
                environment.ok_or(Halt::Fault("jit-population-environment-is-present"))?;
            if !environment.population_complete(&PopulationKey::from_declaration(population)) {
                return Err(Halt::Fault("jit-named-population-is-complete"));
            }
            let ValueType::Collection(result_type) = value_type else {
                return Err(Halt::Fault("jit-all-instances-result-is-collection"));
            };
            let ValueType::Reference(target) = result_type.element() else {
                return Err(Halt::Fault("jit-all-instances-element-is-reference"));
            };
            if !members
                .iter()
                .any(|member| types.conforms(target.clone(), member.clone()))
            {
                return Err(Halt::Fault(
                    "jit-all-instances-target-has-declared-coverage",
                ));
            }
            let listed = environment
                .population_members(&PopulationKey::from_declaration(population))
                .ok_or(Halt::Fault("jit-population-members-are-observed"))?;
            let mut selected = Vec::new();
            for reference in listed {
                meter
                    .charge(Charge::new(ChargePoint::PopulationVisit))
                    .map_err(Stop::Incomplete)?;
                if types.conforms(reference.object_type().clone(), target.clone()) {
                    selected.push(Value::Reference(reference.clone()));
                }
            }
            let count = u64::try_from(selected.len()).unwrap_or(u64::MAX);
            meter
                .charge(
                    Charge::new(ChargePoint::CollectionBound)
                        .size(filament_exact::LimitKind::ValueOccurrences, count),
                )
                .map_err(Stop::Incomplete)?;
            store_value(
                values,
                outcome_into_stop(form(result_type, selected, meter))?,
            )
        }
        OpKind::BuildStart => {
            let index = i64::try_from(builders.len())
                .map_err(|_| Halt::Fault("jit-builder-handle-overflow"))?;
            builders.push(Vec::new());
            Ok(index)
        }
        OpKind::BuildValue {
            boolean,
            integer: is_integer,
        } => {
            let index = usize::try_from(a)
                .ok()
                .filter(|index| *index < builders.len())
                .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
            let value = if *boolean {
                Value::Boolean(b != 0)
            } else if *is_integer {
                Value::Integer(integer_operand(op, values, b, 1)?)
            } else {
                value(values, b)?
            };
            builders[index].push(value);
            Ok(a)
        }
        OpKind::ChargeElement => {
            fsl_eval::value::collections::charge_element(meter)?;
            Ok(0)
        }
        OpKind::BuildRecord { declaration, slots } => {
            let index = usize::try_from(a)
                .ok()
                .filter(|index| *index < builders.len())
                .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
            let arguments = std::mem::take(&mut builders[index]);
            let value =
                construct_record(types, declaration, slots, arguments).map_err(Halt::from)?;
            let value = outcome_into_stop(retain_composite(value, meter))?;
            store_value(values, value)
        }
        OpKind::BuildTuple { declaration } => {
            let index = usize::try_from(a)
                .ok()
                .filter(|index| *index < builders.len())
                .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
            let arguments = std::mem::take(&mut builders[index]);
            let value = construct_tuple(types, declaration, arguments).map_err(Halt::from)?;
            let value = outcome_into_stop(retain_composite(value, meter))?;
            store_value(values, value)
        }
        OpKind::BuildCollection { collection_type } => {
            let index = usize::try_from(a)
                .ok()
                .filter(|index| *index < builders.len())
                .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
            let arguments = std::mem::take(&mut builders[index]);
            let value = outcome_into_stop(form(collection_type, arguments, meter))?;
            store_value(values, value)
        }
        OpKind::Arithmetic(operator) => {
            let left = integer_operand(op, values, a, 0)?;
            let right = integer_operand(op, values, b, 1)?;
            #[cfg(feature = "test-support")]
            INTEGER_ARITHMETIC_CALLS.with(|calls| {
                calls
                    .borrow_mut()
                    .push((*operator, left.clone(), right.clone()))
            });
            let operation = match operator {
                Arithmetic::Add => IntegerArithmetic::Add(&left, &right),
                Arithmetic::Subtract => IntegerArithmetic::Subtract(&left, &right),
                Arithmetic::Multiply => IntegerArithmetic::Multiply(&left, &right),
            };
            let result = outcome_into_stop(evaluate_integer_arithmetic(operation, None, meter))?;
            store_integer(values, result)
        }
        OpKind::Rational { operator, domain } => {
            let left = rational(values, a)?;
            let right = rational(values, b)?;
            let operation = match operator {
                ArithmeticOperator::Add => RationalArithmetic::Add(&left, &right),
                ArithmeticOperator::Subtract => RationalArithmetic::Subtract(&left, &right),
                ArithmeticOperator::Multiply => RationalArithmetic::Multiply(&left, &right),
                ArithmeticOperator::Divide => RationalArithmetic::Divide(&left, &right),
            };
            let result =
                outcome_into_stop(evaluate_rational_arithmetic(operation, Some(domain), meter))?;
            store_value(values, Value::Rational(result))
        }
        OpKind::RationalNegate(domain) => {
            let operand = rational(values, a)?;
            let result = outcome_into_stop(filament_exact::evaluate_rational_arithmetic(
                RationalArithmetic::Negate(&operand),
                Some(domain),
                meter,
            ))?;
            store_value(values, Value::Rational(result))
        }
        OpKind::Decimal { operator, target } => {
            let left = decimal(values, a)?;
            let right = decimal(values, b)?;
            let operation = match operator {
                ArithmeticOperator::Add => DecimalOperation::Add(&left, &right),
                ArithmeticOperator::Subtract => DecimalOperation::Subtract(&left, &right),
                ArithmeticOperator::Multiply => DecimalOperation::Multiply(&left, &right),
                ArithmeticOperator::Divide => DecimalOperation::Divide(&left, &right),
            };
            let result = outcome_into_stop(evaluate_decimal(operation, target, meter))?;
            if let Some(loss) = result.loss() {
                losses.push(LocatedLoss {
                    location: op.location.clone(),
                    loss: ValueLoss::Decimal(loss.clone()),
                });
            }
            store_value(values, Value::Decimal(result.value().clone()))
        }
        OpKind::DecimalNegate(target) => {
            let operand = decimal(values, a)?;
            let result = outcome_into_stop(evaluate_decimal(
                DecimalOperation::Negate(&operand),
                target,
                meter,
            ))?;
            if let Some(loss) = result.loss() {
                losses.push(LocatedLoss {
                    location: op.location.clone(),
                    loss: ValueLoss::Decimal(loss.clone()),
                });
            }
            store_value(values, Value::Decimal(result.value().clone()))
        }
        OpKind::ConvertDecimal { target } => match value(values, a)? {
            Value::Decimal(source) => decimal_conversion(
                DecimalOperation::Round(&source),
                target,
                &op.location,
                meter,
                values,
                losses,
            ),
            Value::Rational(source) => {
                let numerator = Decimal::new(source.numerator().clone(), 0);
                let denominator = Decimal::new(source.denominator().clone(), 0);
                decimal_conversion(
                    DecimalOperation::Divide(&numerator, &denominator),
                    target,
                    &op.location,
                    meter,
                    values,
                    losses,
                )
            }
            _ => Err(Halt::Fault("jit-convert-decimal-source-is-covered")),
        },
        OpKind::ConvertText { target } => {
            let source = match op.operands[0] {
                Repr::Register => Value::Integer(Integer::from(a)),
                Repr::Handle => value(values, a)?,
            };
            let (converted, loss) =
                fsl_eval::value::convert_text_value(types, target, &source, meter)?;
            if let Some(loss) = loss {
                losses.push(LocatedLoss {
                    location: op.location.clone(),
                    loss,
                });
            }
            if let Value::Boolean(value) = converted {
                Ok(i64::from(value))
            } else {
                store_value(values, converted)
            }
        }
        OpKind::ConvertScalar {
            operand,
            source_boolean,
            source_integer,
            integer_result,
        } => {
            let source = if *source_boolean {
                Value::Boolean(a != 0)
            } else if *source_integer {
                Value::Integer(integer_operand(op, values, a, 0)?)
            } else {
                value(values, a)?
            };
            let converted = operand_value(
                types,
                operand,
                &source,
                &UnitScope::new(types.units()),
                meter,
            )?;
            if *integer_result {
                let Value::Integer(converted) = converted else {
                    return Err(Halt::Fault("jit-convert-scalar-integer-result-is-integer"));
                };
                store_integer(values, converted)
            } else {
                store_value(values, converted)
            }
        }
        OpKind::IterationStart {
            shape,
            value_type,
            only_source_filter,
            reduce,
            has_identity,
            identity_boolean,
            identity_integer,
        } => {
            let Value::Collection(source) = value(values, a)? else {
                return Err(Halt::Fault("jit-iteration-source-is-collection"));
            };
            let spec = Spec::new(*shape, value_type, *only_source_filter);
            let identity = if *has_identity {
                Some(if *identity_boolean {
                    Value::Boolean(b != 0)
                } else if *identity_integer {
                    Value::Integer(integer_operand(op, values, b, 1)?)
                } else {
                    value(values, b)?
                })
            } else {
                None
            };
            let state = Iteration::start(&spec, source, identity, *reduce, meter)
                .map_err(iteration_halt)?;
            let index = i64::try_from(iterations.len())
                .map_err(|_| Halt::Fault("jit-iteration-handle-overflow"))?;
            iterations.push(Some(state));
            Ok(index)
        }
        OpKind::IterationNext {
            shape,
            value_type,
            only_source_filter,
            element_boolean,
            element_integer,
        } => {
            let index = iteration_index(iterations, a)?;
            let spec = Spec::new(*shape, value_type, *only_source_filter);
            let state = iterations[index]
                .as_mut()
                .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?;
            match state.next(&spec, meter).map_err(iteration_halt)? {
                Flow::Exhausted => Ok(-1),
                Flow::Visit { element, .. } => {
                    if *element_boolean {
                        match element {
                            Value::Boolean(value) => Ok(i64::from(value)),
                            _ => Err(Halt::Fault("jit-iteration-boolean-element")),
                        }
                    } else if *element_integer {
                        match element {
                            Value::Integer(value) => store_value(values, Value::Integer(value)),
                            _ => Err(Halt::Fault("jit-iteration-integer-element")),
                        }
                    } else {
                        store_value(values, element)
                    }
                }
            }
        }
        OpKind::IterationAccumulator {
            boolean,
            integer: is_integer,
        } => {
            let index = iteration_index(iterations, a)?;
            let accumulator = iterations[index]
                .as_ref()
                .and_then(Iteration::accumulator)
                .cloned()
                .ok_or(Halt::Fault("jit-fold-accumulator-is-present"))?;
            if *boolean {
                match accumulator {
                    Value::Boolean(value) => Ok(i64::from(value)),
                    _ => Err(Halt::Fault("jit-fold-boolean-accumulator")),
                }
            } else if *is_integer {
                match accumulator {
                    Value::Integer(value) => crate::translate::integer_to_i64(&value)
                        .ok_or(Halt::Fault("jit-fold-integer-accumulator-fits-register")),
                    _ => Err(Halt::Fault("jit-fold-integer-accumulator")),
                }
            } else {
                store_value(values, accumulator)
            }
        }
        OpKind::IterationAbsorb {
            shape,
            value_type,
            only_source_filter,
            result_boolean,
            result_integer,
        } => {
            let index = iteration_index(iterations, a)?;
            let result = if *result_boolean {
                Value::Boolean(b != 0)
            } else if *result_integer {
                Value::Integer(integer_operand(op, values, b, 1)?)
            } else {
                value(values, b)?
            };
            let spec = Spec::new(*shape, value_type, *only_source_filter);
            let mut decimal_loss = None;
            let state = iterations[index]
                .as_mut()
                .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?;
            let absorbed = state.absorb(&spec, result, |total, summand| {
                if matches!(shape, IterationShape::Query(Visit::Sum)) {
                    let Some(sum) =
                        fsl_eval::value::collections::sum_exact(value_type, total, summand, meter)
                    else {
                        return Err(Halt::Fault("jit-query-sum-type-is-exact"));
                    };
                    match sum {
                        Ok((value, loss)) => {
                            decimal_loss = loss;
                            Ok(value)
                        }
                        Err(error) => Err(iteration_halt(error)),
                    }
                } else {
                    Ok(summand)
                }
            })?;
            if !matches!(absorbed, Absorbed::Continue) {
                return Err(Halt::Fault("jit-covered-iteration-does-not-short-circuit"));
            }
            if let Some(loss) = decimal_loss {
                losses.push(LocatedLoss {
                    location: op.location.clone(),
                    loss: ValueLoss::Decimal(loss),
                });
            }
            Ok(0)
        }
        OpKind::IterationFinish {
            shape,
            value_type,
            only_source_filter,
            result_boolean,
            result_integer,
        } => {
            let index = iteration_index(iterations, a)?;
            let state = iterations[index]
                .take()
                .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?;
            let spec = Spec::new(*shape, value_type, *only_source_filter);
            let finished = state.finish(&spec, false, meter).map_err(iteration_halt)?;
            if *result_boolean {
                match finished.value {
                    Value::Boolean(value) => Ok(i64::from(value)),
                    _ => Err(Halt::Fault("jit-iteration-boolean-result")),
                }
            } else if *result_integer {
                match finished.value {
                    Value::Integer(value) => store_value(values, Value::Integer(value)),
                    _ => Err(Halt::Fault("jit-iteration-integer-result")),
                }
            } else {
                store_value(values, finished.value)
            }
        }
        OpKind::Field {
            field,
            optional,
            value_type,
        } => {
            let record = value(values, a)?;
            let read = fsl_eval::value::composite::read_field(
                types,
                record,
                field,
                |declaration, field| graph.scope().record_slot(declaration, field),
                *optional,
                value_type,
            )
            .map_err(|_| Halt::Fault("jit-record-field-read-valid"))?;
            match read.value {
                Value::Boolean(value) => Ok(i64::from(value)),
                value => store_value(values, value),
            }
        }
        OpKind::Contains {
            item_boolean,
            item_integer,
        } => {
            let item = if *item_boolean {
                Value::Boolean(b != 0)
            } else if *item_integer {
                Value::Integer(integer_operand(op, values, b, 1)?)
            } else {
                value(values, b)?
            };
            let Value::Collection(collection) = value(values, a)? else {
                return Err(Halt::Fault("jit-contains-collection-is-covered"));
            };
            let result = fsl_eval::value::collections::contains(&item, &collection, meter)?;
            match result {
                Value::Boolean(found) => Ok(i64::from(found)),
                _ => Err(Halt::Fault("jit-contains-result-is-boolean")),
            }
        }
        OpKind::TupleProject {
            declaration,
            position,
        } => {
            let Value::Composite(tuple) = value(values, a)? else {
                return Err(Halt::Fault("jit-tuple-project-composite-is-covered"));
            };
            if tuple.declaration() != declaration {
                return Err(Halt::Fault("jit-tuple-project-declaration-is-covered"));
            }
            let Some(FieldValue::Present(value)) = tuple.slots().get(*position) else {
                return Err(Halt::Fault("jit-tuple-project-position-is-covered"));
            };
            match value.clone() {
                Value::Boolean(value) => Ok(i64::from(value)),
                value => store_value(values, value),
            }
        }
        OpKind::Index => {
            let position = integer_operand(op, values, b, 1)?;
            let Value::Collection(collection) = value(values, a)? else {
                return Err(Halt::Fault("jit-index-collection-is-covered"));
            };
            let Some(position) = position
                .to_u64()
                .and_then(|position| usize::try_from(position).ok())
            else {
                return Err(Halt::Stop(Stop::Undefined(Undefined::NoElement)));
            };
            let Some(value) = collection.elements().get(position).cloned() else {
                return Err(Halt::Stop(Stop::Undefined(Undefined::NoElement)));
            };
            fsl_eval::value::collections::charge_element(meter)?;
            let value = fsl_eval::value::collections::retain_scalar(value, meter)?;
            match value {
                Value::Boolean(value) => Ok(i64::from(value)),
                value => store_value(values, value),
            }
        }
        OpKind::DropFirst => {
            let Value::Collection(collection) = value(values, a)? else {
                return Err(Halt::Fault("jit-drop-first-collection-is-covered"));
            };
            let result = filament_eval::collection::drop_first(&collection, meter)
                .map_err(|_| Halt::Fault("jit-drop-first-valid-collection"))?;
            store_value(values, outcome_into_stop(result)?)
        }
        OpKind::RemoveOne {
            item_boolean,
            item_integer,
        } => {
            let item = if *item_boolean {
                Value::Boolean(b != 0)
            } else if *item_integer {
                Value::Integer(integer_operand(op, values, b, 1)?)
            } else {
                value(values, b)?
            };
            let Value::Collection(collection) = value(values, a)? else {
                return Err(Halt::Fault("jit-remove-one-collection-is-covered"));
            };
            let result = filament_eval::collection::remove_one(&collection, &item, types, meter)
                .map_err(|_| Halt::Fault("jit-remove-one-valid-collection"))?;
            match result {
                filament_eval::collection::RemovalOutcome::Kernel(outcome) => {
                    store_value(values, outcome_into_stop(outcome)?)
                }
                filament_eval::collection::RemovalOutcome::Incomplete(cause) => {
                    Err(Halt::FamilyIncomplete(Box::new(cause)))
                }
            }
        }
        OpKind::Flatten { result_type } => {
            let Value::Collection(outer) = value(values, a)? else {
                return Err(Halt::Fault("jit-flatten-collection-is-covered"));
            };
            let result = fsl_eval::value::collections::flatten(result_type, &outer, meter)
                .map_err(|halt| match halt {
                    fsl_eval::value::collections::ValueCollectionHalt::Stop(stop) => {
                        Halt::Stop(stop)
                    }
                    _ => Halt::Fault("jit-flatten-valid-collection"),
                })?;
            store_value(values, result)
        }
        OpKind::ConvertCollection { target } => {
            let Value::Collection(source) = value(values, a)? else {
                return Err(Halt::Fault("jit-convert-collection-source-is-covered"));
            };
            let (result, _) = fsl_eval::value::collections::convert(target, &source, false, meter)?;
            store_value(values, result)
        }
        OpKind::Size => {
            let size = match value(values, a)? {
                Value::Text(text) => Integer::from(text.length()),
                Value::Collection(collection) => Integer::from(collection.elements().len()),
                _ => return Err(Halt::Fault("jit-size-operand-is-covered")),
            };
            meter
                .charge(Charge::new(ChargePoint::CollectionResultRetain).results(1))
                .map_err(Stop::Incomplete)?;
            store_value(values, Value::Integer(size))
        }
        OpKind::Negate => {
            let value = integer_operand(op, values, a, 0)?;
            let result = outcome_into_stop(evaluate_integer_arithmetic(
                IntegerArithmetic::Negate(&value),
                None,
                meter,
            ))?;
            store_integer(values, result)
        }
        OpKind::Divide {
            operator,
            selection,
        } => {
            let left = integer_operand(op, values, a, 0)?;
            let right = integer_operand(op, values, b, 1)?;
            let outcome = divide(*operator, selection.as_ref(), &left, &right, meter)
                .ok_or(Halt::Fault("jit-division-selection-missing"))?;
            let result = outcome_into_stop(outcome)?;
            store_integer(values, result)
        }
        OpKind::ExactDivide(domain) => {
            let left = Rational::from_integer(integer_operand(op, values, a, 0)?);
            let right = Rational::from_integer(integer_operand(op, values, b, 1)?);
            let result = outcome_into_stop(evaluate_rational_arithmetic(
                RationalArithmetic::Divide(&left, &right),
                Some(domain),
                meter,
            ))?;
            store_value(values, Value::Rational(result))
        }
        OpKind::Order { operator, kind } => {
            let outcome = match kind {
                OrderedKind::Integers => {
                    let left = integer_operand(op, values, a, 0)?;
                    let right = integer_operand(op, values, b, 1)?;
                    order_numbers(*operator, OrderedOperands::Integers(&left, &right), meter)
                }
                OrderedKind::Rationals => {
                    let left = rational(values, a)?;
                    let right = rational(values, b)?;
                    order_numbers(*operator, OrderedOperands::Rationals(&left, &right), meter)
                }
                OrderedKind::Decimals => {
                    let left = decimal(values, a)?;
                    let right = decimal(values, b)?;
                    order_numbers(*operator, OrderedOperands::Decimals(&left, &right), meter)
                }
                OrderedKind::Texts => {
                    let left = match value(values, a)? {
                        Value::Text(value) => value,
                        _ => return Err(Halt::Fault("jit-left-text-handle-is-valid")),
                    };
                    let right = match value(values, b)? {
                        Value::Text(value) => value,
                        _ => return Err(Halt::Fault("jit-right-text-handle-is-valid")),
                    };
                    let operator = match operator {
                        filament_exact::OrderingOperator::Less => {
                            filament_exact::ComparisonOperator::Less
                        }
                        filament_exact::OrderingOperator::LessOrEqual => {
                            filament_exact::ComparisonOperator::LessOrEqual
                        }
                        filament_exact::OrderingOperator::Greater => {
                            filament_exact::ComparisonOperator::Greater
                        }
                        filament_exact::OrderingOperator::GreaterOrEqual => {
                            filament_exact::ComparisonOperator::GreaterOrEqual
                        }
                    };
                    filament_exact::compare_text(operator, &left, &right, meter)
                        .map_err(|_| Halt::Fault("jit-text-order-types-are-compatible"))?
                }
                _ => return Err(Halt::Fault("jit-order-kind-is-supported")),
            };
            let holds = outcome_into_stop(outcome)?;
            Ok(i64::from(holds))
        }
        OpKind::Equality {
            checked,
            left_boolean,
            left_integer,
            right_boolean,
            right_integer,
        } => {
            let left = if *left_boolean {
                Value::Boolean(a != 0)
            } else if *left_integer {
                Value::Integer(integer_operand(op, values, a, 0)?)
            } else {
                value(values, a).map_err(|_| Halt::Fault("jit-left-equality-handle-is-valid"))?
            };
            let right = if *right_boolean {
                Value::Boolean(b != 0)
            } else if *right_integer {
                Value::Integer(integer_operand(op, values, b, 1)?)
            } else {
                value(values, b).map_err(|_| Halt::Fault("jit-right-equality-handle-is-valid"))?
            };
            let holds = outcome_into_stop(checked.evaluate(types, &left, &right, meter))?;
            Ok(i64::from(holds))
        }
        OpKind::Not => {
            let result =
                outcome_into_stop(evaluate_boolean(BooleanConnective::Not(a != 0), meter))?;
            Ok(i64::from(result))
        }
        OpKind::Retain => {
            let result = retain_boolean(a != 0, meter).map_err(Stop::Incomplete)?;
            Ok(i64::from(result))
        }
        OpKind::ChargeCall => {
            meter
                .charge(Charge::new(ChargePoint::FunctionCall))
                .map_err(Stop::Incomplete)?;
            Ok(0)
        }
        OpKind::Coerce(target) => {
            let value = integer_operand(op, values, a, 0)?;
            if target.contains(&value) {
                store_integer(values, value)
            } else {
                Err(Halt::Stop(Stop::Refused(Refusal::IntegerOutOfDomain {
                    target: Box::new(target.clone()),
                })))
            }
        }
    }
}

#[implements("FR-560-AC-2")]
fn start_frame(
    call_arguments: &mut Vec<Vec<Value>>,
    call_argument_occurrences: &mut Vec<Vec<Integer>>,
    call_slots: &mut Vec<Vec<i64>>,
) -> i64 {
    let index = call_arguments.len();
    call_arguments.push(Vec::new());
    call_argument_occurrences.push(Vec::new());
    call_slots.push(Vec::new());
    i64::try_from(index).unwrap_or(i64::MAX)
}

#[cfg(test)]
mod backend_conformance {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-294-AC-8", "NFR-130-AC-5")]
    #[test]
    fn oversized_frame_counts_are_not_truncated_into_an_admission() {
        let too_large = Integer::from(u64::MAX).add(&Integer::one());
        for (live, next) in [(0, too_large), (u64::MAX, Integer::one())] {
            let stopped =
                admit_live_frame(live, &next, u64::MAX).expect_err("exact count exceeds the bound");
            assert_eq!(
                stopped.limit_kind,
                filament_exact::LimitKind::LiveOccurrences
            );
            assert_eq!(stopped.consumed, live);
            assert_eq!(stopped.next_charge, next);
            assert_eq!(stopped.limit, u64::MAX);
        }
    }
}
