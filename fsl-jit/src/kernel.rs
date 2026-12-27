// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-561, FR-562: the kernel operation behind each shim.
//!
//! Every operation runs under the execution's [`EvalContext`]: its [`Bounds`] and
//! builder budget decide value-limit refusals exactly as they do for the
//! interpreter, and its one step counter counts the shim call that reached
//! the operation (see [`KernelState::dispatch`]).

use std::collections::{BTreeSet, VecDeque};

use filament_checked::node::Visit;
use filament_eval::{FrameRecord, StopRecord};
use filament_exact::{
    evaluate_boolean, evaluate_decimal, evaluate_integer_arithmetic,
    evaluate_native_integer_arithmetic, evaluate_rational_arithmetic, form, order_numbers,
    ArithmeticOperator, BooleanConnective, Bounds, CollectionKind, CollectionType, Decimal,
    DecimalOperation, DecimalResult, DecimalType, FieldValue, Integer, IntegerArithmetic,
    LimitKind, NativeInteger, NativeIntegerOperands, Needed, NodeKey, ObjectReference,
    OrderedOperands, Outcome, PhysicalStop, Presence, Rational, RationalArithmetic, RationalDomain,
    Refusal, SemanticStop, Stop, StorageBox, StorageLease, Undefined, UnionValue, Value, ValueType,
};
use filament_semantic_value::catalog::CatalogCoded;
use filament_semantic_value::declaration::{CompositeShape, FieldRef, TypeEnvironment};
use filament_semantic_value::incomplete::UnavailableObservation;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::loss::LocatedLoss;
use filament_semantic_value::quantity::UnitScope;
use fsl_eval::context::EvalContext;
use fsl_eval::value::{convert_exact_scalar, NamedPopulationIncomplete, ScalarConversionStop};

use crate::invariant::JitInvariant;
use crate::operand_pool::{OperandMeta, OperandRecord};
use crate::shim::{
    divide, BuildCollectionData, BuildRecordData, BuildTupleData, BuildUnionData, BuildValueData,
    CoerceData, ContainsData, ConvertCollectionData, ConvertDecimalData, ConvertScalarData,
    ConvertTextData, DecimalOperationData, DivideOperationData, EqualityOperationData, FieldData,
    FlattenData, FrameArgumentData, IterationAbsorbData, IterationAccumulatorData,
    IterationFinishData, IterationNextData, IterationStartData, NamedAllInstancesData, Op,
    OrderOperationData, PopulationObjectsData, RationalOperationData, ReachesData, RemoveOneData,
    SequencePushData, ShimOp, TupleProjectData, UnionMemberData, UnionPayloadData,
};
use filament_checked::node::{Arithmetic, Connective, OrderedKind};
use fsl_eval::value::collections::{Absorbed, Flow, Iteration, Shape as IterationShape, Spec};
use fsl_eval::value::composite::{
    construct_record, construct_tuple, CompositeFault, CompositeHalt,
};
use fsl_plan::analysis::analysis;
use fsl_plan::{KernelOp as OpKind, NativeArithmetic, Repr};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

#[cfg(feature = "test-support")]
std::thread_local! {
    static INTEGER_ARITHMETIC_CALLS: std::cell::RefCell<Vec<(Arithmetic, String, String)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Drain the current thread's exact integer arithmetic calls through the fixed
/// shim, each as the operator and the canonical spelling of its two operands.
#[cfg(feature = "test-support")]
pub fn take_integer_arithmetic_calls_for_test() -> Vec<(Arithmetic, String, String)> {
    INTEGER_ARITHMETIC_CALLS.with(|calls| std::mem::take(&mut *calls.borrow_mut()))
}

#[cfg(feature = "test-support")]
fn spelled(integer: &Integer) -> String {
    let context = analysis();
    integer
        .to_decimal_text(context.bounds(), context.storage())
        .map_or_else(|_| String::new(), |text| text.as_str().to_owned())
}

/// Why a kernel operation did not return a value.
pub(crate) enum Halt {
    /// The kernel's own stop, passed up unchanged with the node's location.
    Stop(Stop),
    /// A typed kernel stop at a child of this operation.
    LocatedStop(Stop, ExpressionLocation),
    /// A refusal from an evaluation family.
    FamilyRefused(Box<dyn CatalogCoded>),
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

impl From<CompositeHalt> for Halt {
    fn from(halt: CompositeHalt) -> Self {
        match halt {
            CompositeHalt::Stop(stop) => Self::Stop(stop),
            CompositeHalt::Fault(fault) => fault.into(),
        }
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

/// The completed value of a kernel outcome, or its stop.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Halt> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(Halt::Stop(stop)),
    }
}

/// An operand the operation reads: a value built from a register word, or the
/// call-local table's retained value.
enum Operand {
    Built(Value),
    Held(StorageBox<Value>),
}

impl Operand {
    fn get(&self) -> &Value {
        match self {
            Self::Built(value) => value,
            Self::Held(held) => held,
        }
    }

    #[implements("FR-560-AC-2")]
    fn integer(&self) -> Result<&Integer, Halt> {
        match self.get() {
            Value::Integer(integer) => Ok(integer),
            _ => Err(Halt::Fault("jit-integer-handle-is-valid")),
        }
    }

    /// The operand as an owned value, copied under the execution's bounds
    /// unless it was built from a register.
    fn into_owned(self, exec: &EvalContext<'_>) -> Result<Value, Halt> {
        match self {
            Self::Built(value) => Ok(value),
            Self::Held(held) => Ok(held.checked_copy(exec.bounds(), exec.builder())?),
        }
    }
}

/// The table value at `handle`, sharing its payload.
fn held(values: &[StorageBox<Value>], handle: i64) -> Result<StorageBox<Value>, Halt> {
    usize::try_from(handle)
        .ok()
        .and_then(|index| values.get(index))
        .cloned()
        .ok_or(Halt::Fault("jit-value-handle-is-valid"))
}

/// A bounded integer operand: a register word, or an exact table value.
fn integer_operand(
    operands: [Repr; 2],
    values: &[StorageBox<Value>],
    word: i64,
    position: usize,
) -> Result<Operand, Halt> {
    match operands[position] {
        Repr::Register => Ok(Operand::Built(Value::Integer(Integer::from(word)))),
        Repr::Handle => {
            let operand = Operand::Held(held(values, word)?);
            operand.integer()?;
            Ok(operand)
        }
    }
}

/// An operand carried as a Boolean word, a bounded integer, or a table handle.
fn scalar_operand(
    operands: [Repr; 2],
    values: &[StorageBox<Value>],
    (word, position): (i64, usize),
    (boolean, integer): (bool, bool),
) -> Result<Operand, Halt> {
    if boolean {
        Ok(Operand::Built(Value::Boolean(word != 0)))
    } else if integer {
        integer_operand(operands, values, word, position)
    } else {
        Ok(Operand::Held(held(values, word)?))
    }
}

fn rational(value: &Value) -> Result<&Rational, Halt> {
    match value {
        Value::Rational(value) => Ok(value),
        _ => Err(Halt::Fault("jit-rational-handle-is-valid")),
    }
}

fn decimal(value: &Value) -> Result<&Decimal, Halt> {
    match value {
        Value::Decimal(value) => Ok(value),
        _ => Err(Halt::Fault("jit-decimal-handle-is-valid")),
    }
}

/// Retain `value` in the call-local table under the execution's builder
/// budget and return its handle.
#[implements("FR-560-AC-2")]
fn store(
    values: &mut Vec<StorageBox<Value>>,
    exec: &EvalContext<'_>,
    value: &Value,
) -> Result<i64, Halt> {
    let handle = i64::try_from(values.len())
        .map_err(|_| Halt::Fault(JitInvariant::ValueHandleOverflow.invariant()))?;
    let (bounds, storage) = (exec.bounds(), exec.builder());
    values.push(StorageBox::admitted(
        value.checked_copy(bounds, storage)?,
        bounds,
        storage,
    )?);
    Ok(handle)
}

/// Retain an already admitted clause receiver without charging the value-copy
/// budget used for authored parameters.
#[implements("FR-560-AC-2")]
fn store_admitted_reference(
    values: &mut Vec<StorageBox<Value>>,
    exec: &EvalContext<'_>,
    value: &ObjectReference,
) -> Result<i64, Halt> {
    let handle = i64::try_from(values.len())
        .map_err(|_| Halt::Fault(JitInvariant::ValueHandleOverflow.invariant()))?;
    let (bounds, storage) = (exec.bounds(), exec.builder());
    values.push(StorageBox::admitted(
        Value::Reference(value.clone()),
        bounds,
        storage,
    )?);
    Ok(handle)
}

fn iteration_index(iterations: &[Option<Iteration>], handle: i64) -> Result<usize, Halt> {
    usize::try_from(handle)
        .ok()
        .filter(|index| iterations.get(*index).is_some_and(Option::is_some))
        .ok_or(Halt::Fault("jit-iteration-handle-is-valid"))
}

/// The stop a bounded interval membership test reports instead of an answer,
/// as the interpreter reports it.
fn membership_stop(failure: filament_exact::NumericMembershipFailure) -> Stop {
    match failure {
        filament_exact::NumericMembershipFailure::UnsupportedSize {
            measured_bits,
            limit_bits,
            ..
        } => Stop::ValueLimit {
            limit: filament_exact::LimitKind::IntegerBits,
            bound: limit_bits,
            needed: Needed::Exact(measured_bits),
        },
        filament_exact::NumericMembershipFailure::Cancelled(cause) => Stop::Cancelled { cause },
    }
}

fn iteration_halt(halt: fsl_eval::value::collections::ValueCollectionHalt) -> Halt {
    match halt {
        fsl_eval::value::collections::ValueCollectionHalt::Stop(stop) => Halt::Stop(stop),
        fsl_eval::value::collections::ValueCollectionHalt::Fault(invariant) => {
            Halt::Fault(invariant)
        }
        fsl_eval::value::collections::ValueCollectionHalt::SumSeedOutOfDomain => Halt::Stop(
            Stop::Semantic(SemanticStop::Undefined(Undefined::SumOutOfDomain)),
        ),
        fsl_eval::value::collections::ValueCollectionHalt::OnlyNotOne { .. } => {
            Halt::Fault("jit-only-cardinality-family-result-unimplemented")
        }
    }
}

fn edge_targets(
    environment: &ObjectEnvironment,
    types: &TypeEnvironment,
    current: &ObjectReference,
    edge: &FieldRef,
) -> Result<Vec<ObjectReference>, Halt> {
    let declared = types
        .attributes(current.object_type().clone())
        .ok_or(Halt::Fault("jit-reaches-object-attributes-are-declared"))?;
    let attribute = declared
        .iter()
        .find(|attribute| attribute.stands_for(edge))
        .ok_or(Halt::Fault(
            "jit-reaches-edge-is-declared-on-current-object",
        ))?;
    let field = attribute.field();
    let slot = environment
        .attribute(types, current, edge)
        .ok_or(Halt::Fault("jit-reaches-edge-slot-is-present"))?;
    match field.value_type() {
        ValueType::Reference(_) => match (slot, field.presence()) {
            (FieldValue::Present(Value::Reference(reference)), _) => Ok(vec![reference.clone()]),
            (FieldValue::Absent | FieldValue::Null, Presence::Optional) => Ok(Vec::new()),
            _ => Err(Halt::Fault(
                "jit-reaches-reference-slot-has-reference-value",
            )),
        },
        ValueType::Collection(collection) if collection.kind() == CollectionKind::Sequence => {
            let FieldValue::Present(Value::Collection(values)) = slot else {
                return Err(Halt::Fault(
                    "jit-reaches-sequence-slot-has-collection-value",
                ));
            };
            values
                .elements()
                .iter()
                .map(|value| match value {
                    Value::Reference(reference) => Ok(reference.clone()),
                    _ => Err(Halt::Fault("jit-reaches-sequence-element-is-reference")),
                })
                .collect()
        }
        _ => Err(Halt::Fault(
            "jit-reaches-edge-is-reference-or-reference-sequence",
        )),
    }
}

fn reaches(
    environment: &ObjectEnvironment,
    types: &TypeEnvironment,
    bounds: &Bounds,
    source: &ObjectReference,
    target: &ObjectReference,
    edge: &FieldRef,
) -> Result<bool, Halt> {
    let mut discovered = BTreeSet::new();
    discovered.insert(source.clone());
    let mut queue = VecDeque::new();
    queue.push_back(source.clone());
    bounds.poll()?;
    while let Some(current) = queue.pop_front() {
        for next in edge_targets(environment, types, &current, edge)? {
            bounds.poll()?;
            if next == *target {
                return Ok(true);
            }
            if discovered.insert(next.clone()) {
                queue.push_back(next);
            }
        }
    }
    Ok(false)
}

/// The decimal a kernel decimal operation completed with, copied under the
/// execution's bounds. A result that rounded has its loss record copied and
/// pushed to `losses` at the operation's location.
fn decimal_value(
    outcome: Outcome<DecimalResult>,
    exec: &EvalContext<'_>,
    losses: &mut Vec<LocatedLoss>,
    location: &ExpressionLocation,
) -> Result<Value, Halt> {
    let result = completed(outcome)?;
    if let Some(loss) = result.loss() {
        losses.push(LocatedLoss {
            location: location.clone(),
            loss: filament_semantic_value::loss::ValueLoss::Decimal(
                loss.checked_copy(exec.bounds(), exec.builder())?,
            ),
        });
    }
    Ok(Value::Decimal(
        result.value().checked_copy(exec.bounds(), exec.builder())?,
    ))
}

/// The decimal `(n, 0)` of an integer, copied under the execution's bounds.
fn decimal_of(n: &Integer, exec: &EvalContext<'_>) -> Result<Decimal, Halt> {
    let coefficient = n.checked_copy(exec.bounds(), exec.builder())?;
    Ok(Decimal::from_coefficient(
        coefficient,
        0,
        exec.bounds(),
        exec.builder(),
    )?)
}

/// What the kernel operations of one run read and write: the execution
/// context, the checked context, and the values and stacks the operations
/// share.
pub(crate) struct KernelState<'a, 'e> {
    exec: &'a mut EvalContext<'e>,
    types: &'a TypeEnvironment,
    graph: &'a SourceCheckedGraph,
    environment: Option<&'a ObjectEnvironment>,
    /// The exact values register handles index, each holding its storage.
    values: Vec<StorageBox<Value>>,
    builders: Vec<Vec<Value>>,
    sequences: Vec<SequenceState>,
    /// The callee of each call frame started, for the frame stack.
    call_callees: Vec<NodeKey>,
    /// The occurrences of each argument of each call frame started; `None`
    /// when the count is beyond `u64`.
    call_argument_occurrences: Vec<Vec<Option<u64>>>,
    call_slots: Vec<Vec<i64>>,
    /// The calls entered and not yet left: the frame and its occurrences.
    call_frames: Vec<(usize, u64)>,
    continuations: Vec<ContinuationRecord>,
    live_occurrences: u64,
    live_occurrence_limit: u64,
    /// The most value occurrences live at once.
    pub(crate) peak_live_occurrences: u64,
    iterations: Vec<Option<Iteration>>,
    /// The loss records produced by completed kernel operations.
    losses: Vec<LocatedLoss>,
}

struct ContinuationRecord {
    base_call_depth: usize,
    slots: Vec<i64>,
    _lease: StorageLease,
}

struct SequenceState {
    next: Integer,
    high: Integer,
    results: Vec<Value>,
}

fn continuation_capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn continuation_allocation(requested_bytes: usize) -> Stop {
    Stop::Physical(PhysicalStop::Allocation { requested_bytes })
}

impl<'a, 'e> KernelState<'a, 'e> {
    /// The state before any operation, running under `exec`.
    #[implements("NFR-130-AC-5")]
    pub(crate) fn new(
        exec: &'a mut EvalContext<'e>,
        graph: &'a SourceCheckedGraph,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
    ) -> Self {
        Self {
            exec,
            types: graph.scope().types(),
            graph,
            environment,
            values: Vec::new(),
            builders: Vec::new(),
            sequences: Vec::new(),
            call_callees: Vec::new(),
            call_argument_occurrences: Vec::new(),
            call_slots: Vec::new(),
            call_frames: Vec::new(),
            continuations: Vec::new(),
            live_occurrences: initial_live_occurrences,
            live_occurrence_limit,
            peak_live_occurrences: initial_live_occurrences,
            iterations: Vec::new(),
            losses: Vec::new(),
        }
    }

    /// The execution context.
    pub(crate) fn exec(&self) -> &EvalContext<'e> {
        self.exec
    }

    /// Take one dispatch of the execution's step counter and poll
    /// cancellation: the entry of every shim call, and with it every compiled
    /// backedge, since a loop iteration and a call both cross a shim. A
    /// `stop-at-step` request or an observed cancel stops here, before the
    /// operation's effects.
    ///
    /// # Errors
    /// The cancellation stop at this dispatch.
    pub(crate) fn dispatch(&mut self) -> Result<(), Stop> {
        self.exec.begin_dispatch().map(|_| ())
    }

    /// The refusal of a native operation's operand over the integer-width
    /// bound, with the node it is read at: the interpreter admits each local
    /// or literal it reads under the bounds there, in operand order.
    pub(crate) fn operand_refusal(
        &self,
        op: &Op<'_>,
        (a, b): (i64, i64),
    ) -> Option<(Stop, ExpressionLocation)> {
        self.operand_refusal_meta(
            &OperandMeta {
                operands: op.operands,
                location: op.location.clone(),
                sites: op.sites.clone(),
            },
            (a, b),
        )
    }

    pub(crate) fn operand_refusal_meta(
        &self,
        meta: &OperandMeta,
        (a, b): (i64, i64),
    ) -> Option<(Stop, ExpressionLocation)> {
        [a, b]
            .into_iter()
            .zip(&meta.sites)
            .zip(meta.operands)
            .find_map(|((word, site), repr)| {
                let site = site.as_ref().filter(|_| repr == Repr::Register)?;
                self.exec
                    .bounds()
                    .check(LimitKind::IntegerBits, Integer::from(word).magnitude_bits())
                    .err()
                    .map(|stop| (stop, site.clone()))
            })
    }

    /// The record of a stop arising now: the frame stack and the step.
    pub(crate) fn stop_record(&self, stop: Option<&Stop>) -> Box<StopRecord> {
        Box::new(self.exec.stop_record(stop, None))
    }

    /// Retain `value` in the call-local table and return its register handle.
    ///
    /// # Errors
    /// The kernel stop of the copy; a handle that overflows is a capacity
    /// stop.
    pub(crate) fn store_value(&mut self, value: &Value) -> Result<i64, Stop> {
        store(&mut self.values, self.exec, value).map_err(|halt| match halt {
            Halt::Stop(stop) | Halt::LocatedStop(stop, _) => stop,
            Halt::FamilyRefused(_) | Halt::FamilyIncomplete(_) | Halt::Fault(_) => {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                })
            }
        })
    }

    /// Retain an already admitted value without charging its copy budget.
    pub(crate) fn store_admitted_reference(
        &mut self,
        value: &ObjectReference,
    ) -> Result<i64, Stop> {
        store_admitted_reference(&mut self.values, self.exec, value).map_err(|halt| match halt {
            Halt::Stop(stop) | Halt::LocatedStop(stop, _) => stop,
            Halt::FamilyRefused(_) | Halt::FamilyIncomplete(_) | Halt::Fault(_) => {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                })
            }
        })
    }

    /// The value a register handle names.
    pub(crate) fn value(&self, handle: i64) -> Option<&Value> {
        usize::try_from(handle)
            .ok()
            .and_then(|index| self.values.get(index))
            .map(|held| &**held)
    }

    /// Lose the live-occurrence count while keeping the open activations, so
    /// that releasing them underflows.
    #[cfg(test)]
    pub(crate) fn forget_live_occurrences_for_test(&mut self) {
        self.live_occurrences = 0;
    }

    /// The loss records of the completed operations, moved out.
    pub(crate) fn take_losses(&mut self) -> Vec<LocatedLoss> {
        std::mem::take(&mut self.losses)
    }

    #[implements("FR-560-AC-2", "NFR-130-AC-5")]
    pub(crate) fn enter_frame(&mut self, frame: i64) -> Result<i64, Halt> {
        let index = usize::try_from(frame).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
        let occurrences = self
            .call_argument_occurrences
            .get(index)
            .ok_or(Halt::Fault("jit-call-frame-index"))?;
        let frame_occurrences = occurrences.iter().try_fold(1_u64, |sum, occurrences| {
            occurrences.and_then(|occurrences| sum.checked_add(occurrences))
        });
        self.live_occurrences = admit_live_frame(
            self.live_occurrences,
            frame_occurrences,
            self.live_occurrence_limit,
        )
        .map_err(Halt::Stop)?;
        let occurrences = frame_occurrences.ok_or(Halt::Fault("jit-admitted-frame-count-fits"))?;
        self.peak_live_occurrences = self.peak_live_occurrences.max(self.live_occurrences);
        let callee = self.call_callees.get(index).cloned();
        self.exec.push_frame(FrameRecord { callee, site: None });
        self.call_frames.push((index, occurrences));
        Ok(0)
    }

    /// Release every activation still open after a stop or an abnormal exit.
    #[implements("FR-1056-AC-3")]
    pub(crate) fn unwind_calls(&mut self) -> Result<(), JitInvariant> {
        while let Some((index, occurrences)) = self.call_frames.pop() {
            self.exec.pop_frame();
            self.live_occurrences = self
                .live_occurrences
                .checked_sub(occurrences)
                .ok_or(JitInvariant::LiveOccurrencesUnderflow)?;
            self.clear_call(index)?;
        }
        self.continuations.clear();
        Ok(())
    }

    fn clear_call(&mut self, index: usize) -> Result<(), JitInvariant> {
        self.call_argument_occurrences
            .get_mut(index)
            .ok_or(JitInvariant::CallFrameIndex)?
            .clear();
        self.call_slots
            .get_mut(index)
            .ok_or(JitInvariant::CallFrameIndex)?
            .clear();
        Ok(())
    }

    /// Close the innermost activation: pop its frame record and release its
    /// occurrences and argument slots.
    fn leave_innermost(&mut self) -> Result<usize, Halt> {
        let (index, occurrences) = self
            .call_frames
            .pop()
            .ok_or(Halt::Fault("jit-call-frame-stack-present"))?;
        self.exec.pop_frame();
        self.live_occurrences = self
            .live_occurrences
            .checked_sub(occurrences)
            .ok_or(Halt::Fault("jit-live-occurrences-do-not-underflow"))?;
        self.clear_call(index)
            .map_err(|invariant| Halt::Fault(invariant.invariant()))?;
        Ok(index)
    }
}

/// Admit a root or nested frame without changing the live count on denial.
/// `next` is the frame's occurrence count, `None` when it is beyond `u64`.
#[implements("NFR-130-AC-4", "NFR-130-AC-5")]
pub(crate) fn admit_live_frame(live: u64, next: Option<u64>, limit: u64) -> Result<u64, Stop> {
    next.and_then(|next| live.checked_add(next))
        .filter(|total| *total <= limit)
        .ok_or_else(|| Stop::ValueLimit {
            limit: LimitKind::LiveOccurrences,
            bound: limit,
            needed: next.map_or(Needed::Unrepresentable, |next| {
                Needed::from_size(u128::from(live) + u128::from(next))
            }),
        })
}

/// The occurrences of a frame holding `arguments`: one for the frame and the
/// occurrences of each argument. `None` when the count is beyond `u64`.
///
/// # Errors
/// The kernel stop of a count over the execution's bounds.
#[implements("NFR-130-AC-5")]
pub(crate) fn frame_occurrences(
    arguments: &[&Value],
    exec: &EvalContext<'_>,
) -> Result<Option<u64>, Stop> {
    let mut total = Some(1_u64);
    for argument in arguments {
        let occurrences = argument.occ(exec.bounds(), exec.builder())?.to_u64();
        total = total.and_then(|total| occurrences.and_then(|o| total.checked_add(o)));
    }
    Ok(total)
}

impl KernelState<'_, '_> {
    /// Admit a root frame after its exact-value arguments were copied.
    pub(crate) fn admit_initial_frame(
        &mut self,
        next: Option<u64>,
        live_limit: u64,
    ) -> Result<(), Stop> {
        self.live_occurrences = admit_live_frame(self.live_occurrences, next, live_limit)?;
        self.peak_live_occurrences = self.peak_live_occurrences.max(self.live_occurrences);
        Ok(())
    }

    /// Store an exact literal as a call-local register handle.
    pub(crate) fn run_literal(&mut self, value: &Value) -> Result<i64, Halt> {
        store(&mut self.values, self.exec, value)
    }

    pub(crate) fn run_check_native(
        &mut self,
        operation: &NativeArithmetic,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let operands = if operation.unary {
            NativeIntegerOperands::Unary {
                operand: NativeInteger::new(i128::from(a)),
            }
        } else {
            NativeIntegerOperands::Binary {
                left: NativeInteger::new(i128::from(a)),
                right: NativeInteger::new(i128::from(b)),
            }
        };
        let admitted = operation
            .plan
            .admit(operands)
            .map_err(|_| Halt::Fault("jit-native-operands-fit-checked-intervals"))?;
        completed(evaluate_native_integer_arithmetic(
            admitted,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        Ok(0)
    }

    pub(crate) fn run_integer_arithmetic(
        &mut self,
        operator: Arithmetic,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let left = integer_operand(operands, &self.values, a, 0)?;
        let right = integer_operand(operands, &self.values, b, 1)?;
        let (left, right) = (left.integer()?, right.integer()?);
        #[cfg(feature = "test-support")]
        INTEGER_ARITHMETIC_CALLS.with(|calls| {
            calls
                .borrow_mut()
                .push((operator, spelled(left), spelled(right)));
        });
        let operation = match operator {
            Arithmetic::Add => IntegerArithmetic::Add(left, right),
            Arithmetic::Subtract => IntegerArithmetic::Subtract(left, right),
            Arithmetic::Multiply => IntegerArithmetic::Multiply(left, right),
        };
        let result = completed(evaluate_integer_arithmetic(
            operation,
            None,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Integer(result))
    }

    pub(crate) fn run_rational_arithmetic(
        &mut self,
        data: &RationalOperationData<'_>,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let (left, right) = (held(&self.values, a)?, held(&self.values, b)?);
        let (left, right) = (rational(&left)?, rational(&right)?);
        let operation = match data.operator {
            ArithmeticOperator::Add => RationalArithmetic::Add(left, right),
            ArithmeticOperator::Subtract => RationalArithmetic::Subtract(left, right),
            ArithmeticOperator::Multiply => RationalArithmetic::Multiply(left, right),
            ArithmeticOperator::Divide => RationalArithmetic::Divide(left, right),
        };
        let result = completed(evaluate_rational_arithmetic(
            operation,
            Some(data.domain),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Rational(result))
    }

    pub(crate) fn run_rational_negate(
        &mut self,
        domain: &RationalDomain,
        a: i64,
    ) -> Result<i64, Halt> {
        let operand = held(&self.values, a)?;
        let result = completed(evaluate_rational_arithmetic(
            RationalArithmetic::Negate(rational(&operand)?),
            Some(domain),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Rational(result))
    }

    pub(crate) fn run_decimal_arithmetic(
        &mut self,
        data: &DecimalOperationData<'_>,
        location: &ExpressionLocation,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let (left, right) = (held(&self.values, a)?, held(&self.values, b)?);
        let (left, right) = (decimal(&left)?, decimal(&right)?);
        let operation = match data.operator {
            ArithmeticOperator::Add => DecimalOperation::Add(left, right),
            ArithmeticOperator::Subtract => DecimalOperation::Subtract(left, right),
            ArithmeticOperator::Multiply => DecimalOperation::Multiply(left, right),
            ArithmeticOperator::Divide => DecimalOperation::Divide(left, right),
        };
        let result = decimal_value(
            evaluate_decimal(
                operation,
                data.target,
                self.exec.bounds(),
                self.exec.builder(),
            ),
            self.exec,
            &mut self.losses,
            location,
        )?;
        store(&mut self.values, self.exec, &result)
    }

    pub(crate) fn run_decimal_negate(
        &mut self,
        target: &DecimalType,
        location: &ExpressionLocation,
        a: i64,
    ) -> Result<i64, Halt> {
        let operand = held(&self.values, a)?;
        let result = decimal_value(
            evaluate_decimal(
                DecimalOperation::Negate(decimal(&operand)?),
                target,
                self.exec.bounds(),
                self.exec.builder(),
            ),
            self.exec,
            &mut self.losses,
            location,
        )?;
        store(&mut self.values, self.exec, &result)
    }

    pub(crate) fn run_negate(&mut self, operands: [Repr; 2], a: i64) -> Result<i64, Halt> {
        let operand = integer_operand(operands, &self.values, a, 0)?;
        let result = completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Negate(operand.integer()?),
            None,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Integer(result))
    }

    pub(crate) fn run_divide(
        &mut self,
        data: &DivideOperationData,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let left = integer_operand(operands, &self.values, a, 0)?;
        let right = integer_operand(operands, &self.values, b, 1)?;
        let outcome = divide(
            data.operator,
            data.selection.as_ref(),
            left.integer()?,
            right.integer()?,
            self.exec,
        )
        .ok_or(Halt::Fault("jit-division-selection-missing"))?;
        store(
            &mut self.values,
            self.exec,
            &Value::Integer(completed(outcome)?),
        )
    }

    pub(crate) fn run_exact_divide(
        &mut self,
        domain: &RationalDomain,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let left = integer_operand(operands, &self.values, a, 0)?;
        let right = integer_operand(operands, &self.values, b, 1)?;
        let left = Rational::from_parts(
            left.integer()?,
            &Integer::one(),
            self.exec.bounds(),
            self.exec.builder(),
        )?;
        let right = Rational::from_parts(
            right.integer()?,
            &Integer::one(),
            self.exec.bounds(),
            self.exec.builder(),
        )?;
        let result = completed(evaluate_rational_arithmetic(
            RationalArithmetic::Divide(&left, &right),
            Some(domain),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Rational(result))
    }

    pub(crate) fn run_order(
        &mut self,
        data: &OrderOperationData,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let storage = self.exec.builder();
        let outcome = match data.kind {
            OrderedKind::Integers => {
                let left = integer_operand(operands, &self.values, a, 0)?;
                let right = integer_operand(operands, &self.values, b, 1)?;
                order_numbers(
                    data.operator,
                    OrderedOperands::Integers(left.integer()?, right.integer()?),
                    self.exec.bounds(),
                    storage,
                )
            }
            OrderedKind::Rationals => {
                let (left, right) = (held(&self.values, a)?, held(&self.values, b)?);
                order_numbers(
                    data.operator,
                    OrderedOperands::Rationals(rational(&left)?, rational(&right)?),
                    self.exec.bounds(),
                    storage,
                )
            }
            OrderedKind::Decimals => {
                let (left, right) = (held(&self.values, a)?, held(&self.values, b)?);
                order_numbers(
                    data.operator,
                    OrderedOperands::Decimals(decimal(&left)?, decimal(&right)?),
                    self.exec.bounds(),
                    storage,
                )
            }
            OrderedKind::Texts => {
                let (left, right) = (held(&self.values, a)?, held(&self.values, b)?);
                let Value::Text(left) = &*left else {
                    return Err(Halt::Fault("jit-left-text-handle-is-valid"));
                };
                let Value::Text(right) = &*right else {
                    return Err(Halt::Fault("jit-right-text-handle-is-valid"));
                };
                let operator = match data.operator {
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
                filament_exact::compare_text(operator, left, right, self.exec.bounds(), storage)
                    .map_err(|_| Halt::Fault("jit-text-order-types-are-compatible"))?
            }
            _ => return Err(Halt::Fault("jit-order-kind-is-supported")),
        };
        Ok(i64::from(completed(outcome)?))
    }

    pub(crate) fn run_equality(
        &mut self,
        data: &EqualityOperationData<'_>,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let left = scalar_operand(
            operands,
            &self.values,
            (a, 0),
            (data.left_boolean, data.left_integer),
        )
        .map_err(|_| Halt::Fault("jit-left-equality-handle-is-valid"))?;
        let right = scalar_operand(
            operands,
            &self.values,
            (b, 1),
            (data.right_boolean, data.right_integer),
        )
        .map_err(|_| Halt::Fault("jit-right-equality-handle-is-valid"))?;
        let holds = completed(data.checked.evaluate(
            self.types,
            left.get(),
            right.get(),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        Ok(i64::from(holds))
    }

    pub(crate) fn run_not(&mut self, value: i64) -> Result<i64, Halt> {
        let result = completed(evaluate_boolean(
            BooleanConnective::Not(value != 0),
            self.exec.bounds(),
        ))?;
        Ok(i64::from(result))
    }

    pub(crate) fn run_connective(
        &mut self,
        connective: Connective,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let (left, right) = (a != 0, b != 0);
        let decided = match connective {
            Connective::And => BooleanConnective::And(left, right),
            Connective::Or => BooleanConnective::Or(left, right),
            Connective::Implies => BooleanConnective::Implies(left, right),
        };
        Ok(i64::from(completed(evaluate_boolean(
            decided,
            self.exec.bounds(),
        ))?))
    }

    pub(crate) fn run_materialize(&mut self, operands: [Repr; 2], a: i64) -> Result<i64, Halt> {
        let operand = integer_operand(operands, &self.values, a, 0)?;
        store(&mut self.values, self.exec, operand.get())
    }

    pub(crate) fn run_unbox(&mut self, handle: i64) -> Result<i64, Halt> {
        match &*held(&self.values, handle)? {
            Value::Integer(integer) => analysis()
                .to_i64(integer)
                .ok_or(Halt::Fault("jit-bounded-integer-fits-register")),
            _ => Err(Halt::Fault("jit-unboxed-value-is-integer")),
        }
    }

    pub(crate) fn run_size(&mut self, handle: i64) -> Result<i64, Halt> {
        let operand = held(&self.values, handle)?;
        let size = match &*operand {
            Value::Text(text) => Value::Integer(Integer::from(text.text_type().profile().length(
                text.retained(),
                self.exec.bounds(),
                self.exec.builder(),
            )?)),
            Value::Collection(collection) => {
                fsl_eval::value::collections::size(collection, self.exec)?
            }
            _ => return Err(Halt::Fault("jit-size-operand-is-covered")),
        };
        store(&mut self.values, self.exec, &size)
    }

    pub(crate) fn run_population_objects(
        &mut self,
        data: &PopulationObjectsData<'_>,
    ) -> Result<i64, Halt> {
        let environment = self
            .environment
            .ok_or(Halt::Fault("jit-population-environment-is-present"))?;
        let members = environment
            .population_members(&PopulationKey::from_declaration(&data.population))
            .ok_or(Halt::Fault("jit-population-members-are-observed"))?;
        let elements = members.iter().cloned().map(Value::Reference).collect();
        let ValueType::Collection(result_type) = data.value_type else {
            return Err(Halt::Fault("jit-population-objects-result-is-collection"));
        };
        let formed = completed(form(
            result_type,
            elements,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &formed)
    }

    pub(crate) fn run_named_all_instances(
        &mut self,
        data: &NamedAllInstancesData<'_>,
    ) -> Result<i64, Halt> {
        let environment = self
            .environment
            .ok_or(Halt::Fault("jit-population-environment-is-present"))?;
        let mut covered = false;
        for member in data.members {
            if self
                .types
                .conforms(data.target, member, self.exec.bounds(), self.exec.builder())?
            {
                covered = true;
                break;
            }
        }
        if !covered {
            return Err(Halt::Fault(
                "jit-all-instances-target-has-declared-coverage",
            ));
        }
        let key = PopulationKey::from_declaration(&data.population);
        if !environment.population_complete(&key) {
            let listed = environment.population_completeness().contains_key(&key);
            return Err(Halt::FamilyRefused(Box::new(NamedPopulationIncomplete {
                population: key,
                listed,
            })));
        }
        let listed = environment
            .population_members(&key)
            .ok_or(Halt::Fault("jit-population-members-are-observed"))?;
        let mut selected = Vec::new();
        for reference in listed {
            self.exec.bounds().poll()?;
            if self.types.conforms(
                reference.object_type(),
                data.target,
                self.exec.bounds(),
                self.exec.builder(),
            )? {
                selected.push(Value::Reference(reference.clone()));
            }
        }
        let result_type = filament_exact::CollectionType::new(
            data.kind,
            ValueType::Reference(data.target.clone()),
            data.bound,
        );
        let formed = completed(form(
            &result_type,
            selected,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &formed)
    }

    pub(crate) fn run_sequence_bound(
        &mut self,
        operands: [Repr; 2],
        value: i64,
    ) -> Result<i64, Halt> {
        let operand = integer_operand(operands, &self.values, value, 0)?;
        let integer = operand.integer()?;
        self.exec
            .bounds()
            .check(LimitKind::IntegerBits, integer.magnitude_bits())?;
        Ok(value)
    }

    pub(crate) fn run_sequence_start(
        &mut self,
        operands: [Repr; 2],
        low_word: i64,
        high_word: i64,
    ) -> Result<i64, Halt> {
        let low = integer_operand(operands, &self.values, low_word, 0)?
            .integer()?
            .checked_copy(self.exec.bounds(), self.exec.builder())?;
        let high = integer_operand(operands, &self.values, high_word, 1)?
            .integer()?
            .checked_copy(self.exec.bounds(), self.exec.builder())?;
        let index = i64::try_from(self.sequences.len())
            .map_err(|_| Halt::Fault("jit-sequence-handle-overflow"))?;
        self.sequences.push(SequenceState {
            next: low,
            high,
            results: Vec::new(),
        });
        Ok(index)
    }

    pub(crate) fn run_sequence_has_next(&mut self, handle: i64) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
        Ok(i64::from(
            self.sequences[index].next <= self.sequences[index].high,
        ))
    }

    pub(crate) fn run_sequence_advance(&mut self, handle: i64) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
        let state = &mut self.sequences[index];
        let needed = u64::try_from(state.results.len())
            .unwrap_or(u64::MAX)
            .saturating_add(1);
        self.exec
            .bounds()
            .check(LimitKind::ValueOccurrences, needed)?;
        let current = state
            .next
            .checked_copy(self.exec.bounds(), self.exec.builder())?;
        state.next = completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&state.next, &Integer::one()),
            None,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Integer(current))
    }

    pub(crate) fn run_sequence_push(
        &mut self,
        data: &SequencePushData,
        operands: [Repr; 2],
        handle: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
        let value = scalar_operand(
            operands,
            &self.values,
            (value_word, 1),
            (data.boolean, data.integer),
        )?
        .into_owned(self.exec)?;
        self.sequences[index].results.push(value);
        Ok(handle)
    }

    pub(crate) fn run_sequence_finish(
        &mut self,
        target: &CollectionType,
        handle: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
        let state = self.sequences.swap_remove(index);
        let formed = completed(form(
            target,
            state.results,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &formed)
    }

    pub(crate) fn run_build_start(&mut self) -> Result<i64, Halt> {
        let index = i64::try_from(self.builders.len())
            .map_err(|_| Halt::Fault("jit-builder-handle-overflow"))?;
        self.builders.push(Vec::new());
        Ok(index)
    }

    pub(crate) fn run_build_value(
        &mut self,
        data: &BuildValueData,
        operands: [Repr; 2],
        handle: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
        let value = scalar_operand(
            operands,
            &self.values,
            (value_word, 1),
            (data.boolean, data.integer),
        )?
        .into_owned(self.exec)?;
        self.builders[index].push(value);
        Ok(handle)
    }

    pub(crate) fn run_build_record(
        &mut self,
        data: &BuildRecordData,
        handle: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
        let arguments = std::mem::take(&mut self.builders[index]);
        let built = construct_record(
            self.types,
            &data.declaration,
            &data.slots,
            arguments,
            self.exec,
        )?;
        store(&mut self.values, self.exec, &built)
    }

    pub(crate) fn run_build_tuple(
        &mut self,
        data: &BuildTupleData,
        handle: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
        let arguments = std::mem::take(&mut self.builders[index]);
        let built = construct_tuple(self.types, &data.declaration, arguments, self.exec)?;
        store(&mut self.values, self.exec, &built)
    }

    pub(crate) fn run_build_union(
        &mut self,
        data: &BuildUnionData,
        handle: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
        let arguments = std::mem::take(&mut self.builders[index]);
        let shape = self
            .types
            .composite(&data.declaration, self.exec.bounds(), self.exec.builder())?
            .map(|value| value.shape());
        let binding = match shape {
            Some(CompositeShape::Union(members)) => members
                .get(data.member)
                .filter(|member| member.positions().len() == arguments.len())
                .and_then(|member| member.member())
                .cloned(),
            _ => None,
        }
        .ok_or(Halt::Fault("jit-union-member-resolves"))?;
        let built = completed(UnionValue::construct_admitted(
            binding,
            arguments,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &built)
    }

    pub(crate) fn run_build_collection(
        &mut self,
        data: &BuildCollectionData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
        let arguments = std::mem::take(&mut self.builders[index]);
        let formed = completed(form(
            data.collection_type,
            arguments,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &formed)
    }

    pub(crate) fn run_union_is_member(
        &mut self,
        data: &UnionMemberData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let Value::Union(union) = &*held(&self.values, handle)? else {
            return Err(Halt::Fault("jit-case-scrutinee-is-union"));
        };
        let (actual, _) = self
            .types
            .union_member(data.declaration, union.variant(), self.exec.bounds())?
            .ok_or(Halt::Fault("jit-case-member-resolves"))?;
        Ok(i64::from(actual == data.member))
    }

    pub(crate) fn run_union_payload(
        &mut self,
        data: &UnionPayloadData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let Value::Union(union) = &*held(&self.values, handle)? else {
            return Err(Halt::Fault("jit-case-scrutinee-is-union"));
        };
        let (actual, _) = self
            .types
            .union_member(data.declaration, union.variant(), self.exec.bounds())?
            .ok_or(Halt::Fault("jit-case-member-resolves"))?;
        if actual != data.member {
            return Err(Halt::Fault("jit-case-arm-matches-scrutinee"));
        }
        let payload = union
            .payload()
            .get(data.position)
            .ok_or(Halt::Fault("jit-case-payload-position-present"))?;
        if data.boolean {
            match payload {
                Value::Boolean(value) => Ok(i64::from(*value)),
                _ => Err(Halt::Fault("jit-case-boolean-payload-kind")),
            }
        } else if data.integer {
            match payload {
                Value::Integer(value) => analysis()
                    .to_i64(value)
                    .ok_or(Halt::Fault("jit-case-bounded-integer-payload-fits")),
                _ => Err(Halt::Fault("jit-case-integer-payload-kind")),
            }
        } else {
            store(&mut self.values, self.exec, payload)
        }
    }

    pub(crate) fn run_field(&mut self, data: &FieldData<'_>, handle: i64) -> Result<i64, Halt> {
        let Self {
            exec,
            types,
            graph,
            values,
            ..
        } = self;
        let record = held(values, handle)?.checked_copy(exec.bounds(), exec.builder())?;
        let read = fsl_eval::value::composite::read_field(
            *types,
            record,
            &data.field,
            |declaration, field| {
                graph
                    .scope()
                    .record_slot(&declaration, field, exec.bounds(), exec.builder())
            },
            data.optional,
            data.value_type,
            *exec,
        )?;
        match read.value {
            Value::Boolean(value) => Ok(i64::from(value)),
            value => store(values, *exec, &value),
        }
    }

    pub(crate) fn run_contains(
        &mut self,
        data: &ContainsData,
        operands: [Repr; 2],
        collection_word: i64,
        item_word: i64,
    ) -> Result<i64, Halt> {
        let item = scalar_operand(
            operands,
            &self.values,
            (item_word, 1),
            (data.item_boolean, data.item_integer),
        )?;
        let collection = held(&self.values, collection_word)?;
        let Value::Collection(collection) = &*collection else {
            return Err(Halt::Fault("jit-contains-collection-is-covered"));
        };
        match fsl_eval::value::collections::contains(item.get(), collection, self.exec)? {
            Value::Boolean(found) => Ok(i64::from(found)),
            _ => Err(Halt::Fault("jit-contains-result-is-boolean")),
        }
    }

    pub(crate) fn run_tuple_project(
        &mut self,
        data: &TupleProjectData,
        handle: i64,
    ) -> Result<i64, Halt> {
        let tuple = held(&self.values, handle)?;
        let Value::Composite(tuple) = &*tuple else {
            return Err(Halt::Fault("jit-tuple-project-composite-is-covered"));
        };
        if tuple.declaration() != &data.declaration {
            return Err(Halt::Fault("jit-tuple-project-declaration-is-covered"));
        }
        let Some(FieldValue::Present(value)) = tuple.slots().get(data.position) else {
            return Err(Halt::Fault("jit-tuple-project-position-is-covered"));
        };
        match value {
            Value::Boolean(value) => Ok(i64::from(*value)),
            value => store(&mut self.values, self.exec, value),
        }
    }

    pub(crate) fn run_index(
        &mut self,
        operands: [Repr; 2],
        collection_word: i64,
        position_word: i64,
    ) -> Result<i64, Halt> {
        let position = integer_operand(operands, &self.values, position_word, 1)?;
        let collection = held(&self.values, collection_word)?;
        let Value::Collection(collection) = &*collection else {
            return Err(Halt::Fault("jit-index-collection-is-covered"));
        };
        let Some(position) = position
            .integer()?
            .to_u64()
            .and_then(|position| usize::try_from(position).ok())
        else {
            return Err(Halt::Stop(Stop::Semantic(SemanticStop::Undefined(
                Undefined::NoElement,
            ))));
        };
        let Some(value) = collection.elements().get(position) else {
            return Err(Halt::Stop(Stop::Semantic(SemanticStop::Undefined(
                Undefined::NoElement,
            ))));
        };
        match value {
            Value::Boolean(value) => Ok(i64::from(*value)),
            value => store(&mut self.values, self.exec, value),
        }
    }

    pub(crate) fn run_drop_first(&mut self, handle: i64) -> Result<i64, Halt> {
        let collection = held(&self.values, handle)?;
        let Value::Collection(collection) = &*collection else {
            return Err(Halt::Fault("jit-drop-first-collection-is-covered"));
        };
        let result = filament_eval::collection::drop_first(collection, self.exec.exec_mut())
            .map_err(|_| Halt::Fault("jit-drop-first-valid-collection"))?;
        let result = completed(result)?;
        store(&mut self.values, self.exec, &result)
    }

    pub(crate) fn run_remove_one(
        &mut self,
        data: &RemoveOneData,
        operands: [Repr; 2],
        collection_word: i64,
        item_word: i64,
    ) -> Result<i64, Halt> {
        let item = scalar_operand(
            operands,
            &self.values,
            (item_word, 1),
            (data.item_boolean, data.item_integer),
        )?;
        let collection = held(&self.values, collection_word)?;
        let Value::Collection(collection) = &*collection else {
            return Err(Halt::Fault("jit-remove-one-collection-is-covered"));
        };
        let result = filament_eval::collection::remove_one(
            collection,
            item.get(),
            self.types,
            self.exec.exec_mut(),
        )
        .map_err(|_| Halt::Fault("jit-remove-one-valid-collection"))?;
        match result {
            filament_eval::collection::RemovalOutcome::Kernel(outcome) => {
                let result = completed(outcome)?;
                store(&mut self.values, self.exec, &result)
            }
            filament_eval::collection::RemovalOutcome::Incomplete(cause) => {
                Err(Halt::FamilyIncomplete(Box::new(cause)))
            }
        }
    }

    pub(crate) fn run_flatten(&mut self, data: &FlattenData<'_>, handle: i64) -> Result<i64, Halt> {
        let outer = held(&self.values, handle)?;
        let Value::Collection(outer) = &*outer else {
            return Err(Halt::Fault("jit-flatten-collection-is-covered"));
        };
        let result = fsl_eval::value::collections::flatten(data.result_type, outer, self.exec)
            .map_err(|halt| match halt {
                fsl_eval::value::collections::ValueCollectionHalt::Stop(stop) => Halt::Stop(stop),
                _ => Halt::Fault("jit-flatten-valid-collection"),
            })?;
        store(&mut self.values, self.exec, &result)
    }

    pub(crate) fn run_convert_collection(
        &mut self,
        data: &ConvertCollectionData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let source = held(&self.values, handle)?;
        let Value::Collection(source) = &*source else {
            return Err(Halt::Fault("jit-convert-collection-source-is-covered"));
        };
        let (result, _) =
            fsl_eval::value::collections::convert(data.target, source, false, self.exec)?;
        store(&mut self.values, self.exec, &result)
    }

    pub(crate) fn run_convert_decimal(
        &mut self,
        data: &ConvertDecimalData<'_>,
        location: &ExpressionLocation,
        handle: i64,
    ) -> Result<i64, Halt> {
        let source = held(&self.values, handle)?;
        let result = match &*source {
            Value::Decimal(source) => decimal_value(
                evaluate_decimal(
                    DecimalOperation::Round(source),
                    data.target,
                    self.exec.bounds(),
                    self.exec.builder(),
                ),
                self.exec,
                &mut self.losses,
                location,
            )?,
            Value::Rational(source) => {
                let numerator = decimal_of(source.numerator(), self.exec)?;
                let denominator = decimal_of(source.denominator(), self.exec)?;
                decimal_value(
                    evaluate_decimal(
                        DecimalOperation::Divide(&numerator, &denominator),
                        data.target,
                        self.exec.bounds(),
                        self.exec.builder(),
                    ),
                    self.exec,
                    &mut self.losses,
                    location,
                )?
            }
            _ => return Err(Halt::Fault("jit-convert-decimal-source-is-covered")),
        };
        store(&mut self.values, self.exec, &result)
    }

    pub(crate) fn run_convert_text(
        &mut self,
        data: &ConvertTextData<'_>,
        location: &ExpressionLocation,
        operands: [Repr; 2],
        handle: i64,
    ) -> Result<i64, Halt> {
        let source = match operands[0] {
            Repr::Register => Operand::Built(Value::Integer(Integer::from(handle))),
            Repr::Handle => Operand::Held(held(&self.values, handle)?),
        };
        let (converted, loss) =
            fsl_eval::value::convert_text_value(self.types, data.target, source.get(), self.exec)?;
        if let Some(loss) = loss {
            self.losses.push(LocatedLoss {
                location: location.clone(),
                loss,
            });
        }
        if let Value::Boolean(value) = converted {
            Ok(i64::from(value))
        } else {
            store(&mut self.values, self.exec, &converted)
        }
    }

    pub(crate) fn run_convert_scalar(
        &mut self,
        data: &ConvertScalarData<'_>,
        operands: [Repr; 2],
        handle: i64,
    ) -> Result<i64, Halt> {
        let source = scalar_operand(
            operands,
            &self.values,
            (handle, 0),
            (data.source_boolean, data.source_integer),
        )?;
        let converted = convert_exact_scalar(
            self.types,
            data.operand,
            source.get(),
            data.source_type,
            data.target_type,
            &UnitScope::new(self.types.units()),
            self.exec,
        )
        .map_err(|error| match error {
            ScalarConversionStop::Kernel(stop) => Halt::Stop(stop),
            ScalarConversionStop::Nonintegral(cause) => Halt::FamilyRefused(Box::new(cause)),
        })?;
        if data.integer_result && !matches!(converted.as_value(), Value::Integer(_)) {
            return Err(Halt::Fault("jit-convert-scalar-integer-result-is-integer"));
        }
        store(&mut self.values, self.exec, converted.as_value())
    }

    pub(crate) fn run_reaches(
        &mut self,
        data: &ReachesData<'_>,
        source_word: i64,
        target_word: i64,
    ) -> Result<i64, Halt> {
        let source_value = held(&self.values, source_word)?;
        let Value::Reference(source) = &*source_value else {
            return Err(Halt::Fault("jit-reaches-source-is-reference"));
        };
        let target_value = held(&self.values, target_word)?;
        let Value::Reference(target) = &*target_value else {
            return Err(Halt::Fault("jit-reaches-target-is-reference"));
        };
        let environment = self
            .environment
            .ok_or(Halt::Fault("jit-reaches-object-environment-is-present"))?;
        reaches(
            environment,
            self.types,
            self.exec.bounds(),
            source,
            target,
            data.edge,
        )
        .map(i64::from)
    }

    pub(crate) fn run_coerce(
        &mut self,
        data: &CoerceData<'_>,
        operands: [Repr; 2],
        handle: i64,
    ) -> Result<i64, Halt> {
        let operand = integer_operand(operands, &self.values, handle, 0)?;
        let contained = data
            .target
            .try_contains_bounded(
                operand.integer()?,
                self.exec.bounds().limits().integer_bits,
                self.exec.bounds().cancel(),
            )
            .map_err(membership_stop)?;
        if contained {
            store(&mut self.values, self.exec, operand.get())
        } else {
            let storage = self.exec.builder();
            Err(Halt::Stop(Stop::Semantic(SemanticStop::Refused(
                Refusal::IntegerOutOfDomain {
                    target: StorageBox::admitted(
                        data.target.checked_copy(self.exec.bounds(), storage)?,
                        self.exec.bounds(),
                        storage,
                    )?,
                },
            ))))
        }
    }

    pub(crate) fn run_iteration_start(
        &mut self,
        data: &IterationStartData<'_>,
        operands: [Repr; 2],
        source_word: i64,
        identity_word: i64,
    ) -> Result<i64, Halt> {
        let source = held(&self.values, source_word)?;
        let Value::Collection(source) = &*source else {
            return Err(Halt::Fault("jit-iteration-source-is-collection"));
        };
        let spec = Spec::new(data.shape, data.value_type);
        let identity = if data.has_identity {
            Some(
                scalar_operand(
                    operands,
                    &self.values,
                    (identity_word, 1),
                    (data.identity_boolean, data.identity_integer),
                )?
                .into_owned(self.exec)?,
            )
        } else {
            None
        };
        let state = Iteration::start(&spec, source.clone(), identity, data.reduce, self.exec)
            .map_err(iteration_halt)?;
        let index = i64::try_from(self.iterations.len())
            .map_err(|_| Halt::Fault("jit-iteration-handle-overflow"))?;
        self.iterations.push(Some(state));
        Ok(index)
    }

    pub(crate) fn run_iteration_next(
        &mut self,
        data: &IterationNextData,
        handle: i64,
    ) -> Result<i64, Halt> {
        let Self {
            iterations,
            values,
            exec,
            ..
        } = self;
        let index = iteration_index(iterations, handle)?;
        let state = iterations[index]
            .as_mut()
            .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?;
        match state.next(exec).map_err(iteration_halt)? {
            Flow::Exhausted => Ok(-1),
            Flow::Visit { element, .. } => {
                if data.element_boolean {
                    match element {
                        Value::Boolean(value) => Ok(i64::from(value)),
                        _ => Err(Halt::Fault("jit-iteration-boolean-element")),
                    }
                } else if data.element_integer {
                    match element {
                        Value::Integer(_) => store(values, exec, &element),
                        _ => Err(Halt::Fault("jit-iteration-integer-element")),
                    }
                } else {
                    store(values, exec, &element)
                }
            }
        }
    }

    pub(crate) fn run_iteration_accumulator(
        &mut self,
        data: &IterationAccumulatorData,
        handle: i64,
    ) -> Result<i64, Halt> {
        let Self {
            iterations,
            values,
            exec,
            ..
        } = self;
        let index = iteration_index(iterations, handle)?;
        let accumulator = iterations[index]
            .as_ref()
            .and_then(Iteration::accumulator)
            .ok_or(Halt::Fault("jit-fold-accumulator-is-present"))?;
        if data.boolean {
            match accumulator {
                Value::Boolean(value) => Ok(i64::from(*value)),
                _ => Err(Halt::Fault("jit-fold-boolean-accumulator")),
            }
        } else if data.integer {
            match accumulator {
                Value::Integer(value) => analysis()
                    .to_i64(value)
                    .ok_or(Halt::Fault("jit-fold-integer-accumulator-fits-register")),
                _ => Err(Halt::Fault("jit-fold-integer-accumulator")),
            }
        } else {
            store(values, exec, accumulator)
        }
    }

    pub(crate) fn run_iteration_absorb(
        &mut self,
        data: &IterationAbsorbData<'_>,
        operands: [Repr; 2],
        handle: i64,
        result_word: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let Self {
            iterations,
            values,
            exec,
            losses,
            ..
        } = self;
        let index = iteration_index(iterations, handle)?;
        let result = scalar_operand(
            operands,
            values,
            (result_word, 1),
            (data.result_boolean, data.result_integer),
        )?
        .into_owned(exec)?;
        let spec = Spec::new(data.shape, data.value_type);
        let mut decimal_loss = None;
        let absorbed = iterations[index]
            .as_mut()
            .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?
            .absorb(&spec, result, |total, summand| {
                if matches!(data.shape, IterationShape::Query(Visit::Sum)) {
                    let Some(sum) = fsl_eval::value::collections::sum_exact(
                        data.value_type,
                        total,
                        summand,
                        exec,
                    ) else {
                        return Err(Halt::Fault("jit-query-sum-type-is-exact"));
                    };
                    match sum {
                        Ok((value, loss)) => {
                            decimal_loss = loss;
                            Ok(value)
                        }
                        Err(
                            fsl_eval::value::collections::ValueCollectionHalt::SumSeedOutOfDomain,
                        ) => {
                            let site = data
                                .summand
                                .as_ref()
                                .ok_or(Halt::Fault("jit-sum-summand-is-located"))?;
                            Err(Halt::LocatedStop(
                                Stop::Semantic(SemanticStop::Undefined(Undefined::SumOutOfDomain)),
                                site.clone(),
                            ))
                        }
                        Err(error) => Err(iteration_halt(error)),
                    }
                } else {
                    Ok(summand)
                }
            })?;
        if matches!(absorbed, Absorbed::Exit { .. }) {
            iterations[index].take();
        }
        if let Some(loss) = decimal_loss {
            losses.push(LocatedLoss {
                location: location.clone(),
                loss: filament_semantic_value::loss::ValueLoss::Decimal(loss),
            });
        }
        Ok(0)
    }

    pub(crate) fn run_iteration_finish(
        &mut self,
        data: &IterationFinishData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let Self {
            iterations,
            values,
            exec,
            ..
        } = self;
        let index = iteration_index(iterations, handle)?;
        let state = iterations[index]
            .take()
            .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?;
        let spec = Spec::new(data.shape, data.value_type);
        let finished = state.finish(&spec, false, exec).map_err(iteration_halt)?;
        if data.result_boolean {
            match finished.value {
                Value::Boolean(value) => Ok(i64::from(value)),
                _ => Err(Halt::Fault("jit-iteration-boolean-result")),
            }
        } else if data.result_integer {
            match finished.value {
                Value::Integer(_) => store(values, exec, &finished.value),
                _ => Err(Halt::Fault("jit-iteration-integer-result")),
            }
        } else {
            store(values, exec, &finished.value)
        }
    }

    pub(crate) fn run_frame_start(&mut self, callee: &NodeKey) -> Result<i64, Halt> {
        let index = self.call_argument_occurrences.len();
        self.call_callees.push(callee.clone());
        self.call_argument_occurrences.push(Vec::new());
        self.call_slots.push(Vec::new());
        Ok(i64::try_from(index).unwrap_or(i64::MAX))
    }

    pub(crate) fn run_frame_argument(
        &mut self,
        record: &OperandRecord<FrameArgumentData>,
        frame_word: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let OperandRecord { data, meta } = record;
        let index = usize::try_from(frame_word).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
        let argument = scalar_operand(
            meta.operands,
            &self.values,
            (value_word, 1),
            (data.boolean, data.integer),
        )?;
        let slot = if data.target_boolean {
            match argument.get() {
                Value::Boolean(value) => i64::from(*value),
                _ => return Err(Halt::Fault("jit-call-boolean-argument-kind")),
            }
        } else if data.target_integer {
            match argument.get() {
                Value::Integer(value) => analysis()
                    .to_i64(value)
                    .ok_or(Halt::Fault("jit-call-integer-argument-fits"))?,
                _ => return Err(Halt::Fault("jit-call-integer-argument-kind")),
            }
        } else if matches!(meta.operands[1], Repr::Handle) {
            value_word
        } else {
            store(&mut self.values, self.exec, argument.get())?
        };
        let occurrences = if data.count_occurrence {
            argument
                .get()
                .occ(self.exec.bounds(), self.exec.builder())
                .map_err(Halt::Stop)?
                .to_u64()
        } else {
            Some(0)
        };
        self.call_argument_occurrences
            .get_mut(index)
            .ok_or(Halt::Fault("jit-call-frame-index"))?
            .push(occurrences);
        self.call_slots
            .get_mut(index)
            .ok_or(Halt::Fault("jit-call-frame-index"))?
            .push(slot);
        Ok(0)
    }

    pub(crate) fn run_frame_address(&mut self, frame_word: i64) -> Result<i64, Halt> {
        let index = usize::try_from(frame_word).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
        let slots = self
            .call_slots
            .get_mut(index)
            .ok_or(Halt::Fault("jit-call-frame-index"))?;
        Ok(i64::try_from(slots.as_mut_ptr() as usize)
            .map_err(|_| Halt::Fault("jit-call-frame-address"))?)
    }

    pub(crate) fn run_continuation_start(&mut self, count_word: i64) -> Result<i64, Halt> {
        let count = usize::try_from(count_word).map_err(|_| continuation_capacity())?;
        let slot_bytes = count
            .checked_mul(std::mem::size_of::<i64>())
            .ok_or_else(continuation_capacity)?;
        let record_bytes = std::mem::size_of::<ContinuationRecord>();
        let bytes = slot_bytes
            .checked_add(record_bytes)
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(continuation_capacity)?;
        let lease = self.exec.builder().reserve(bytes)?;
        let index = i64::try_from(self.continuations.len()).map_err(|_| continuation_capacity())?;
        let total = self
            .continuations
            .len()
            .checked_add(1)
            .and_then(|count| count.checked_mul(record_bytes))
            .ok_or_else(continuation_capacity)?;
        self.continuations
            .try_reserve(1)
            .map_err(|_| continuation_allocation(total))?;
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(count)
            .map_err(|_| continuation_allocation(slot_bytes))?;
        slots.resize(count, 0);
        self.continuations.push(ContinuationRecord {
            base_call_depth: self.call_frames.len(),
            slots,
            _lease: lease,
        });
        Ok(index)
    }

    pub(crate) fn run_continuation_store(
        &mut self,
        slot_index: usize,
        continuation_word: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(continuation_word)
            .map_err(|_| Halt::Fault("jit-continuation-index"))?;
        let slot = self
            .continuations
            .get_mut(index)
            .and_then(|record| record.slots.get_mut(slot_index))
            .ok_or(Halt::Fault("jit-continuation-slot-present"))?;
        *slot = value_word;
        Ok(0)
    }

    pub(crate) fn run_continuation_load(
        &mut self,
        slot_index: usize,
        continuation_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(continuation_word)
            .map_err(|_| Halt::Fault("jit-continuation-index"))?;
        self.continuations
            .get(index)
            .and_then(|record| record.slots.get(slot_index))
            .copied()
            .ok_or(Halt::Fault("jit-continuation-slot-present"))
    }

    /// Run `op` on the operands `a` and `b`.
    #[implements(
        "FR-560-AC-2",
        "FR-1056-AC-1",
        "FR-1056-AC-2",
        "FR-1056-AC-3",
        "NFR-130-AC-5"
    )]
    pub(crate) fn run(&mut self, op: &Op<'_>, a: i64, b: i64) -> Result<i64, Halt> {
        let Self {
            exec,
            types,
            graph,
            environment,
            values,
            builders,
            sequences,
            iterations,
            losses,
            ..
        } = self;
        let exec: &mut EvalContext<'_> = exec;
        let bounds: &Bounds = exec.bounds();
        let (types, graph, environment) = (*types, *graph, *environment);
        match &op.kind {
            ShimOp::Kernel(OpKind::CheckNative(NativeArithmetic { plan, unary })) => {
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
                completed(evaluate_native_integer_arithmetic(
                    admitted,
                    bounds,
                    exec.builder(),
                ))?;
                Ok(0)
            }
            ShimOp::Kernel(OpKind::Literal(value)) => store(values, exec, value),
            ShimOp::Kernel(OpKind::MaterializeInteger) => {
                let operand = integer_operand(op.operands, values, a, 0)?;
                store(values, exec, operand.get())
            }
            ShimOp::Kernel(OpKind::UnboxInteger) => match &*held(values, a)? {
                Value::Integer(integer) => analysis()
                    .to_i64(integer)
                    .ok_or(Halt::Fault("jit-bounded-integer-fits-register")),
                _ => Err(Halt::Fault("jit-unboxed-value-is-integer")),
            },
            ShimOp::Kernel(OpKind::PopulationObjects {
                population,
                value_type,
            }) => {
                let environment =
                    environment.ok_or(Halt::Fault("jit-population-environment-is-present"))?;
                let members = environment
                    .population_members(&PopulationKey::from_declaration(population))
                    .ok_or(Halt::Fault("jit-population-members-are-observed"))?;
                let elements = members.iter().cloned().map(Value::Reference).collect();
                let ValueType::Collection(result_type) = value_type else {
                    return Err(Halt::Fault("jit-population-objects-result-is-collection"));
                };
                let formed = completed(form(result_type, elements, bounds, exec.builder()))?;
                store(values, exec, &formed)
            }
            ShimOp::Kernel(OpKind::NamedAllInstances {
                population,
                members,
                kind,
                target,
                bound,
            }) => {
                let environment =
                    environment.ok_or(Halt::Fault("jit-population-environment-is-present"))?;
                let mut covered = false;
                for member in members.iter() {
                    if types.conforms(target, member, bounds, exec.builder())? {
                        covered = true;
                        break;
                    }
                }
                if !covered {
                    return Err(Halt::Fault(
                        "jit-all-instances-target-has-declared-coverage",
                    ));
                }
                let key = PopulationKey::from_declaration(population);
                if !environment.population_complete(&key) {
                    let listed = environment.population_completeness().contains_key(&key);
                    return Err(Halt::FamilyRefused(Box::new(NamedPopulationIncomplete {
                        population: key,
                        listed,
                    })));
                }
                let listed = environment
                    .population_members(&key)
                    .ok_or(Halt::Fault("jit-population-members-are-observed"))?;
                let mut selected = Vec::new();
                for reference in listed {
                    bounds.poll()?;
                    if types.conforms(reference.object_type(), target, bounds, exec.builder())? {
                        selected.push(Value::Reference(reference.clone()));
                    }
                }
                let result_type = filament_exact::CollectionType::new(
                    *kind,
                    ValueType::Reference((*target).clone()),
                    *bound,
                );
                let formed = completed(form(&result_type, selected, bounds, exec.builder()))?;
                store(values, exec, &formed)
            }
            ShimOp::Kernel(OpKind::BuildStart) => {
                let index = i64::try_from(builders.len())
                    .map_err(|_| Halt::Fault("jit-builder-handle-overflow"))?;
                builders.push(Vec::new());
                Ok(index)
            }
            ShimOp::Kernel(OpKind::BuildValue {
                boolean,
                integer: is_integer,
            }) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < builders.len())
                    .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
                let value = scalar_operand(op.operands, values, (b, 1), (*boolean, *is_integer))?
                    .into_owned(exec)?;
                builders[index].push(value);
                Ok(a)
            }
            ShimOp::Kernel(OpKind::BuildRecord { declaration, slots }) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < builders.len())
                    .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
                let arguments = std::mem::take(&mut builders[index]);
                let built = construct_record(types, declaration, slots, arguments, exec)?;
                store(values, exec, &built)
            }
            ShimOp::Kernel(OpKind::BuildTuple { declaration }) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < builders.len())
                    .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
                let arguments = std::mem::take(&mut builders[index]);
                let built = construct_tuple(types, declaration, arguments, exec)?;
                store(values, exec, &built)
            }
            ShimOp::Kernel(OpKind::BuildUnion {
                declaration,
                member,
            }) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < builders.len())
                    .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
                let arguments = std::mem::take(&mut builders[index]);
                let shape = types
                    .composite(declaration, bounds, exec.builder())?
                    .map(|value| value.shape());
                let binding = match shape {
                    Some(CompositeShape::Union(members)) => members
                        .get(*member)
                        .filter(|member| member.positions().len() == arguments.len())
                        .and_then(|member| member.member())
                        .cloned(),
                    _ => None,
                }
                .ok_or(Halt::Fault("jit-union-member-resolves"))?;
                let built = completed(UnionValue::construct_admitted(
                    binding,
                    arguments,
                    bounds,
                    exec.builder(),
                ))?;
                store(values, exec, &built)
            }
            ShimOp::Kernel(OpKind::BuildCollection { collection_type }) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < builders.len())
                    .ok_or(Halt::Fault("jit-builder-handle-is-valid"))?;
                let arguments = std::mem::take(&mut builders[index]);
                let formed = completed(form(collection_type, arguments, bounds, exec.builder()))?;
                store(values, exec, &formed)
            }
            ShimOp::Kernel(OpKind::UnionIsMember {
                declaration,
                member,
            }) => {
                let Value::Union(union) = &*held(values, a)? else {
                    return Err(Halt::Fault("jit-case-scrutinee-is-union"));
                };
                let (actual, _) = types
                    .union_member(declaration, union.variant(), bounds)?
                    .ok_or(Halt::Fault("jit-case-member-resolves"))?;
                Ok(i64::from(actual == *member))
            }
            ShimOp::Kernel(OpKind::UnionPayload {
                declaration,
                member,
                position,
                boolean,
                integer: is_integer,
            }) => {
                let Value::Union(union) = &*held(values, a)? else {
                    return Err(Halt::Fault("jit-case-scrutinee-is-union"));
                };
                let (actual, _) = types
                    .union_member(declaration, union.variant(), bounds)?
                    .ok_or(Halt::Fault("jit-case-member-resolves"))?;
                if actual != *member {
                    return Err(Halt::Fault("jit-case-arm-matches-scrutinee"));
                }
                let payload = union
                    .payload()
                    .get(*position)
                    .ok_or(Halt::Fault("jit-case-payload-position-present"))?;
                if *boolean {
                    match payload {
                        Value::Boolean(value) => Ok(i64::from(*value)),
                        _ => Err(Halt::Fault("jit-case-boolean-payload-kind")),
                    }
                } else if *is_integer {
                    match payload {
                        Value::Integer(value) => analysis()
                            .to_i64(value)
                            .ok_or(Halt::Fault("jit-case-bounded-integer-payload-fits")),
                        _ => Err(Halt::Fault("jit-case-integer-payload-kind")),
                    }
                } else {
                    store(values, exec, payload)
                }
            }
            ShimOp::Kernel(OpKind::SequenceBound) => {
                let operand = integer_operand(op.operands, values, a, 0)?;
                let integer = operand.integer()?;
                bounds.check(LimitKind::IntegerBits, integer.magnitude_bits())?;
                Ok(a)
            }
            ShimOp::Kernel(OpKind::SequenceStart) => {
                let low = integer_operand(op.operands, values, a, 0)?
                    .integer()?
                    .checked_copy(bounds, exec.builder())?;
                let high = integer_operand(op.operands, values, b, 1)?
                    .integer()?
                    .checked_copy(bounds, exec.builder())?;
                let index = i64::try_from(sequences.len())
                    .map_err(|_| Halt::Fault("jit-sequence-handle-overflow"))?;
                sequences.push(SequenceState {
                    next: low,
                    high,
                    results: Vec::new(),
                });
                Ok(index)
            }
            ShimOp::Kernel(OpKind::SequenceHasNext) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < sequences.len())
                    .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
                Ok(i64::from(sequences[index].next <= sequences[index].high))
            }
            ShimOp::Kernel(OpKind::SequenceAdvance) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < sequences.len())
                    .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
                let state = &mut sequences[index];
                let needed = u64::try_from(state.results.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(1);
                bounds.check(LimitKind::ValueOccurrences, needed)?;
                let current = state.next.checked_copy(bounds, exec.builder())?;
                state.next = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Add(&state.next, &Integer::one()),
                    None,
                    bounds,
                    exec.builder(),
                ))?;
                store(values, exec, &Value::Integer(current))
            }
            ShimOp::Kernel(OpKind::SequencePush {
                boolean,
                integer: is_integer,
            }) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < sequences.len())
                    .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
                let value = scalar_operand(op.operands, values, (b, 1), (*boolean, *is_integer))?
                    .into_owned(exec)?;
                sequences[index].results.push(value);
                Ok(a)
            }
            ShimOp::Kernel(OpKind::SequenceFinish { collection_type }) => {
                let index = usize::try_from(a)
                    .ok()
                    .filter(|index| *index < sequences.len())
                    .ok_or(Halt::Fault("jit-sequence-handle-is-valid"))?;
                let state = sequences.swap_remove(index);
                let formed =
                    completed(form(collection_type, state.results, bounds, exec.builder()))?;
                store(values, exec, &formed)
            }
            ShimOp::Kernel(OpKind::Arithmetic(operator)) => {
                let left = integer_operand(op.operands, values, a, 0)?;
                let right = integer_operand(op.operands, values, b, 1)?;
                let (left, right) = (left.integer()?, right.integer()?);
                #[cfg(feature = "test-support")]
                INTEGER_ARITHMETIC_CALLS.with(|calls| {
                    calls
                        .borrow_mut()
                        .push((*operator, spelled(left), spelled(right)));
                });
                let operation = match operator {
                    Arithmetic::Add => IntegerArithmetic::Add(left, right),
                    Arithmetic::Subtract => IntegerArithmetic::Subtract(left, right),
                    Arithmetic::Multiply => IntegerArithmetic::Multiply(left, right),
                };
                let result = completed(evaluate_integer_arithmetic(
                    operation,
                    None,
                    bounds,
                    exec.builder(),
                ))?;
                store(values, exec, &Value::Integer(result))
            }
            ShimOp::Kernel(OpKind::Rational { operator, domain }) => {
                let (left, right) = (held(values, a)?, held(values, b)?);
                let (left, right) = (rational(&left)?, rational(&right)?);
                let operation = match operator {
                    ArithmeticOperator::Add => RationalArithmetic::Add(left, right),
                    ArithmeticOperator::Subtract => RationalArithmetic::Subtract(left, right),
                    ArithmeticOperator::Multiply => RationalArithmetic::Multiply(left, right),
                    ArithmeticOperator::Divide => RationalArithmetic::Divide(left, right),
                };
                let result = completed(evaluate_rational_arithmetic(
                    operation,
                    Some(domain),
                    bounds,
                    exec.builder(),
                ))?;
                store(values, exec, &Value::Rational(result))
            }
            ShimOp::Kernel(OpKind::RationalNegate(domain)) => {
                let operand = held(values, a)?;
                let result = completed(evaluate_rational_arithmetic(
                    RationalArithmetic::Negate(rational(&operand)?),
                    Some(domain),
                    bounds,
                    exec.builder(),
                ))?;
                store(values, exec, &Value::Rational(result))
            }
            ShimOp::Kernel(OpKind::Decimal { operator, target }) => {
                let (left, right) = (held(values, a)?, held(values, b)?);
                let (left, right) = (decimal(&left)?, decimal(&right)?);
                let operation = match operator {
                    ArithmeticOperator::Add => DecimalOperation::Add(left, right),
                    ArithmeticOperator::Subtract => DecimalOperation::Subtract(left, right),
                    ArithmeticOperator::Multiply => DecimalOperation::Multiply(left, right),
                    ArithmeticOperator::Divide => DecimalOperation::Divide(left, right),
                };
                let result = decimal_value(
                    evaluate_decimal(operation, target, bounds, exec.builder()),
                    exec,
                    losses,
                    &op.location,
                )?;
                store(values, exec, &result)
            }
            ShimOp::Kernel(OpKind::DecimalNegate(target)) => {
                let operand = held(values, a)?;
                let result = decimal_value(
                    evaluate_decimal(
                        DecimalOperation::Negate(decimal(&operand)?),
                        target,
                        bounds,
                        exec.builder(),
                    ),
                    exec,
                    losses,
                    &op.location,
                )?;
                store(values, exec, &result)
            }
            ShimOp::Kernel(OpKind::ConvertDecimal { target }) => {
                let source = held(values, a)?;
                let result = match &*source {
                    Value::Decimal(source) => decimal_value(
                        evaluate_decimal(
                            DecimalOperation::Round(source),
                            target,
                            bounds,
                            exec.builder(),
                        ),
                        exec,
                        losses,
                        &op.location,
                    )?,
                    Value::Rational(source) => {
                        let numerator = decimal_of(source.numerator(), exec)?;
                        let denominator = decimal_of(source.denominator(), exec)?;
                        decimal_value(
                            evaluate_decimal(
                                DecimalOperation::Divide(&numerator, &denominator),
                                target,
                                bounds,
                                exec.builder(),
                            ),
                            exec,
                            losses,
                            &op.location,
                        )?
                    }
                    _ => return Err(Halt::Fault("jit-convert-decimal-source-is-covered")),
                };
                store(values, exec, &result)
            }
            ShimOp::Kernel(OpKind::ConvertText { target }) => {
                let source = match op.operands[0] {
                    Repr::Register => Operand::Built(Value::Integer(Integer::from(a))),
                    Repr::Handle => Operand::Held(held(values, a)?),
                };
                let (converted, loss) =
                    fsl_eval::value::convert_text_value(types, target, source.get(), exec)?;
                if let Some(loss) = loss {
                    losses.push(LocatedLoss {
                        location: op.location.clone(),
                        loss,
                    });
                }
                if let Value::Boolean(value) = converted {
                    Ok(i64::from(value))
                } else {
                    store(values, exec, &converted)
                }
            }
            ShimOp::Kernel(OpKind::ConvertScalar {
                operand,
                source_type,
                target_type,
                source_boolean,
                source_integer,
                integer_result,
            }) => {
                let source = scalar_operand(
                    op.operands,
                    values,
                    (a, 0),
                    (*source_boolean, *source_integer),
                )?;
                let converted = convert_exact_scalar(
                    types,
                    operand,
                    source.get(),
                    source_type,
                    target_type,
                    &UnitScope::new(types.units()),
                    exec,
                )
                .map_err(|error| match error {
                    ScalarConversionStop::Kernel(stop) => Halt::Stop(stop),
                    ScalarConversionStop::Nonintegral(cause) => {
                        Halt::FamilyRefused(Box::new(cause))
                    }
                })?;
                if *integer_result && !matches!(converted.as_value(), Value::Integer(_)) {
                    return Err(Halt::Fault("jit-convert-scalar-integer-result-is-integer"));
                }
                store(values, exec, converted.as_value())
            }
            ShimOp::Kernel(OpKind::Reaches(edge)) => {
                let source_value = held(values, a)?;
                let Value::Reference(source) = &*source_value else {
                    return Err(Halt::Fault("jit-reaches-source-is-reference"));
                };
                let target_value = held(values, b)?;
                let Value::Reference(target) = &*target_value else {
                    return Err(Halt::Fault("jit-reaches-target-is-reference"));
                };
                let environment =
                    environment.ok_or(Halt::Fault("jit-reaches-object-environment-is-present"))?;
                reaches(environment, types, bounds, source, target, edge).map(i64::from)
            }
            ShimOp::Kernel(OpKind::IterationStart {
                shape,
                value_type,
                reduce,
                has_identity,
                identity_boolean,
                identity_integer,
            }) => {
                let source = held(values, a)?;
                let Value::Collection(source) = &*source else {
                    return Err(Halt::Fault("jit-iteration-source-is-collection"));
                };
                let spec = Spec::new(*shape, value_type);
                let identity = if *has_identity {
                    Some(
                        scalar_operand(
                            op.operands,
                            values,
                            (b, 1),
                            (*identity_boolean, *identity_integer),
                        )?
                        .into_owned(exec)?,
                    )
                } else {
                    None
                };
                let state = Iteration::start(&spec, source.clone(), identity, *reduce, exec)
                    .map_err(iteration_halt)?;
                let index = i64::try_from(iterations.len())
                    .map_err(|_| Halt::Fault("jit-iteration-handle-overflow"))?;
                iterations.push(Some(state));
                Ok(index)
            }
            ShimOp::Kernel(OpKind::IterationNext {
                element_boolean,
                element_integer,
            }) => {
                let index = iteration_index(iterations, a)?;
                let state = iterations[index]
                    .as_mut()
                    .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?;
                match state.next(exec).map_err(iteration_halt)? {
                    Flow::Exhausted => Ok(-1),
                    Flow::Visit { element, .. } => {
                        if *element_boolean {
                            match element {
                                Value::Boolean(value) => Ok(i64::from(value)),
                                _ => Err(Halt::Fault("jit-iteration-boolean-element")),
                            }
                        } else if *element_integer {
                            match element {
                                Value::Integer(_) => store(values, exec, &element),
                                _ => Err(Halt::Fault("jit-iteration-integer-element")),
                            }
                        } else {
                            store(values, exec, &element)
                        }
                    }
                }
            }
            ShimOp::Kernel(OpKind::IterationAccumulator {
                boolean,
                integer: is_integer,
            }) => {
                let index = iteration_index(iterations, a)?;
                let accumulator = iterations[index]
                    .as_ref()
                    .and_then(Iteration::accumulator)
                    .ok_or(Halt::Fault("jit-fold-accumulator-is-present"))?;
                if *boolean {
                    match accumulator {
                        Value::Boolean(value) => Ok(i64::from(*value)),
                        _ => Err(Halt::Fault("jit-fold-boolean-accumulator")),
                    }
                } else if *is_integer {
                    match accumulator {
                        Value::Integer(value) => analysis()
                            .to_i64(value)
                            .ok_or(Halt::Fault("jit-fold-integer-accumulator-fits-register")),
                        _ => Err(Halt::Fault("jit-fold-integer-accumulator")),
                    }
                } else {
                    store(values, exec, accumulator)
                }
            }
            ShimOp::Kernel(OpKind::IterationAbsorb {
                shape,
                value_type,
                summand: summand_site,
                result_boolean,
                result_integer,
            }) => {
                let index = iteration_index(iterations, a)?;
                let result = scalar_operand(
                    op.operands,
                    values,
                    (b, 1),
                    (*result_boolean, *result_integer),
                )?
                .into_owned(exec)?;
                let spec = Spec::new(*shape, value_type);
                let mut decimal_loss = None;
                let absorbed = iterations[index]
                    .as_mut()
                    .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?
                    .absorb(&spec, result, |total, summand| {
                    if matches!(shape, IterationShape::Query(Visit::Sum)) {
                        let Some(sum) = fsl_eval::value::collections::sum_exact(
                            value_type, total, summand, exec,
                        ) else {
                            return Err(Halt::Fault("jit-query-sum-type-is-exact"));
                        };
                        match sum {
                            Ok((value, loss)) => {
                                decimal_loss = loss;
                                Ok(value)
                            }
                            Err(fsl_eval::value::collections::ValueCollectionHalt::SumSeedOutOfDomain) => {
                                let location = summand_site
                                    .as_ref()
                                    .ok_or(Halt::Fault("jit-sum-summand-is-located"))?;
                                Err(Halt::LocatedStop(
                                    Stop::Semantic(SemanticStop::Undefined(Undefined::SumOutOfDomain)),
                                    location.clone(),
                                ))
                            }
                            Err(error) => Err(iteration_halt(error)),
                        }
                    } else {
                        Ok(summand)
                    }
                    })?;
                if matches!(absorbed, Absorbed::Exit { .. }) {
                    iterations[index].take();
                }
                if let Some(loss) = decimal_loss {
                    losses.push(LocatedLoss {
                        location: op.location.clone(),
                        loss: filament_semantic_value::loss::ValueLoss::Decimal(loss),
                    });
                }
                Ok(0)
            }
            ShimOp::Kernel(OpKind::IterationFinish {
                shape,
                value_type,
                result_boolean,
                result_integer,
            }) => {
                let index = iteration_index(iterations, a)?;
                let state = iterations[index]
                    .take()
                    .ok_or(Halt::Fault("jit-iteration-handle-is-live"))?;
                let spec = Spec::new(*shape, value_type);
                let finished = state.finish(&spec, false, exec).map_err(iteration_halt)?;
                if *result_boolean {
                    match finished.value {
                        Value::Boolean(value) => Ok(i64::from(value)),
                        _ => Err(Halt::Fault("jit-iteration-boolean-result")),
                    }
                } else if *result_integer {
                    match finished.value {
                        Value::Integer(_) => store(values, exec, &finished.value),
                        _ => Err(Halt::Fault("jit-iteration-integer-result")),
                    }
                } else {
                    store(values, exec, &finished.value)
                }
            }
            ShimOp::Kernel(OpKind::Field {
                field,
                optional,
                value_type,
            }) => {
                let record = held(values, a)?.checked_copy(bounds, exec.builder())?;
                let read = fsl_eval::value::composite::read_field(
                    types,
                    record,
                    field,
                    |declaration, field| {
                        graph
                            .scope()
                            .record_slot(&declaration, field, bounds, exec.builder())
                    },
                    *optional,
                    value_type,
                    exec,
                )?;
                match read.value {
                    Value::Boolean(value) => Ok(i64::from(value)),
                    value => store(values, exec, &value),
                }
            }
            ShimOp::Kernel(OpKind::Contains {
                item_boolean,
                item_integer,
            }) => {
                let item =
                    scalar_operand(op.operands, values, (b, 1), (*item_boolean, *item_integer))?;
                let collection = held(values, a)?;
                let Value::Collection(collection) = &*collection else {
                    return Err(Halt::Fault("jit-contains-collection-is-covered"));
                };
                let result = fsl_eval::value::collections::contains(item.get(), collection, exec)?;
                match result {
                    Value::Boolean(found) => Ok(i64::from(found)),
                    _ => Err(Halt::Fault("jit-contains-result-is-boolean")),
                }
            }
            ShimOp::Kernel(OpKind::TupleProject {
                declaration,
                position,
            }) => {
                let tuple = held(values, a)?;
                let Value::Composite(tuple) = &*tuple else {
                    return Err(Halt::Fault("jit-tuple-project-composite-is-covered"));
                };
                if tuple.declaration() != declaration {
                    return Err(Halt::Fault("jit-tuple-project-declaration-is-covered"));
                }
                let Some(FieldValue::Present(value)) = tuple.slots().get(*position) else {
                    return Err(Halt::Fault("jit-tuple-project-position-is-covered"));
                };
                match value {
                    Value::Boolean(value) => Ok(i64::from(*value)),
                    value => store(values, exec, value),
                }
            }
            ShimOp::Kernel(OpKind::Index) => {
                let position = integer_operand(op.operands, values, b, 1)?;
                let collection = held(values, a)?;
                let Value::Collection(collection) = &*collection else {
                    return Err(Halt::Fault("jit-index-collection-is-covered"));
                };
                let Some(position) = position
                    .integer()?
                    .to_u64()
                    .and_then(|position| usize::try_from(position).ok())
                else {
                    return Err(Halt::Stop(Stop::Semantic(SemanticStop::Undefined(
                        Undefined::NoElement,
                    ))));
                };
                let Some(value) = collection.elements().get(position) else {
                    return Err(Halt::Stop(Stop::Semantic(SemanticStop::Undefined(
                        Undefined::NoElement,
                    ))));
                };
                match value {
                    Value::Boolean(value) => Ok(i64::from(*value)),
                    value => store(values, exec, value),
                }
            }
            ShimOp::Kernel(OpKind::DropFirst) => {
                let collection = held(values, a)?;
                let Value::Collection(collection) = &*collection else {
                    return Err(Halt::Fault("jit-drop-first-collection-is-covered"));
                };
                let result = filament_eval::collection::drop_first(collection, exec.exec_mut())
                    .map_err(|_| Halt::Fault("jit-drop-first-valid-collection"))?;
                store(values, exec, &completed(result)?)
            }
            ShimOp::Kernel(OpKind::RemoveOne {
                item_boolean,
                item_integer,
            }) => {
                let item =
                    scalar_operand(op.operands, values, (b, 1), (*item_boolean, *item_integer))?;
                let collection = held(values, a)?;
                let Value::Collection(collection) = &*collection else {
                    return Err(Halt::Fault("jit-remove-one-collection-is-covered"));
                };
                let result = filament_eval::collection::remove_one(
                    collection,
                    item.get(),
                    types,
                    exec.exec_mut(),
                )
                .map_err(|_| Halt::Fault("jit-remove-one-valid-collection"))?;
                match result {
                    filament_eval::collection::RemovalOutcome::Kernel(outcome) => {
                        store(values, exec, &completed(outcome)?)
                    }
                    filament_eval::collection::RemovalOutcome::Incomplete(cause) => {
                        Err(Halt::FamilyIncomplete(Box::new(cause)))
                    }
                }
            }
            ShimOp::Kernel(OpKind::Flatten { result_type }) => {
                let outer = held(values, a)?;
                let Value::Collection(outer) = &*outer else {
                    return Err(Halt::Fault("jit-flatten-collection-is-covered"));
                };
                let result = fsl_eval::value::collections::flatten(result_type, outer, exec)
                    .map_err(|halt| match halt {
                        fsl_eval::value::collections::ValueCollectionHalt::Stop(stop) => {
                            Halt::Stop(stop)
                        }
                        _ => Halt::Fault("jit-flatten-valid-collection"),
                    })?;
                store(values, exec, &result)
            }
            ShimOp::Kernel(OpKind::ConvertCollection { target }) => {
                let source = held(values, a)?;
                let Value::Collection(source) = &*source else {
                    return Err(Halt::Fault("jit-convert-collection-source-is-covered"));
                };
                let (result, _) =
                    fsl_eval::value::collections::convert(target, source, false, exec)?;
                store(values, exec, &result)
            }
            ShimOp::Kernel(OpKind::Size) => {
                let operand = held(values, a)?;
                let size = match &*operand {
                    Value::Text(text) => {
                        Value::Integer(Integer::from(text.text_type().profile().length(
                            text.retained(),
                            bounds,
                            exec.builder(),
                        )?))
                    }
                    Value::Collection(collection) => {
                        fsl_eval::value::collections::size(collection, exec)?
                    }
                    _ => return Err(Halt::Fault("jit-size-operand-is-covered")),
                };
                store(values, exec, &size)
            }
            ShimOp::Kernel(OpKind::Negate) => {
                let operand = integer_operand(op.operands, values, a, 0)?;
                let result = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Negate(operand.integer()?),
                    None,
                    bounds,
                    exec.builder(),
                ))?;
                store(values, exec, &Value::Integer(result))
            }
            ShimOp::Kernel(OpKind::Divide {
                operator,
                selection,
            }) => {
                let left = integer_operand(op.operands, values, a, 0)?;
                let right = integer_operand(op.operands, values, b, 1)?;
                let outcome = divide(
                    *operator,
                    selection.as_ref(),
                    left.integer()?,
                    right.integer()?,
                    exec,
                )
                .ok_or(Halt::Fault("jit-division-selection-missing"))?;
                store(values, exec, &Value::Integer(completed(outcome)?))
            }
            ShimOp::Kernel(OpKind::ExactDivide(domain)) => {
                let left = integer_operand(op.operands, values, a, 0)?;
                let right = integer_operand(op.operands, values, b, 1)?;
                let left =
                    Rational::from_parts(left.integer()?, &Integer::one(), bounds, exec.builder())?;
                let right = Rational::from_parts(
                    right.integer()?,
                    &Integer::one(),
                    bounds,
                    exec.builder(),
                )?;
                let result = completed(evaluate_rational_arithmetic(
                    RationalArithmetic::Divide(&left, &right),
                    Some(domain),
                    bounds,
                    exec.builder(),
                ))?;
                store(values, exec, &Value::Rational(result))
            }
            ShimOp::Kernel(OpKind::Order { operator, kind }) => {
                let storage = exec.builder();
                let outcome = match kind {
                    OrderedKind::Integers => {
                        let left = integer_operand(op.operands, values, a, 0)?;
                        let right = integer_operand(op.operands, values, b, 1)?;
                        order_numbers(
                            *operator,
                            OrderedOperands::Integers(left.integer()?, right.integer()?),
                            bounds,
                            storage,
                        )
                    }
                    OrderedKind::Rationals => {
                        let (left, right) = (held(values, a)?, held(values, b)?);
                        order_numbers(
                            *operator,
                            OrderedOperands::Rationals(rational(&left)?, rational(&right)?),
                            bounds,
                            storage,
                        )
                    }
                    OrderedKind::Decimals => {
                        let (left, right) = (held(values, a)?, held(values, b)?);
                        order_numbers(
                            *operator,
                            OrderedOperands::Decimals(decimal(&left)?, decimal(&right)?),
                            bounds,
                            storage,
                        )
                    }
                    OrderedKind::Texts => {
                        let (left, right) = (held(values, a)?, held(values, b)?);
                        let Value::Text(left) = &*left else {
                            return Err(Halt::Fault("jit-left-text-handle-is-valid"));
                        };
                        let Value::Text(right) = &*right else {
                            return Err(Halt::Fault("jit-right-text-handle-is-valid"));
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
                        filament_exact::compare_text(operator, left, right, bounds, storage)
                            .map_err(|_| Halt::Fault("jit-text-order-types-are-compatible"))?
                    }
                    _ => return Err(Halt::Fault("jit-order-kind-is-supported")),
                };
                Ok(i64::from(completed(outcome)?))
            }
            ShimOp::Kernel(OpKind::Equality {
                checked,
                left_boolean,
                left_integer,
                right_boolean,
                right_integer,
            }) => {
                let left =
                    scalar_operand(op.operands, values, (a, 0), (*left_boolean, *left_integer))
                        .map_err(|_| Halt::Fault("jit-left-equality-handle-is-valid"))?;
                let right = scalar_operand(
                    op.operands,
                    values,
                    (b, 1),
                    (*right_boolean, *right_integer),
                )
                .map_err(|_| Halt::Fault("jit-right-equality-handle-is-valid"))?;
                let holds = completed(checked.evaluate(
                    types,
                    left.get(),
                    right.get(),
                    bounds,
                    exec.builder(),
                ))?;
                Ok(i64::from(holds))
            }
            ShimOp::Kernel(OpKind::Not) => {
                let result = completed(evaluate_boolean(BooleanConnective::Not(a != 0), bounds))?;
                Ok(i64::from(result))
            }
            ShimOp::Kernel(OpKind::Connective(connective)) => {
                let (left, right) = (a != 0, b != 0);
                let decided = match connective {
                    Connective::And => BooleanConnective::And(left, right),
                    Connective::Or => BooleanConnective::Or(left, right),
                    Connective::Implies => BooleanConnective::Implies(left, right),
                };
                Ok(i64::from(completed(evaluate_boolean(decided, bounds))?))
            }
            ShimOp::Kernel(OpKind::Coerce(target)) => {
                let operand = integer_operand(op.operands, values, a, 0)?;
                let contained = target
                    .try_contains_bounded(
                        operand.integer()?,
                        bounds.limits().integer_bits,
                        bounds.cancel(),
                    )
                    .map_err(membership_stop)?;
                if contained {
                    store(values, exec, operand.get())
                } else {
                    let storage = exec.builder();
                    Err(Halt::Stop(Stop::Semantic(SemanticStop::Refused(
                        Refusal::IntegerOutOfDomain {
                            target: StorageBox::admitted(
                                target.checked_copy(bounds, storage)?,
                                bounds,
                                storage,
                            )?,
                        },
                    ))))
                }
            }
            ShimOp::Frame(_) => Err(Halt::Fault("jit-frame-operation-has-typed-shim")),
        }
    }

    #[implements("FR-1056-AC-3")]
    pub(crate) fn leave_frame(&mut self, frame: i64) -> Result<i64, Halt> {
        let index = usize::try_from(frame).map_err(|_| Halt::Fault("jit-call-frame-index"))?;
        let opened = self.leave_innermost()?;
        if opened != index {
            return Err(Halt::Fault("jit-call-frame-stack-matches"));
        }
        Ok(0)
    }

    /// Release the latest continuation and the activations it owns.
    #[implements("FR-1056-AC-3")]
    pub(crate) fn release_continuation(&mut self, index: i64) -> Result<i64, Halt> {
        let index = usize::try_from(index).map_err(|_| Halt::Fault("jit-continuation-index"))?;
        if self.continuations.len().checked_sub(1) != Some(index) {
            return Err(Halt::Fault("jit-continuation-is-innermost"));
        }
        let base_call_depth = self.continuations[index].base_call_depth;
        if base_call_depth > self.call_frames.len() {
            return Err(Halt::Fault("jit-continuation-call-depth-is-valid"));
        }
        while self.call_frames.len() > base_call_depth {
            self.leave_innermost()?;
        }
        self.continuations.pop();
        Ok(0)
    }
}

#[cfg(test)]
mod backend_conformance {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-294-AC-8", "NFR-130-AC-5")]
    #[test]
    fn oversized_frame_counts_are_not_truncated_into_an_admission() {
        for (live, next) in [(0, None), (u64::MAX, Some(1))] {
            let stopped = admit_live_frame(live, next, u64::MAX)
                .expect_err("the exact count exceeds the bound");
            assert_eq!(
                stopped,
                Stop::ValueLimit {
                    limit: LimitKind::LiveOccurrences,
                    bound: u64::MAX,
                    needed: Needed::Unrepresentable,
                }
            );
        }
        assert_eq!(
            admit_live_frame(3, Some(5), 7),
            Err(Stop::ValueLimit {
                limit: LimitKind::LiveOccurrences,
                bound: 7,
                needed: Needed::Exact(8),
            })
        );
        assert_eq!(admit_live_frame(3, Some(4), 7), Ok(7));
    }
}
