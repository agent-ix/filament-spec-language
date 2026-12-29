// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-561, FR-562: the kernel operation behind each shim.
//!
//! Every operation runs under the execution's [`EvalContext`]: its [`Bounds`] and
//! builder budget decide value-limit refusals exactly as they do for the
//! interpreter, and its one step counter counts the shim call that reached
//! the operation (see [`Executor::dispatch`]).

use std::collections::{BTreeSet, VecDeque};

use filament_checked::node::Visit;
use filament_eval::{FamilyResult, FrameRecord, ReferenceUnresolved, StopRecord};
use filament_exact::{
    evaluate_boolean, evaluate_decimal, evaluate_integer_arithmetic,
    evaluate_native_integer_arithmetic, evaluate_rational_arithmetic, form, order_numbers,
    BooleanConnective, BoundViolation, Bounds, CardinalityBound, CollectionKind, CollectionType,
    Decimal, DecimalOperation, DecimalResult, DecimalType, DivisionMember, FieldValue, Integer,
    IntegerArithmetic, IntegerDomain, LimitKind, NativeInteger, NativeIntegerOperands, Needed,
    NodeKey, ObjectReference, OrderedOperands, Outcome, PhysicalStop, Presence, Rational,
    RationalArithmetic, RationalDomain, Refusal, SemanticStop, Stop, StorageBox, StorageLease,
    Undefined, UnionValue, Value, ValueType,
};
use filament_semantic_value::catalog::{CatalogCoded, UndefinedCoded};
use filament_semantic_value::declaration::{CompositeShape, FieldRef, TypeEnvironment};
use filament_semantic_value::incomplete::UnavailableObservation;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::loss::LocatedLoss;
use filament_semantic_value::quantity::UnitScope;
use filament_semantic_value::relationship_extent::Resolution;
use fsl_eval::context::EvalContext;
use fsl_eval::value::{
    admitted_attribute_slot, convert_exact_scalar, AdmittedAttributeSlotError,
    NamedPopulationIncomplete, NavigationRefusal, ScalarConversionStop,
};
use fsl_semantics::check::SourceCheckedGraph;

use crate::analysis::analysis;
use crate::executor_data::{
    AttributeData, BuildCollectionData, BuildRecordData, BuildTupleData, BuildUnionData,
    BuildValueData, CoerceData, ContainsData, ConvertCollectionData, ConvertDecimalData,
    ConvertScalarData, ConvertTextData, DivideOperationData, EqualityOperationData, FieldData,
    FlattenData, FrameArgumentData, IterationAbsorbData, IterationAccumulatorData,
    IterationFinishData, IterationNextData, IterationStartData, NamedAllInstancesData,
    NavigateData, OperandMeta, OperandRecord, OptionSomeData, PopulationObjectsData, ReachesData,
    RemoveOneData, SequencePushData, TupleProjectData, UnionMemberData, UnionPayloadData,
};
use crate::executor_report::ExecutorObserver;
use crate::{NativeArithmetic, Repr};
use filament_checked::node::{Arithmetic, OrderedKind, RecordField};
use fsl_eval::value::collections::{Absorbed, Flow, Iteration, Shape as IterationShape, Spec};
use fsl_eval::value::composite::{
    construct_record, construct_tuple, record_slot_by_name, CompositeFault, CompositeHalt,
};
use fsl_package_read::BareWorld;
use fsl_semantics::model::key::PopulationKey;

/// Select a named population's members that conform to `target` in canonical
/// population order. Callers must admit population closure and coverage first.
///
/// This serial selection is shared by the JIT and portable executor paths so
/// polling and conformance failures retain the same order.
#[implements("FR-1077-AC-1", "FR-1077-AC-3")]
pub fn select_named_population_members(
    members: &[ObjectReference],
    target: &filament_exact::EffectiveId,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<Value>, Stop> {
    let mut selected = Vec::new();
    for reference in members {
        bounds.poll()?;
        if types.conforms(reference.object_type(), target, bounds, storage)? {
            selected.push(Value::Reference(reference.clone()));
        }
    }
    Ok(selected)
}
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

/// An invariant violation in the shared FSL executor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExecutorInvariant {
    /// The exact-value handle could not be represented as a signed word.
    ValueHandleOverflow,
    /// Releasing a frame would underflow the live occurrence count.
    LiveOccurrencesUnderflow,
    /// A call-frame index did not identify a prepared frame.
    CallFrameIndex,
}

impl ExecutorInvariant {
    /// The stable diagnostic code for this invariant.
    #[must_use]
    pub const fn invariant(self) -> &'static str {
        match self {
            Self::ValueHandleOverflow => "executor-value-handle-overflow",
            Self::LiveOccurrencesUnderflow => "executor-live-occurrences-do-not-underflow",
            Self::CallFrameIndex => "executor-call-frame-index",
        }
    }
}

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
pub enum Halt {
    /// The kernel's own stop, passed up unchanged with the node's location.
    Stop(Stop),
    /// A malformed spelling adjudicated by the reached checked operation.
    MalformedNumber(Stop, &'static str),
    /// A typed kernel stop at a child of this operation.
    LocatedStop(Stop, ExpressionLocation),
    /// A refusal from an evaluation family.
    FamilyRefused(Box<dyn CatalogCoded>),
    /// An undefined result from an evaluation family.
    FamilyUndefined(Box<dyn UndefinedCoded>),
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

/// The kernel call for the quotient member of an admitted integer division.
#[implements("FR-562-AC-2", "FR-562-AC-3", "FR-562-AC-4")]
fn divide_quotient(
    selection: Option<&filament_checked::integer_division::AdmittedIntegerDivision>,
    dividend: &Integer,
    divisor: &Integer,
    exec: &EvalContext<'_>,
) -> Option<Outcome<Integer>> {
    Some(fsl_semantics::value::divide(
        selection?,
        DivisionMember::Quotient,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        exec.bounds(),
        exec.builder(),
    ))
}

/// The kernel call for the remainder member of an admitted integer division.
#[implements("FR-562-AC-2", "FR-562-AC-3", "FR-562-AC-4")]
fn divide_remainder(
    selection: Option<&filament_checked::integer_division::AdmittedIntegerDivision>,
    dividend: &Integer,
    divisor: &Integer,
    exec: &EvalContext<'_>,
) -> Option<Outcome<Integer>> {
    Some(fsl_semantics::value::divide(
        selection?,
        DivisionMember::Remainder,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        exec.bounds(),
        exec.builder(),
    ))
}

/// The kernel call for mathematical modulo.
#[implements("FR-562-AC-2", "FR-562-AC-3", "FR-562-AC-4")]
fn modulo(dividend: &Integer, divisor: &Integer, exec: &EvalContext<'_>) -> Outcome<Integer> {
    filament_exact::modulo(
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        exec.bounds(),
        exec.builder(),
    )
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
            _ => Err(Halt::Fault("executor-integer-handle-is-valid")),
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
        .ok_or(Halt::Fault("executor-value-handle-is-valid"))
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
        _ => Err(Halt::Fault("executor-rational-handle-is-valid")),
    }
}

fn decimal(value: &Value) -> Result<&Decimal, Halt> {
    match value {
        Value::Decimal(value) => Ok(value),
        _ => Err(Halt::Fault("executor-decimal-handle-is-valid")),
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
        .map_err(|_| Halt::Fault(ExecutorInvariant::ValueHandleOverflow.invariant()))?;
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
        .map_err(|_| Halt::Fault(ExecutorInvariant::ValueHandleOverflow.invariant()))?;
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
        .ok_or(Halt::Fault("executor-iteration-handle-is-valid"))
}

fn single_navigation_target(
    mut elements: Vec<Value>,
    lower: u64,
    unique: bool,
) -> Result<Option<Value>, Halt> {
    let count = u64::try_from(elements.len()).unwrap_or(u64::MAX);
    let violation = if count < lower {
        Some(BoundViolation::BelowMinimum)
    } else if count > 1 {
        Some(BoundViolation::AboveMaximum)
    } else {
        None
    };
    if let Some(violation) = violation {
        let bound = CardinalityBound::new(lower, 1)
            .map_err(|_| Halt::Fault("executor-navigate-cardinality-bound-is-valid"))?;
        return Err(Halt::Stop(Stop::Semantic(SemanticStop::Refused(
            Refusal::CardinalityOutOfBound {
                violation,
                kind: if unique {
                    CollectionKind::Set
                } else {
                    CollectionKind::Bag
                },
                bound,
                count,
            },
        ))));
    }
    Ok(elements.pop())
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
            Halt::Fault("executor-only-cardinality-family-result-unimplemented")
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
        .ok_or(Halt::Fault(
            "executor-reaches-object-attributes-are-declared",
        ))?;
    let attribute = declared
        .iter()
        .find(|attribute| attribute.stands_for(edge))
        .ok_or(Halt::Fault(
            "executor-reaches-edge-is-declared-on-current-object",
        ))?;
    let field = attribute.field();
    let slot = environment
        .attribute(types, current, edge)
        .ok_or(Halt::Fault("executor-reaches-edge-slot-is-present"))?;
    match field.value_type() {
        ValueType::Reference(_) => match (slot, field.presence()) {
            (FieldValue::Present(Value::Reference(reference)), _) => Ok(vec![reference.clone()]),
            (FieldValue::Absent | FieldValue::Null, Presence::Optional) => Ok(Vec::new()),
            _ => Err(Halt::Fault(
                "executor-reaches-reference-slot-has-reference-value",
            )),
        },
        ValueType::Collection(collection) if collection.kind() == CollectionKind::Sequence => {
            let FieldValue::Present(Value::Collection(values)) = slot else {
                return Err(Halt::Fault(
                    "executor-reaches-sequence-slot-has-collection-value",
                ));
            };
            values
                .elements()
                .iter()
                .map(|value| match value {
                    Value::Reference(reference) => Ok(reference.clone()),
                    _ => Err(Halt::Fault(
                        "executor-reaches-sequence-element-is-reference",
                    )),
                })
                .collect()
        }
        _ => Err(Halt::Fault(
            "executor-reaches-edge-is-reference-or-reference-sequence",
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
#[derive(Clone, Copy)]
enum DecimalBinaryOp {
    Add,
    Subtract,
    Multiply,
    Divide,
}

#[derive(Clone, Copy)]
enum RationalBinaryOp {
    Add,
    Subtract,
    Multiply,
    Divide,
}

/// The FSL-owned mutable operation state shared by JIT and generated Rust.
///
/// Each `run_*` method implements one operation and preserves its typed stop,
/// refusal, incomplete outcome, loss records, locations, and live-frame
/// accounting. Backends provide the compiled control flow and call the
/// operation method selected by the lowered plan. For each operation, the
/// caller must first call [`Self::dispatch`], then check any register operands
/// with [`Self::operand_refusal_meta`], and preserve [`Self::stop_record`]
/// before calling [`Self::unwind_calls`] after a stop. Dropping the executor
/// also clears open frames as a fallback for early exits.
pub struct Executor<'a, 'e> {
    exec: &'a mut EvalContext<'e>,
    observer: Option<&'a mut dyn ExecutorObserver>,
    types: &'a TypeEnvironment,
    source: Option<&'a SourceCheckedGraph>,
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
    call_frame_open: Vec<bool>,
    /// The calls entered and not yet left: the frame and its occurrences.
    call_frames: Vec<(usize, u64)>,
    continuations: Vec<ContinuationRecord>,
    live_occurrences: u64,
    live_occurrence_limit: u64,
    /// The most value occurrences live at once.
    pub peak_live_occurrences: u64,
    iterations: Vec<Option<Iteration>>,
    iteration_sources: Vec<Option<ExpressionLocation>>,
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
    origins: Vec<usize>,
    origin_storage: Vec<StorageLease>,
    element_location: Option<ExpressionLocation>,
    next_index: usize,
    last_index: Option<usize>,
}

fn continuation_capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn continuation_allocation(requested_bytes: usize) -> Stop {
    Stop::Physical(PhysicalStop::Allocation { requested_bytes })
}

#[allow(
    missing_docs,
    reason = "each public operation method is the typed executor entry for one lowered operation"
)]
impl<'a, 'e> Executor<'a, 'e> {
    /// The state before any operation, running under `exec`.
    #[implements("NFR-130-AC-5")]
    pub fn new(
        exec: &'a mut EvalContext<'e>,
        graph: &'a SourceCheckedGraph,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
    ) -> Self {
        Self::begin(
            exec,
            graph.scope().types(),
            Some(graph),
            environment,
            initial_live_occurrences,
            live_occurrence_limit,
        )
    }

    pub(crate) fn new_reader(
        exec: &'a mut EvalContext<'e>,
        world: &'a BareWorld,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
    ) -> Self {
        Self::begin(
            exec,
            world.types(),
            None,
            environment,
            initial_live_occurrences,
            live_occurrence_limit,
        )
    }

    fn begin(
        exec: &'a mut EvalContext<'e>,
        types: &'a TypeEnvironment,
        source: Option<&'a SourceCheckedGraph>,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
    ) -> Self {
        Self {
            exec,
            observer: None,
            types,
            source,
            environment,
            values: Vec::new(),
            builders: Vec::new(),
            sequences: Vec::new(),
            call_callees: Vec::new(),
            call_argument_occurrences: Vec::new(),
            call_slots: Vec::new(),
            call_frame_open: Vec::new(),
            call_frames: Vec::new(),
            continuations: Vec::new(),
            live_occurrences: initial_live_occurrences,
            live_occurrence_limit,
            peak_live_occurrences: initial_live_occurrences,
            iterations: Vec::new(),
            iteration_sources: Vec::new(),
            losses: Vec::new(),
        }
    }

    /// The execution context.
    pub fn exec(&self) -> &EvalContext<'e> {
        self.exec
    }

    /// Pop execution frames until `base` remains. A backend uses this after
    /// its root entry finishes, including on early returns.
    pub fn pop_frames_to(&mut self, base: usize) {
        while self.exec.frame_height() > base {
            self.exec.pop_frame();
        }
    }

    /// Attach a per-call observer to this executor.
    ///
    /// The observer receives report events during this executor's one run and
    /// is not retained by any prepared value.
    pub fn with_observer(mut self, observer: &'a mut dyn ExecutorObserver) -> Self {
        self.observer = Some(observer);
        self
    }

    /// Take one dispatch of the execution's step counter and poll
    /// cancellation: the entry of every shim call, and with it every compiled
    /// backedge, since a loop iteration and a call both cross a shim. A
    /// `stop-at-step` request or an observed cancel stops here, before the
    /// operation's effects.
    ///
    /// # Errors
    /// The cancellation stop at this dispatch.
    pub fn dispatch(&mut self) -> Result<(), Stop> {
        self.exec.begin_dispatch().map(|_| ())
    }

    pub fn operand_refusal_meta(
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
    pub fn stop_record(&self, stop: Option<&Stop>) -> Box<StopRecord> {
        Box::new(self.exec.stop_record(stop, None))
    }

    /// Retain `value` in the call-local table and return its register handle.
    ///
    /// # Errors
    /// The kernel stop of the copy; a handle that overflows is a capacity
    /// stop.
    pub fn store_value(&mut self, value: &Value) -> Result<i64, Stop> {
        store(&mut self.values, self.exec, value).map_err(|halt| match halt {
            Halt::Stop(stop) | Halt::LocatedStop(stop, _) => stop,
            Halt::MalformedNumber(..)
            | Halt::FamilyRefused(_)
            | Halt::FamilyUndefined(_)
            | Halt::FamilyIncomplete(_)
            | Halt::Fault(_) => Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }),
        })
    }

    /// Retain an already admitted value without charging its copy budget.
    pub fn store_admitted_reference(&mut self, value: &ObjectReference) -> Result<i64, Stop> {
        store_admitted_reference(&mut self.values, self.exec, value).map_err(|halt| match halt {
            Halt::Stop(stop) | Halt::LocatedStop(stop, _) => stop,
            Halt::MalformedNumber(..)
            | Halt::FamilyRefused(_)
            | Halt::FamilyUndefined(_)
            | Halt::FamilyIncomplete(_)
            | Halt::Fault(_) => Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }),
        })
    }

    /// The value a register handle names.
    pub fn value(&self, handle: i64) -> Option<&Value> {
        usize::try_from(handle)
            .ok()
            .and_then(|index| self.values.get(index))
            .map(|held| &**held)
    }

    /// Lose the live-occurrence count while keeping the open activations, so
    /// that releasing them underflows.
    #[cfg(feature = "test-support")]
    pub fn forget_live_occurrences_for_test(&mut self) {
        self.live_occurrences = 0;
    }

    /// The loss records of the completed operations, moved out.
    pub fn take_losses(&mut self) -> Vec<LocatedLoss> {
        std::mem::take(&mut self.losses)
    }

    #[implements("FR-560-AC-2", "NFR-130-AC-5")]
    pub fn enter_frame(&mut self, frame: i64) -> Result<i64, Halt> {
        let index = usize::try_from(frame).map_err(|_| Halt::Fault("executor-call-frame-index"))?;
        if self.call_frame_open.get(index) != Some(&true) {
            return Err(Halt::Fault("executor-call-frame-index"));
        }
        let occurrences = self
            .call_argument_occurrences
            .get(index)
            .ok_or(Halt::Fault("executor-call-frame-index"))?;
        let frame_occurrences = occurrences.iter().try_fold(1_u64, |sum, occurrences| {
            occurrences.and_then(|occurrences| sum.checked_add(occurrences))
        });
        self.live_occurrences = admit_live_frame(
            self.live_occurrences,
            frame_occurrences,
            self.live_occurrence_limit,
        )
        .map_err(Halt::Stop)?;
        let occurrences =
            frame_occurrences.ok_or(Halt::Fault("executor-admitted-frame-count-fits"))?;
        self.peak_live_occurrences = self.peak_live_occurrences.max(self.live_occurrences);
        let callee = self.call_callees.get(index).cloned();
        self.exec.push_frame(FrameRecord { callee, site: None });
        self.call_frames.push((index, occurrences));
        Ok(0)
    }

    /// Release every activation still open after a stop or an abnormal exit.
    #[implements("FR-1056-AC-3")]
    pub fn unwind_calls(&mut self) -> Result<(), ExecutorInvariant> {
        while let Some((index, occurrences)) = self.call_frames.pop() {
            self.exec.pop_frame();
            self.live_occurrences = self
                .live_occurrences
                .checked_sub(occurrences)
                .ok_or(ExecutorInvariant::LiveOccurrencesUnderflow)?;
            self.clear_call(index)?;
        }
        self.continuations.clear();
        Ok(())
    }

    fn clear_call(&mut self, index: usize) -> Result<(), ExecutorInvariant> {
        self.call_argument_occurrences
            .get_mut(index)
            .ok_or(ExecutorInvariant::CallFrameIndex)?
            .clear();
        self.call_slots
            .get_mut(index)
            .ok_or(ExecutorInvariant::CallFrameIndex)?
            .clear();
        *self
            .call_frame_open
            .get_mut(index)
            .ok_or(ExecutorInvariant::CallFrameIndex)? = false;
        Ok(())
    }

    /// Close the innermost activation: pop its frame record and release its
    /// occurrences and argument slots.
    fn leave_innermost(&mut self) -> Result<usize, Halt> {
        let (index, occurrences) = self
            .call_frames
            .pop()
            .ok_or(Halt::Fault("executor-call-frame-stack-present"))?;
        self.exec.pop_frame();
        self.live_occurrences = self
            .live_occurrences
            .checked_sub(occurrences)
            .ok_or(Halt::Fault("executor-live-occurrences-do-not-underflow"))?;
        self.clear_call(index)
            .map_err(|invariant| Halt::Fault(invariant.invariant()))?;
        Ok(index)
    }
}

impl Drop for Executor<'_, '_> {
    fn drop(&mut self) {
        // Generated callers normally preserve a stop record and then call
        // `unwind_calls`. Keep the borrowed context balanced as a fallback
        // when a caller exits early with `?` or is otherwise dropped.
        while self.call_frames.pop().is_some() {
            self.exec.pop_frame();
        }
        self.continuations.clear();
    }
}

/// Admit a root or nested frame without changing the live count on denial.
/// `next` is the frame's occurrence count, `None` when it is beyond `u64`.
#[implements("NFR-130-AC-4", "NFR-130-AC-5")]
pub fn admit_live_frame(live: u64, next: Option<u64>, limit: u64) -> Result<u64, Stop> {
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
pub fn frame_occurrences(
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

#[allow(
    missing_docs,
    reason = "each public operation method is the typed executor entry for one lowered operation"
)]
impl Executor<'_, '_> {
    /// Admit a root frame after its exact-value arguments were copied.
    pub fn admit_initial_frame(&mut self, next: Option<u64>, live_limit: u64) -> Result<(), Stop> {
        self.live_occurrences = admit_live_frame(self.live_occurrences, next, live_limit)?;
        self.peak_live_occurrences = self.peak_live_occurrences.max(self.live_occurrences);
        Ok(())
    }

    /// Store an exact literal as a call-local register handle.
    pub fn run_literal(&mut self, value: &Value) -> Result<i64, Halt> {
        store(&mut self.values, self.exec, value)
    }

    pub fn run_check_native(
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
            .map_err(|_| Halt::Fault("executor-native-operands-fit-checked-intervals"))?;
        completed(evaluate_native_integer_arithmetic(
            admitted,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        Ok(0)
    }

    pub fn run_integer_add(&mut self, operands: [Repr; 2], a: i64, b: i64) -> Result<i64, Halt> {
        self.run_integer_binary(Arithmetic::Add, operands, a, b)
    }

    pub fn run_integer_subtract(
        &mut self,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_integer_binary(Arithmetic::Subtract, operands, a, b)
    }

    pub fn run_integer_multiply(
        &mut self,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_integer_binary(Arithmetic::Multiply, operands, a, b)
    }

    fn run_integer_binary(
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
        let result = completed(evaluate_integer_arithmetic(
            match operator {
                Arithmetic::Add => IntegerArithmetic::Add(left, right),
                Arithmetic::Subtract => IntegerArithmetic::Subtract(left, right),
                Arithmetic::Multiply => IntegerArithmetic::Multiply(left, right),
                _ => unreachable!("integer binary shim uses only add, subtract, or multiply"),
            },
            None,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Integer(result))
    }

    pub fn run_rational_add(
        &mut self,
        domain: &RationalDomain,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_rational_binary(domain, a, b, RationalBinaryOp::Add)
    }

    pub fn run_rational_subtract(
        &mut self,
        domain: &RationalDomain,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_rational_binary(domain, a, b, RationalBinaryOp::Subtract)
    }

    pub fn run_rational_multiply(
        &mut self,
        domain: &RationalDomain,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_rational_binary(domain, a, b, RationalBinaryOp::Multiply)
    }

    pub fn run_rational_divide(
        &mut self,
        domain: &RationalDomain,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_rational_binary(domain, a, b, RationalBinaryOp::Divide)
    }

    fn run_rational_binary(
        &mut self,
        domain: &RationalDomain,
        a: i64,
        b: i64,
        operation: RationalBinaryOp,
    ) -> Result<i64, Halt> {
        let (left, right) = (held(&self.values, a)?, held(&self.values, b)?);
        let (left, right) = (rational(&left)?, rational(&right)?);
        let result = completed(evaluate_rational_arithmetic(
            match operation {
                RationalBinaryOp::Add => RationalArithmetic::Add(left, right),
                RationalBinaryOp::Subtract => RationalArithmetic::Subtract(left, right),
                RationalBinaryOp::Multiply => RationalArithmetic::Multiply(left, right),
                RationalBinaryOp::Divide => RationalArithmetic::Divide(left, right),
            },
            Some(domain),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Rational(result))
    }

    pub fn run_rational_negate(&mut self, domain: &RationalDomain, a: i64) -> Result<i64, Halt> {
        let operand = held(&self.values, a)?;
        let result = completed(evaluate_rational_arithmetic(
            RationalArithmetic::Negate(rational(&operand)?),
            Some(domain),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Rational(result))
    }

    pub fn run_decimal_add(
        &mut self,
        target: &DecimalType,
        location: &ExpressionLocation,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_decimal_binary(target, location, a, b, DecimalBinaryOp::Add)
    }

    pub fn run_decimal_subtract(
        &mut self,
        target: &DecimalType,
        location: &ExpressionLocation,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_decimal_binary(target, location, a, b, DecimalBinaryOp::Subtract)
    }

    pub fn run_decimal_multiply(
        &mut self,
        target: &DecimalType,
        location: &ExpressionLocation,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_decimal_binary(target, location, a, b, DecimalBinaryOp::Multiply)
    }

    pub fn run_decimal_divide(
        &mut self,
        target: &DecimalType,
        location: &ExpressionLocation,
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        self.run_decimal_binary(target, location, a, b, DecimalBinaryOp::Divide)
    }

    fn run_decimal_binary(
        &mut self,
        target: &DecimalType,
        location: &ExpressionLocation,
        a: i64,
        b: i64,
        operation: DecimalBinaryOp,
    ) -> Result<i64, Halt> {
        let (left, right) = (held(&self.values, a)?, held(&self.values, b)?);
        let (left, right) = (decimal(&left)?, decimal(&right)?);
        let result = decimal_value(
            evaluate_decimal(
                match operation {
                    DecimalBinaryOp::Add => DecimalOperation::Add(left, right),
                    DecimalBinaryOp::Subtract => DecimalOperation::Subtract(left, right),
                    DecimalBinaryOp::Multiply => DecimalOperation::Multiply(left, right),
                    DecimalBinaryOp::Divide => DecimalOperation::Divide(left, right),
                },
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

    pub fn run_decimal_negate(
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

    pub fn run_negate(&mut self, operands: [Repr; 2], a: i64) -> Result<i64, Halt> {
        let operand = integer_operand(operands, &self.values, a, 0)?;
        let result = completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Negate(operand.integer()?),
            None,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Integer(result))
    }

    pub fn run_divide_quotient(
        &mut self,
        data: &DivideOperationData,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let left = integer_operand(operands, &self.values, a, 0)?;
        let right = integer_operand(operands, &self.values, b, 1)?;
        let outcome = divide_quotient(
            data.selection.as_ref(),
            left.integer()?,
            right.integer()?,
            self.exec,
        )
        .ok_or(Halt::Fault("executor-division-selection-missing"))?;
        store(
            &mut self.values,
            self.exec,
            &Value::Integer(completed(outcome)?),
        )
    }

    pub fn run_divide_remainder(
        &mut self,
        data: &DivideOperationData,
        operands: [Repr; 2],
        a: i64,
        b: i64,
    ) -> Result<i64, Halt> {
        let left = integer_operand(operands, &self.values, a, 0)?;
        let right = integer_operand(operands, &self.values, b, 1)?;
        let outcome = divide_remainder(
            data.selection.as_ref(),
            left.integer()?,
            right.integer()?,
            self.exec,
        )
        .ok_or(Halt::Fault("executor-division-selection-missing"))?;
        store(
            &mut self.values,
            self.exec,
            &Value::Integer(completed(outcome)?),
        )
    }

    pub fn run_modulo(&mut self, operands: [Repr; 2], a: i64, b: i64) -> Result<i64, Halt> {
        let left = integer_operand(operands, &self.values, a, 0)?;
        let right = integer_operand(operands, &self.values, b, 1)?;
        let result = completed(modulo(left.integer()?, right.integer()?, self.exec))?;
        store(&mut self.values, self.exec, &Value::Integer(result))
    }

    pub fn run_exact_divide(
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

    pub fn run_order(
        &mut self,
        operator: filament_exact::OrderingOperator,
        text_operator: filament_exact::ComparisonOperator,
        kind: OrderedKind,
        operands: [Repr; 2],
        a: i64,
        b: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let left = if matches!(kind, OrderedKind::Integers) {
            integer_operand(operands, &self.values, a, 0)?
        } else {
            Operand::Held(held(&self.values, a)?)
        };
        let right = if matches!(kind, OrderedKind::Integers) {
            integer_operand(operands, &self.values, b, 1)?
        } else {
            Operand::Held(held(&self.values, b)?)
        };
        let storage = self.exec.builder();
        let outcome = match kind {
            OrderedKind::Integers => order_numbers(
                operator,
                OrderedOperands::Integers(left.integer()?, right.integer()?),
                self.exec.bounds(),
                storage,
            ),
            OrderedKind::Rationals => order_numbers(
                operator,
                OrderedOperands::Rationals(rational(left.get())?, rational(right.get())?),
                self.exec.bounds(),
                storage,
            ),
            OrderedKind::Decimals => order_numbers(
                operator,
                OrderedOperands::Decimals(decimal(left.get())?, decimal(right.get())?),
                self.exec.bounds(),
                storage,
            ),
            OrderedKind::Texts => {
                let Value::Text(left) = left.get() else {
                    return Err(Halt::Fault("executor-left-text-handle-is-valid"));
                };
                let Value::Text(right) = right.get() else {
                    return Err(Halt::Fault("executor-right-text-handle-is-valid"));
                };
                filament_exact::compare_text(
                    text_operator,
                    left,
                    right,
                    self.exec.bounds(),
                    storage,
                )
                .map_err(|_| Halt::Fault("executor-text-order-types-are-compatible"))?
            }
            _ => return Err(Halt::Fault("executor-order-kind-is-supported")),
        };
        let result = completed(outcome)?;
        if let Some(observer) = self.observer.as_deref_mut() {
            observer
                .comparison(location, left.get(), right.get(), result, self.exec)
                .map_err(Halt::Stop)?;
        }
        Ok(i64::from(result))
    }

    pub fn run_equality(
        &mut self,
        data: &EqualityOperationData<'_>,
        operands: [Repr; 2],
        a: i64,
        b: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let left = scalar_operand(
            operands,
            &self.values,
            (a, 0),
            (data.left_boolean, data.left_integer),
        )
        .map_err(|_| Halt::Fault("executor-left-equality-handle-is-valid"))?;
        let right = scalar_operand(
            operands,
            &self.values,
            (b, 1),
            (data.right_boolean, data.right_integer),
        )
        .map_err(|_| Halt::Fault("executor-right-equality-handle-is-valid"))?;
        let holds = completed(data.checked.evaluate(
            self.types,
            left.get(),
            right.get(),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        if let Some(observer) = self.observer.as_deref_mut() {
            observer
                .comparison(location, left.get(), right.get(), holds, self.exec)
                .map_err(Halt::Stop)?;
        }
        Ok(i64::from(holds))
    }

    pub fn run_not(&mut self, value: i64) -> Result<i64, Halt> {
        let result = completed(evaluate_boolean(
            BooleanConnective::Not(value != 0),
            self.exec.bounds(),
        ))?;
        Ok(i64::from(result))
    }

    pub fn run_and(&mut self, a: i64, b: i64, _location: &ExpressionLocation) -> Result<i64, Halt> {
        self.run_boolean_binary(BooleanConnective::And(a != 0, b != 0))
    }

    pub fn run_or(&mut self, a: i64, b: i64, _location: &ExpressionLocation) -> Result<i64, Halt> {
        self.run_boolean_binary(BooleanConnective::Or(a != 0, b != 0))
    }

    pub fn run_implies(
        &mut self,
        a: i64,
        b: i64,
        _location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        self.run_boolean_binary(BooleanConnective::Implies(a != 0, b != 0))
    }

    pub fn observe_decision(
        &mut self,
        location: &ExpressionLocation,
        value: bool,
    ) -> Result<(), Halt> {
        if let Some(observer) = self.observer.as_deref_mut() {
            observer
                .decision(location, value, self.exec)
                .map_err(Halt::Stop)?;
        }
        Ok(())
    }

    /// Notify the per-call observer that an expression call was entered.
    pub fn observe_call_enter(&mut self, location: &ExpressionLocation) -> Result<(), Halt> {
        if let Some(observer) = self.observer.as_deref_mut() {
            observer
                .call_enter(location, self.exec)
                .map_err(Halt::Stop)?;
        }
        Ok(())
    }

    /// Notify the per-call observer that an expression call returned.
    pub fn observe_call_exit(&mut self, location: &ExpressionLocation) -> Result<(), Halt> {
        if let Some(observer) = self.observer.as_deref_mut() {
            observer.call_exit(location).map_err(Halt::Stop)?;
        }
        Ok(())
    }

    fn run_boolean_binary(&mut self, connective: BooleanConnective) -> Result<i64, Halt> {
        Ok(i64::from(completed(evaluate_boolean(
            connective,
            self.exec.bounds(),
        ))?))
    }

    pub fn run_materialize(&mut self, operands: [Repr; 2], a: i64) -> Result<i64, Halt> {
        let operand = integer_operand(operands, &self.values, a, 0)?;
        store(&mut self.values, self.exec, operand.get())
    }

    pub fn run_unbox(&mut self, handle: i64) -> Result<i64, Halt> {
        match &*held(&self.values, handle)? {
            Value::Integer(integer) => analysis()
                .to_i64(integer)
                .ok_or(Halt::Fault("executor-bounded-integer-fits-register")),
            _ => Err(Halt::Fault("executor-unboxed-value-is-integer")),
        }
    }

    pub fn run_size(&mut self, handle: i64) -> Result<i64, Halt> {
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
            _ => return Err(Halt::Fault("executor-size-operand-is-covered")),
        };
        store(&mut self.values, self.exec, &size)
    }

    pub fn run_population_objects(
        &mut self,
        data: &PopulationObjectsData<'_>,
    ) -> Result<i64, Halt> {
        let environment = self
            .environment
            .ok_or(Halt::Fault("executor-population-environment-is-present"))?;
        let members = environment
            .population_members(&PopulationKey::from_declaration(&data.population))
            .ok_or(Halt::Fault("executor-population-members-are-observed"))?;
        let elements = members.iter().cloned().map(Value::Reference).collect();
        let ValueType::Collection(result_type) = data.value_type else {
            return Err(Halt::Fault(
                "executor-population-objects-result-is-collection",
            ));
        };
        let formed = completed(form(
            result_type,
            elements,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &formed)
    }

    pub fn run_named_all_instances(
        &mut self,
        data: &NamedAllInstancesData<'_>,
    ) -> Result<i64, Halt> {
        let environment = self
            .environment
            .ok_or(Halt::Fault("executor-population-environment-is-present"))?;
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
                "executor-all-instances-target-has-declared-coverage",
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
            .ok_or(Halt::Fault("executor-population-members-are-observed"))?;
        let selected = select_named_population_members(
            listed,
            data.target,
            self.types,
            self.exec.bounds(),
            self.exec.builder(),
        )?;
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

    pub fn run_sequence_bound(&mut self, operands: [Repr; 2], value: i64) -> Result<i64, Halt> {
        let operand = integer_operand(operands, &self.values, value, 0)?;
        let integer = operand.integer()?;
        self.exec
            .bounds()
            .check(LimitKind::IntegerBits, integer.magnitude_bits())?;
        Ok(value)
    }

    pub fn run_sequence_start(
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
            .map_err(|_| Halt::Fault("executor-sequence-handle-overflow"))?;
        self.sequences.push(SequenceState {
            next: low,
            high,
            results: Vec::new(),
            origins: Vec::new(),
            origin_storage: Vec::new(),
            element_location: None,
            next_index: 0,
            last_index: None,
        });
        Ok(index)
    }

    pub fn run_sequence_has_next(&mut self, handle: i64) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("executor-sequence-handle-is-valid"))?;
        Ok(i64::from(
            self.sequences[index].next <= self.sequences[index].high,
        ))
    }

    pub fn run_sequence_advance(&mut self, handle: i64) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("executor-sequence-handle-is-valid"))?;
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
        let current_index = state.next_index;
        state.next_index = state
            .next_index
            .checked_add(1)
            .ok_or_else(continuation_capacity)?;
        state.last_index = Some(current_index);
        state.next = completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&state.next, &Integer::one()),
            None,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &Value::Integer(current))
    }

    pub fn run_sequence_push(
        &mut self,
        data: &SequencePushData<'_>,
        operands: [Repr; 2],
        handle: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("executor-sequence-handle-is-valid"))?;
        let value = scalar_operand(
            operands,
            &self.values,
            (value_word, 1),
            (data.boolean, data.integer),
        )?
        .into_owned(self.exec)?;
        self.sequences[index].results.push(value);
        if self.observer.is_some() {
            let source_index = self.sequences[index]
                .last_index
                .ok_or(Halt::Fault("executor-sequence-push-follows-advance"))?;
            let bytes = u64::try_from(
                std::mem::size_of::<usize>().saturating_add(std::mem::size_of::<StorageLease>()),
            )
            .map_err(|_| continuation_capacity())?;
            let lease = self.exec.builder().reserve(bytes).map_err(Halt::Stop)?;
            self.sequences[index]
                .origins
                .try_reserve(1)
                .map_err(|_| continuation_allocation(std::mem::size_of::<usize>()))?;
            self.sequences[index]
                .origin_storage
                .try_reserve(1)
                .map_err(|_| continuation_allocation(std::mem::size_of::<StorageLease>()))?;
            self.sequences[index].origins.push(source_index);
            self.sequences[index].origin_storage.push(lease);
            self.sequences[index]
                .element_location
                .get_or_insert_with(|| data.source.clone());
        }
        Ok(handle)
    }

    pub fn run_sequence_finish(
        &mut self,
        target: &CollectionType,
        handle: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.sequences.len())
            .ok_or(Halt::Fault("executor-sequence-handle-is-valid"))?;
        let state = self.sequences.swap_remove(index);
        if let (Some(observer), Some(element)) = (
            self.observer.as_deref_mut(),
            state.element_location.as_ref(),
        ) {
            observer
                .sequence_origins(location, element, &state.origins, self.exec)
                .map_err(Halt::Stop)?;
        }
        let formed = completed(form(
            target,
            state.results,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &formed)
    }

    pub fn run_build_start(&mut self) -> Result<i64, Halt> {
        let index = i64::try_from(self.builders.len())
            .map_err(|_| Halt::Fault("executor-builder-handle-overflow"))?;
        self.builders.push(Vec::new());
        Ok(index)
    }

    pub fn run_build_value(
        &mut self,
        data: &BuildValueData,
        operands: [Repr; 2],
        handle: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("executor-builder-handle-is-valid"))?;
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

    pub fn run_build_record<C>(
        &mut self,
        data: &BuildRecordData<C>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("executor-builder-handle-is-valid"))?;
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

    pub fn run_build_tuple(&mut self, data: &BuildTupleData, handle: i64) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("executor-builder-handle-is-valid"))?;
        let arguments = std::mem::take(&mut self.builders[index]);
        let built = construct_tuple(self.types, &data.declaration, arguments, self.exec)?;
        store(&mut self.values, self.exec, &built)
    }

    pub fn run_build_union(&mut self, data: &BuildUnionData, handle: i64) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("executor-builder-handle-is-valid"))?;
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
        .ok_or(Halt::Fault("executor-union-member-resolves"))?;
        let built = completed(UnionValue::construct_admitted(
            binding,
            arguments,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &built)
    }

    pub fn run_build_collection(
        &mut self,
        data: &BuildCollectionData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(handle)
            .ok()
            .filter(|index| *index < self.builders.len())
            .ok_or(Halt::Fault("executor-builder-handle-is-valid"))?;
        let arguments = std::mem::take(&mut self.builders[index]);
        let formed = completed(form(
            data.collection_type,
            arguments,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &formed)
    }

    pub fn run_union_is_member(
        &mut self,
        data: &UnionMemberData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let Value::Union(union) = &*held(&self.values, handle)? else {
            return Err(Halt::Fault("executor-case-scrutinee-is-union"));
        };
        let (actual, _) = self
            .types
            .union_member(data.declaration, union.variant(), self.exec.bounds())?
            .ok_or(Halt::Fault("executor-case-member-resolves"))?;
        Ok(i64::from(actual == data.member))
    }

    pub fn run_union_payload(
        &mut self,
        data: &UnionPayloadData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let Value::Union(union) = &*held(&self.values, handle)? else {
            return Err(Halt::Fault("executor-case-scrutinee-is-union"));
        };
        let (actual, _) = self
            .types
            .union_member(data.declaration, union.variant(), self.exec.bounds())?
            .ok_or(Halt::Fault("executor-case-member-resolves"))?;
        if actual != data.member {
            return Err(Halt::Fault("executor-case-arm-matches-scrutinee"));
        }
        let payload = union
            .payload()
            .get(data.position)
            .ok_or(Halt::Fault("executor-case-payload-position-present"))?;
        if data.boolean {
            match payload {
                Value::Boolean(value) => Ok(i64::from(*value)),
                _ => Err(Halt::Fault("executor-case-boolean-payload-kind")),
            }
        } else if data.integer {
            match payload {
                Value::Integer(value) => analysis()
                    .to_i64(value)
                    .ok_or(Halt::Fault("executor-case-bounded-integer-payload-fits")),
                _ => Err(Halt::Fault("executor-case-integer-payload-kind")),
            }
        } else {
            store(&mut self.values, self.exec, payload)
        }
    }

    pub fn run_field(
        &mut self,
        data: &FieldData<'_>,
        handle: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let Self {
            exec,
            types,
            source,
            values,
            observer,
            ..
        } = self;
        let record = held(values, handle)?.checked_copy(exec.bounds(), exec.builder())?;
        let read = fsl_eval::value::composite::read_field(
            *types,
            record,
            &data.field,
            |declaration, field: &RecordField| match source {
                Some(graph) => {
                    graph
                        .scope()
                        .record_slot(&declaration, field, exec.bounds(), exec.builder())
                }
                None => {
                    record_slot_by_name(types, &declaration, field, exec.bounds(), exec.builder())
                }
            },
            data.optional,
            data.value_type,
            *exec,
        )?;
        if let Some(observer) = observer.as_deref_mut() {
            observer
                .field_read(
                    location,
                    &data.operand,
                    &Value::Composite(read.composite.clone()),
                    &data.field,
                    &read.value,
                    *exec,
                )
                .map_err(Halt::Stop)?;
        }
        match read.value {
            Value::Boolean(value) => Ok(i64::from(value)),
            value => store(values, *exec, &value),
        }
    }

    #[implements("FR-560-AC-5")]
    pub fn run_present(&mut self, handle: i64) -> Result<i64, Halt> {
        let value = held(&self.values, handle)?;
        let Value::Option(option) = &*value else {
            return Err(Halt::Fault("executor-present-option-is-covered"));
        };
        Ok(i64::from(option.payload().is_some()))
    }

    #[implements("FR-560-AC-5")]
    pub fn run_option_value(&mut self, handle: i64) -> Result<i64, Halt> {
        let value = held(&self.values, handle)?;
        let Value::Option(option) = &*value else {
            return Err(Halt::Fault("executor-option-value-option-is-covered"));
        };
        let Some(payload) = option.payload() else {
            return Err(Halt::Stop(Stop::Semantic(SemanticStop::Undefined(
                Undefined::NoneValue,
            ))));
        };
        match payload {
            Value::Boolean(value) => Ok(i64::from(*value)),
            payload => store(&mut self.values, self.exec, payload),
        }
    }

    #[implements("FR-560-AC-5")]
    pub fn run_option_some(&mut self, data: &OptionSomeData<'_>, handle: i64) -> Result<i64, Halt> {
        let payload = scalar_operand(
            [
                if data.boolean || data.integer {
                    Repr::Register
                } else {
                    Repr::Handle
                },
                Repr::Handle,
            ],
            &self.values,
            (handle, 0),
            (data.boolean, data.integer),
        )?
        .into_owned(self.exec)?;
        let ValueType::Option(payload_type) = data.value_type else {
            return Err(Halt::Fault("executor-option-some-result-is-option"));
        };
        let option = completed(filament_exact::OptionValue::construct(
            (**payload_type).checked_copy(self.exec.bounds(), self.exec.builder())?,
            Some(payload),
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        store(&mut self.values, self.exec, &option)
    }

    #[implements("FR-560-AC-5")]
    pub fn run_attribute(
        &mut self,
        data: &AttributeData<'_>,
        handle: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let value = held(&self.values, handle)?;
        let Value::Reference(reference) = &*value else {
            return Err(Halt::Fault("executor-attribute-operand-is-reference"));
        };
        let environment = self
            .environment
            .ok_or(Halt::Fault("executor-attribute-environment-is-present"))?;
        if environment.references_are_unresolved() && !environment.objects().contains(reference) {
            return Err(Halt::FamilyRefused(Box::new(ReferenceUnresolved)));
        }
        let (slot, witnessed) =
            admitted_attribute_slot(self.types, environment, reference, data.field, self.exec)
                .map_err(|failure| match failure {
                    AdmittedAttributeSlotError::Stop(stop) => Halt::Stop(stop),
                    AdmittedAttributeSlotError::Family(FamilyResult::Refused(cause)) => {
                        Halt::FamilyRefused(cause)
                    }
                    AdmittedAttributeSlotError::Family(FamilyResult::Undefined(cause)) => {
                        Halt::FamilyUndefined(cause)
                    }
                    AdmittedAttributeSlotError::Family(FamilyResult::Incomplete(_)) => {
                        Halt::Fault("attribute-slot-admission-incomplete-is-covered")
                    }
                    AdmittedAttributeSlotError::Fault(fault) => Halt::Fault(fault.invariant()),
                })?;
        let value = fsl_eval::value::composite::project(
            self.types,
            slot,
            data.optional,
            data.value_type,
            witnessed,
            self.exec,
        )?;
        if let Some(observer) = self.observer.as_deref_mut() {
            observer
                .attribute_read(
                    location,
                    &data.operand,
                    reference,
                    data.field,
                    &value,
                    self.exec,
                )
                .map_err(Halt::Stop)?;
        }
        match value {
            Value::Boolean(value) => Ok(i64::from(value)),
            value => store(&mut self.values, self.exec, &value),
        }
    }

    #[implements("FR-560-AC-5")]
    pub fn run_navigate(&mut self, data: &NavigateData<'_>, handle: i64) -> Result<i64, Halt> {
        let value = held(&self.values, handle)?;
        let Value::Reference(receiver) = &*value else {
            return Err(Halt::Fault("executor-navigate-operand-is-reference"));
        };
        let receiver = receiver.clone();
        self.exec.bounds().check(LimitKind::ValueOccurrences, 1)?;
        let environment = self
            .environment
            .ok_or(Halt::Fault("executor-navigate-environment-is-present"))?;
        let refuse = |cause| Halt::FamilyRefused(Box::new(cause));
        let Some(extents) = environment
            .extents()
            .filter(|extents| extents.complete(data.relationship))
        else {
            return Err(refuse(NavigationRefusal::ExtentIncomplete {
                relationship: data.relationship.clone(),
                receiver,
            }));
        };
        let selected: Vec<ObjectReference> = match data.near {
            filament_checked::node::EndSide::Source => extents
                .targets(data.relationship, &receiver)
                .cloned()
                .collect(),
            filament_checked::node::EndSide::Target => extents
                .sources(data.relationship, &receiver)
                .cloned()
                .collect(),
        };
        let manifest = extents
            .manifest(self.types, self.exec.bounds(), self.exec.builder())
            .map_err(|failure| match failure {
                fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                    Halt::Stop(stop)
                }
                _ => Halt::Fault("executor-navigate-manifest-is-admitted"),
            })?;
        let mut elements = Vec::with_capacity(selected.len());
        let multi_valued = matches!(data.value_type, ValueType::Collection(_));
        for target in selected {
            match environment
                .objects()
                .resolve(&target, self.types, &manifest)
            {
                Resolution::Present => {}
                Resolution::Dangling => {
                    return Err(refuse(NavigationRefusal::TargetDangling {
                        relationship: data.relationship.clone(),
                        reference: target,
                    }));
                }
                Resolution::Undecidable => {
                    return Err(refuse(NavigationRefusal::TargetUndecidable {
                        relationship: data.relationship.clone(),
                        reference: target,
                    }));
                }
            }
            if multi_valued {
                self.exec.bounds().poll()?;
            }
            elements.push(Value::Reference(target));
        }
        match data.value_type {
            ValueType::Collection(collection_type) => {
                let value = completed(form(
                    collection_type,
                    elements,
                    self.exec.bounds(),
                    self.exec.builder(),
                ))?;
                store(&mut self.values, self.exec, &value)
            }
            ValueType::Reference(_) => {
                let Some(Value::Reference(reference)) =
                    single_navigation_target(elements, 1, data.unique)?
                else {
                    return Err(Halt::Fault("executor-navigate-required-target-present"));
                };
                store(&mut self.values, self.exec, &Value::Reference(reference))
            }
            ValueType::Option(payload) => {
                let target = single_navigation_target(elements, 0, data.unique)?;
                let value = completed(filament_exact::OptionValue::construct(
                    (**payload).checked_copy(self.exec.bounds(), self.exec.builder())?,
                    target,
                    self.exec.bounds(),
                    self.exec.builder(),
                ))?;
                store(&mut self.values, self.exec, &value)
            }
            _ => Err(Halt::Fault("executor-navigate-result-type-is-checked")),
        }
    }

    pub fn run_contains(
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
            return Err(Halt::Fault("executor-contains-collection-is-covered"));
        };
        use fsl_eval::value::collections::{contains, OrderedMemberScan};
        match contains(item.get(), collection, self.exec)? {
            OrderedMemberScan::Complete(index) => Ok(i64::from(index.is_some())),
            OrderedMemberScan::Incomplete(cause) => Err(Halt::FamilyIncomplete(Box::new(cause))),
        }
    }

    pub fn run_tuple_project(&mut self, data: &TupleProjectData, handle: i64) -> Result<i64, Halt> {
        let tuple = held(&self.values, handle)?;
        let Value::Composite(tuple) = &*tuple else {
            return Err(Halt::Fault("executor-tuple-project-composite-is-covered"));
        };
        if tuple.declaration() != &data.declaration {
            return Err(Halt::Fault("executor-tuple-project-declaration-is-covered"));
        }
        let Some(FieldValue::Present(value)) = tuple.slots().get(data.position) else {
            return Err(Halt::Fault("executor-tuple-project-position-is-covered"));
        };
        match value {
            Value::Boolean(value) => Ok(i64::from(*value)),
            value => store(&mut self.values, self.exec, value),
        }
    }

    pub fn run_index(
        &mut self,
        operands: [Repr; 2],
        collection_word: i64,
        position_word: i64,
    ) -> Result<i64, Halt> {
        let position = integer_operand(operands, &self.values, position_word, 1)?;
        let collection = held(&self.values, collection_word)?;
        let Value::Collection(collection) = &*collection else {
            return Err(Halt::Fault("executor-index-collection-is-covered"));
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

    pub fn run_drop_first(&mut self, handle: i64) -> Result<i64, Halt> {
        let collection = held(&self.values, handle)?;
        let Value::Collection(collection) = &*collection else {
            return Err(Halt::Fault("executor-drop-first-collection-is-covered"));
        };
        let result = filament_eval::collection::drop_first(collection, self.exec.exec_mut())
            .map_err(|_| Halt::Fault("executor-drop-first-valid-collection"))?;
        let result = completed(result)?;
        store(&mut self.values, self.exec, &result)
    }

    pub fn run_remove_one(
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
            return Err(Halt::Fault("executor-remove-one-collection-is-covered"));
        };
        let result = filament_eval::collection::remove_one(
            collection,
            item.get(),
            self.types,
            self.exec.exec_mut(),
        )
        .map_err(|_| Halt::Fault("executor-remove-one-valid-collection"))?;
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

    pub fn run_flatten(&mut self, data: &FlattenData<'_>, handle: i64) -> Result<i64, Halt> {
        let outer = held(&self.values, handle)?;
        let Value::Collection(outer) = &*outer else {
            return Err(Halt::Fault("executor-flatten-collection-is-covered"));
        };
        let result = fsl_eval::value::collections::flatten(data.result_type, outer, self.exec)
            .map_err(|halt| match halt {
                fsl_eval::value::collections::ValueCollectionHalt::Stop(stop) => Halt::Stop(stop),
                _ => Halt::Fault("executor-flatten-valid-collection"),
            })?;
        store(&mut self.values, self.exec, &result)
    }

    pub fn run_convert_collection(
        &mut self,
        data: &ConvertCollectionData<'_>,
        handle: i64,
    ) -> Result<i64, Halt> {
        let source = held(&self.values, handle)?;
        let Value::Collection(source) = &*source else {
            return Err(Halt::Fault("executor-convert-collection-source-is-covered"));
        };
        let (result, _) =
            fsl_eval::value::collections::convert(data.target, source, false, self.exec)?;
        store(&mut self.values, self.exec, &result)
    }

    pub fn run_convert_decimal(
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
            _ => return Err(Halt::Fault("executor-convert-decimal-source-is-covered")),
        };
        store(&mut self.values, self.exec, &result)
    }

    #[implements("FSpec-FR-478-AC-13")]
    pub fn run_convert_text(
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
            fsl_eval::value::convert_text_value(self.types, data.target, source.get(), self.exec)
                .map_err(|stop| match stop {
                Stop::Semantic(SemanticStop::Undefined(Undefined::MalformedNumber { .. })) => {
                    Halt::MalformedNumber(stop, data.operation)
                }
                _ => Halt::Stop(stop),
            })?;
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

    pub fn run_convert_scalar(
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
            return Err(Halt::Fault(
                "executor-convert-scalar-integer-result-is-integer",
            ));
        }
        store(&mut self.values, self.exec, converted.as_value())
    }

    pub fn run_reaches(
        &mut self,
        data: &ReachesData<'_>,
        source_word: i64,
        target_word: i64,
    ) -> Result<i64, Halt> {
        let source_value = held(&self.values, source_word)?;
        let Value::Reference(source) = &*source_value else {
            return Err(Halt::Fault("executor-reaches-source-is-reference"));
        };
        let target_value = held(&self.values, target_word)?;
        let Value::Reference(target) = &*target_value else {
            return Err(Halt::Fault("executor-reaches-target-is-reference"));
        };
        let environment = self.environment.ok_or(Halt::Fault(
            "executor-reaches-object-environment-is-present",
        ))?;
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

    pub fn run_coerce(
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

    pub fn run_iteration_start(
        &mut self,
        data: &IterationStartData<'_>,
        operands: [Repr; 2],
        source_word: i64,
        identity_word: i64,
    ) -> Result<i64, Halt> {
        let source = held(&self.values, source_word)?;
        let Value::Collection(source) = &*source else {
            return Err(Halt::Fault("executor-iteration-source-is-collection"));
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
            .map_err(|_| Halt::Fault("executor-iteration-handle-overflow"))?;
        self.iterations.push(Some(state));
        self.iteration_sources.push(data.source.clone());
        Ok(index)
    }

    pub fn run_iteration_next(
        &mut self,
        data: &IterationNextData,
        handle: i64,
    ) -> Result<i64, Halt> {
        let flow = {
            let index = iteration_index(&mut self.iterations, handle)?;
            let state = self.iterations[index]
                .as_mut()
                .ok_or(Halt::Fault("executor-iteration-handle-is-live"))?;
            state.next(self.exec).map_err(iteration_halt)?
        };
        match flow {
            Flow::Exhausted => {
                if data.query_binder {
                    if let Some(observer) = self.observer.as_deref_mut() {
                        observer
                            .iteration_element(&data.source, data.binder, None, None, self.exec)
                            .map_err(Halt::Stop)?;
                    }
                }
                Ok(-1)
            }
            Flow::Unavailable { position } => Err(Halt::FamilyIncomplete(Box::new(
                UnavailableObservation::new(position),
            ))),
            Flow::Visit { element, position } => {
                if data.query_binder {
                    if let Some(observer) = self.observer.as_deref_mut() {
                        observer
                            .iteration_element(
                                &data.source,
                                data.binder,
                                Some(position),
                                Some(&element),
                                self.exec,
                            )
                            .map_err(Halt::Stop)?;
                    }
                }
                if data.element_boolean {
                    match element {
                        Value::Boolean(value) => Ok(i64::from(value)),
                        _ => Err(Halt::Fault("executor-iteration-boolean-element")),
                    }
                } else if data.element_integer {
                    match &element {
                        Value::Integer(_) => store(&mut self.values, self.exec, &element),
                        _ => Err(Halt::Fault("executor-iteration-integer-element")),
                    }
                } else {
                    store(&mut self.values, self.exec, &element)
                }
            }
        }
    }

    pub fn run_iteration_accumulator(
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
            .ok_or(Halt::Fault("executor-fold-accumulator-is-present"))?;
        if data.boolean {
            match accumulator {
                Value::Boolean(value) => Ok(i64::from(*value)),
                _ => Err(Halt::Fault("executor-fold-boolean-accumulator")),
            }
        } else if data.integer {
            match accumulator {
                Value::Integer(value) => analysis().to_i64(value).ok_or(Halt::Fault(
                    "executor-fold-integer-accumulator-fits-register",
                )),
                _ => Err(Halt::Fault("executor-fold-integer-accumulator")),
            }
        } else {
            store(values, exec, accumulator)
        }
    }

    pub fn run_iteration_absorb(
        &mut self,
        data: &IterationAbsorbData<'_>,
        operands: [Repr; 2],
        handle: i64,
        result_word: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let Self {
            iterations,
            iteration_sources,
            values,
            exec,
            losses,
            observer,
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
            .ok_or(Halt::Fault("executor-iteration-handle-is-live"))?
            .absorb(&spec, result, |total, summand| {
                if matches!(data.shape, IterationShape::Query(Visit::Sum)) {
                    let Some(sum) = fsl_eval::value::collections::sum_exact(
                        data.value_type,
                        total,
                        summand,
                        exec,
                    ) else {
                        return Err(Halt::Fault("executor-query-sum-type-is-exact"));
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
                                .ok_or(Halt::Fault("executor-sum-summand-is-located"))?;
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
        if let Absorbed::Exit { found } = &absorbed {
            if let Some(observer) = observer.as_deref_mut() {
                let iteration = iterations[index]
                    .as_ref()
                    .ok_or(Halt::Fault("executor-iteration-handle-is-live"))?;
                let position = iteration
                    .next
                    .checked_sub(1)
                    .ok_or(Halt::Fault("executor-iteration-stop-has-a-position"))?;
                let element = iteration
                    .source
                    .elements()
                    .get(position)
                    .ok_or(Halt::Fault("executor-iteration-stop-element-is-present"))?;
                observer
                    .quantifier_stop(
                        location,
                        iteration_sources.get(index).and_then(Option::as_ref),
                        position,
                        element,
                        *found,
                        exec,
                    )
                    .map_err(Halt::Stop)?;
            }
            iterations[index].take();
            if let Some(source) = iteration_sources.get_mut(index) {
                *source = None;
            }
        }
        if let Some(loss) = decimal_loss {
            losses.push(LocatedLoss {
                location: location.clone(),
                loss: filament_semantic_value::loss::ValueLoss::Decimal(loss),
            });
        }
        Ok(0)
    }

    pub fn run_iteration_finish(
        &mut self,
        data: &IterationFinishData<'_>,
        handle: i64,
        location: &ExpressionLocation,
    ) -> Result<i64, Halt> {
        let Self {
            iterations,
            iteration_sources,
            values,
            exec,
            observer,
            ..
        } = self;
        let index = iteration_index(iterations, handle)?;
        let state = iterations[index]
            .take()
            .ok_or(Halt::Fault("executor-iteration-handle-is-live"))?;
        let source_location = iteration_sources
            .get(index)
            .and_then(Option::as_ref)
            .cloned();
        if let Some(source) = iteration_sources.get_mut(index) {
            *source = None;
        }
        let spec = Spec::new(data.shape, data.value_type);
        let keep_origins = observer.is_some()
            && matches!(
                data.shape,
                IterationShape::Query(Visit::Filter | Visit::Map)
            );
        let finished = state
            .finish(&spec, keep_origins, exec)
            .map_err(iteration_halt)?;
        if let (Some(observer), Some(source_location), Some((indices, produced))) = (
            observer.as_deref_mut(),
            source_location,
            finished.produced.as_ref(),
        ) {
            let Value::Collection(collection) = &finished.value else {
                return Err(Halt::Fault("executor-computed-origin-result-is-collection"));
            };
            let temporary_bytes = u64::try_from(
                produced
                    .len()
                    .saturating_add(collection.elements().len())
                    .saturating_mul(std::mem::size_of::<usize>()),
            )
            .map_err(|_| continuation_capacity())?;
            let _temporary_storage = exec
                .builder()
                .reserve(temporary_bytes)
                .map_err(Halt::Stop)?;
            let mut order = Vec::new();
            order.try_reserve_exact(produced.len()).map_err(|_| {
                continuation_allocation(produced.len().saturating_mul(std::mem::size_of::<usize>()))
            })?;
            order.extend(0..produced.len());
            if matches!(
                collection.collection_type().kind(),
                CollectionKind::Set | CollectionKind::Bag
            ) {
                for index in 1..order.len() {
                    let mut cursor = index;
                    while cursor > 0 {
                        let ordering = filament_exact::compare_keys(
                            &produced[order[cursor - 1]],
                            &produced[order[cursor]],
                            exec.bounds(),
                            exec.builder(),
                        )
                        .map_err(Halt::Stop)?
                        .unwrap_or(std::cmp::Ordering::Equal);
                        if ordering != std::cmp::Ordering::Greater {
                            break;
                        }
                        order.swap(cursor - 1, cursor);
                        cursor -= 1;
                    }
                }
            }
            let mut formed_origins = Vec::new();
            formed_origins
                .try_reserve_exact(collection.elements().len())
                .map_err(|_| {
                    continuation_allocation(
                        collection
                            .elements()
                            .len()
                            .saturating_mul(std::mem::size_of::<usize>()),
                    )
                })?;
            let mut candidate_cursor = 0usize;
            for element in collection.elements() {
                let mut found = None;
                for (offset, candidate) in order[candidate_cursor..].iter().enumerate() {
                    if filament_exact::compare_keys(
                        &produced[*candidate],
                        element,
                        exec.bounds(),
                        exec.builder(),
                    )
                    .map_err(Halt::Stop)?
                        == Some(std::cmp::Ordering::Equal)
                    {
                        found = Some((candidate_cursor + offset, *candidate));
                        break;
                    }
                }
                let Some((next_cursor, produced_index)) = found else {
                    return Err(Halt::Fault("executor-computed-origin-element-found"));
                };
                candidate_cursor = next_cursor.saturating_add(1);
                let source_index = indices
                    .get(produced_index)
                    .copied()
                    .ok_or(Halt::Fault("executor-computed-origin-index-aligned"))?;
                formed_origins.push(source_index);
            }
            observer
                .computed_origins(location, &source_location, &formed_origins, exec)
                .map_err(Halt::Stop)?;
        }
        if data.result_boolean {
            match finished.value {
                Value::Boolean(value) => Ok(i64::from(value)),
                _ => Err(Halt::Fault("executor-iteration-boolean-result")),
            }
        } else if data.result_integer {
            match finished.value {
                Value::Integer(_) => store(values, exec, &finished.value),
                _ => Err(Halt::Fault("executor-iteration-integer-result")),
            }
        } else {
            store(values, exec, &finished.value)
        }
    }

    pub fn run_frame_start(&mut self, callee: &NodeKey) -> Result<i64, Halt> {
        let index = self.call_argument_occurrences.len();
        self.call_callees.push(callee.clone());
        self.call_argument_occurrences.push(Vec::new());
        self.call_slots.push(Vec::new());
        self.call_frame_open.push(true);
        Ok(i64::try_from(index).unwrap_or(i64::MAX))
    }

    pub fn run_frame_argument(
        &mut self,
        record: &OperandRecord<FrameArgumentData>,
        frame_word: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let OperandRecord { data, meta } = record;
        let index =
            usize::try_from(frame_word).map_err(|_| Halt::Fault("executor-call-frame-index"))?;
        if self.call_frame_open.get(index) != Some(&true) {
            return Err(Halt::Fault("executor-call-frame-index"));
        }
        let argument = scalar_operand(
            meta.operands,
            &self.values,
            (value_word, 1),
            (data.boolean, data.integer),
        )?;
        let slot = if data.target_boolean {
            match argument.get() {
                Value::Boolean(value) => i64::from(*value),
                _ => return Err(Halt::Fault("executor-call-boolean-argument-kind")),
            }
        } else if data.target_integer {
            match argument.get() {
                Value::Integer(value) => analysis()
                    .to_i64(value)
                    .ok_or(Halt::Fault("executor-call-integer-argument-fits"))?,
                _ => return Err(Halt::Fault("executor-call-integer-argument-kind")),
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
            .ok_or(Halt::Fault("executor-call-frame-index"))?
            .push(occurrences);
        self.call_slots
            .get_mut(index)
            .ok_or(Halt::Fault("executor-call-frame-index"))?
            .push(slot);
        Ok(0)
    }

    /// Borrow the checked argument words for a call frame.
    ///
    /// The returned slice is the frame's mutable argument storage. A backend
    /// that needs an immediate process-local dispatch word can use
    /// [`Self::run_frame_address`].
    pub fn run_frame_words(&mut self, frame_word: i64) -> Result<&mut [i64], Halt> {
        frame_slots_mut(&mut self.call_slots, &self.call_frame_open, frame_word)
    }

    /// Return the checked argument storage address for immediate backend dispatch.
    ///
    /// The address is process-local and remains valid only while this frame's
    /// argument storage remains live and unchanged. An empty frame's returned
    /// address must not be dereferenced. The address is not a portable plan
    /// value and must not be serialized or retained after the frame is closed.
    ///
    /// # Errors
    /// Returns a fault for an invalid frame index or an address that does not
    /// fit the executor's signed runtime word.
    #[implements("FR-1059-AC-11")]
    pub fn run_frame_address(&mut self, frame_word: i64) -> Result<i64, Halt> {
        frame_address_word(&mut self.call_slots, &self.call_frame_open, frame_word)
    }

    pub(crate) fn frame_word(&self, frame: i64, position: usize) -> Option<i64> {
        let index = usize::try_from(frame).ok()?;
        self.call_slots.get(index)?.get(position).copied()
    }

    pub fn run_continuation_start(&mut self, count_word: i64) -> Result<i64, Halt> {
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

    pub fn run_continuation_store(
        &mut self,
        slot_index: usize,
        continuation_word: i64,
        value_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(continuation_word)
            .map_err(|_| Halt::Fault("executor-continuation-index"))?;
        let slot = self
            .continuations
            .get_mut(index)
            .and_then(|record| record.slots.get_mut(slot_index))
            .ok_or(Halt::Fault("executor-continuation-slot-present"))?;
        *slot = value_word;
        Ok(0)
    }

    pub fn run_continuation_load(
        &mut self,
        slot_index: usize,
        continuation_word: i64,
    ) -> Result<i64, Halt> {
        let index = usize::try_from(continuation_word)
            .map_err(|_| Halt::Fault("executor-continuation-index"))?;
        self.continuations
            .get(index)
            .and_then(|record| record.slots.get(slot_index))
            .copied()
            .ok_or(Halt::Fault("executor-continuation-slot-present"))
    }

    #[implements("FR-1056-AC-3")]
    pub fn leave_frame(&mut self, frame: i64) -> Result<i64, Halt> {
        let index = usize::try_from(frame).map_err(|_| Halt::Fault("executor-call-frame-index"))?;
        let opened = self.leave_innermost()?;
        if opened != index {
            return Err(Halt::Fault("executor-call-frame-stack-matches"));
        }
        Ok(0)
    }

    /// Release the latest continuation and the activations it owns.
    #[implements("FR-1056-AC-3")]
    pub fn release_continuation(&mut self, index: i64) -> Result<i64, Halt> {
        let index =
            usize::try_from(index).map_err(|_| Halt::Fault("executor-continuation-index"))?;
        if self.continuations.len().checked_sub(1) != Some(index) {
            return Err(Halt::Fault("executor-continuation-is-innermost"));
        }
        let base_call_depth = self.continuations[index].base_call_depth;
        if base_call_depth > self.call_frames.len() {
            return Err(Halt::Fault("executor-continuation-call-depth-is-valid"));
        }
        while self.call_frames.len() > base_call_depth {
            self.leave_innermost()?;
        }
        self.continuations.pop();
        Ok(0)
    }
}

fn frame_slots_mut<'a>(
    call_slots: &'a mut [Vec<i64>],
    call_frame_open: &[bool],
    frame_word: i64,
) -> Result<&'a mut [i64], Halt> {
    let index =
        usize::try_from(frame_word).map_err(|_| Halt::Fault("executor-call-frame-index"))?;
    if call_frame_open.get(index) != Some(&true) {
        return Err(Halt::Fault("executor-call-frame-index"));
    }
    call_slots
        .get_mut(index)
        .map(Vec::as_mut_slice)
        .ok_or(Halt::Fault("executor-call-frame-index"))
}

fn frame_address_word(
    call_slots: &mut [Vec<i64>],
    call_frame_open: &[bool],
    frame_word: i64,
) -> Result<i64, Halt> {
    let slots = frame_slots_mut(call_slots, call_frame_open, frame_word)?;
    address_word(slots.as_mut_ptr() as usize)
}

fn address_word(address: usize) -> Result<i64, Halt> {
    i64::try_from(address).map_err(|_| Halt::Fault("executor-call-frame-address"))
}

#[cfg(test)]
mod backend_conformance {
    use super::*;
    use filament_exact::{
        Cancel, CancelCause, EffectiveId, NodeKey, ObjectId, OriginalDeclarationKey, PathSegment,
        StorageBudget, StorageClass, UniverseId,
    };
    use ix_trace_rs::trace;

    #[trace("FR-1059-AC-11")]
    #[test]
    fn frame_address_is_the_checked_frame_words_address() {
        let limits = filament_exact::ValueLimits {
            integer_bits: 128,
            decimal_digits: 128,
            scale_expansion: 128,
            text_input_bytes: 4096,
            text_scalars: 4096,
            normalized_scalars: 4096,
            unit_edges: 16,
            value_occurrences: 4096,
        };
        let bounds = Bounds::new(limits, Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
        let callee = NodeKey::construct(
            "example".into(),
            vec![PathSegment::Text("callee".into())],
            1,
            &bounds,
            &storage,
        )
        .expect("the frame callee is valid");
        let mut context = EvalContext::route_root_with_owner(&bounds, storage);
        let types = TypeEnvironment::default();
        let mut executor = Executor::begin(&mut context, &types, None, None, 0, 16);

        let frame = executor
            .run_frame_start(&callee)
            .unwrap_or_else(|_| panic!("frame starts"));
        let argument = OperandRecord {
            data: FrameArgumentData {
                boolean: false,
                integer: true,
                target_boolean: false,
                target_integer: true,
                count_occurrence: true,
            },
            meta: OperandMeta {
                operands: [Repr::Handle, Repr::Register],
                location: ExpressionLocation::at(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                    &[],
                ),
                sites: [None, None],
            },
        };
        executor
            .run_frame_argument(&argument, frame, 37)
            .unwrap_or_else(|_| panic!("frame argument is admitted"));
        let expected = executor
            .run_frame_words(frame)
            .unwrap_or_else(|_| panic!("frame words are live"))
            .as_mut_ptr() as usize;
        assert!(matches!(
            executor.run_frame_address(frame),
            Ok(address) if usize::try_from(address) == Ok(expected)
        ));
        assert!(matches!(
            executor.run_frame_address(-1),
            Err(Halt::Fault("executor-call-frame-index"))
        ));
        assert!(matches!(
            executor.run_frame_address(1),
            Err(Halt::Fault("executor-call-frame-index"))
        ));

        executor
            .enter_frame(frame)
            .unwrap_or_else(|_| panic!("frame enters"));
        executor
            .leave_frame(frame)
            .unwrap_or_else(|_| panic!("frame closes"));
        assert!(matches!(
            executor.run_frame_address(frame),
            Err(Halt::Fault("executor-call-frame-index"))
        ));

        let empty_frame = executor
            .run_frame_start(&callee)
            .unwrap_or_else(|_| panic!("frame starts"));
        assert!(executor.run_frame_address(empty_frame).is_ok());
    }

    #[cfg(target_pointer_width = "64")]
    #[trace("FR-1059-AC-11")]
    #[test]
    fn frame_address_refuses_when_the_pointer_does_not_fit_the_runtime_word() {
        assert!(matches!(
            address_word(usize::MAX),
            Err(Halt::Fault("executor-call-frame-address"))
        ));
    }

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

    #[trace("FR-1077-AC-1", "FR-1077-AC-3")]
    #[test]
    fn named_population_members_keep_canonical_polls() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock};

        let limits = filament_exact::ValueLimits {
            integer_bits: 128,
            decimal_digits: 128,
            scale_expansion: 128,
            text_input_bytes: 4096,
            text_scalars: 4096,
            normalized_scalars: 4096,
            unit_edges: 16,
            value_occurrences: 4096,
        };
        let bounds = Bounds::new(limits, Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 24);
        let types = TypeEnvironment::default();
        let node = |name: &str| {
            NodeKey::construct(
                "example".into(),
                vec![PathSegment::Text(name.into())],
                1,
                &bounds,
                &storage,
            )
            .unwrap()
        };
        let universe = UniverseId::construct(node("root"), &bounds, &storage).unwrap();
        let effective = |name: &str| {
            let original =
                OriginalDeclarationKey::construct("example".into(), name.into(), &bounds, &storage)
                    .unwrap();
            EffectiveId::construct(None, original, &bounds, &storage).unwrap()
        };
        let target = effective("target");
        let other = effective("other");
        let rows: Vec<_> = (0..4096)
            .map(|position| {
                let object =
                    ObjectId::construct(format!("object-{position:04}"), &bounds, &storage)
                        .unwrap();
                let object_type = if position % 3 == 0 { &target } else { &other };
                ObjectReference::construct(
                    universe.clone(),
                    object_type.clone(),
                    object,
                    &bounds,
                    &storage,
                )
                .unwrap()
            })
            .collect();
        let expected: Vec<_> = rows.iter().step_by(3).collect();
        let assert_members = |actual: Vec<Value>| {
            let actual: Vec<_> = actual
                .iter()
                .map(|value| match value {
                    Value::Reference(reference) => reference,
                    _ => panic!("population contains a non-reference"),
                })
                .collect();
            assert_eq!(actual, expected);
        };
        let select =
            |rows, bounds| select_named_population_members(rows, &target, &types, bounds, &storage);
        assert_members(select(&rows, &bounds).unwrap());
        assert!(select(&[], &bounds).unwrap().is_empty());

        let run = |rows: &[ObjectReference], stop_at: Option<usize>| {
            let owner = std::thread::current().id();
            let held = Arc::new(OnceLock::<Cancel>::new());
            let polls = Arc::new(AtomicUsize::new(0));
            let counted = Arc::clone(&polls);
            let observed = Arc::downgrade(&held);
            let baseline_live = storage.live();
            let budget = storage.clone();
            let cancel = Cancel::observing(move || {
                assert_eq!(std::thread::current().id(), owner);
                assert_eq!(budget.live(), baseline_live);
                let poll = counted.fetch_add(1, Ordering::SeqCst) + 1;
                if stop_at == Some(poll) {
                    observed
                        .upgrade()
                        .unwrap()
                        .get()
                        .unwrap()
                        .cancel(CancelCause::Requested);
                }
            });
            assert!(held.set(cancel.clone()).is_ok());
            let observed_bounds = Bounds::new(limits, cancel);
            let result =
                select_named_population_members(rows, &target, &types, &observed_bounds, &storage);
            (result, polls.load(Ordering::SeqCst))
        };
        let (_, first_row_polls) = run(&rows[..1], None);
        let (_, second_row_polls) = run(&rows[..2], None);
        let mid_second_row = first_row_polls + 2;
        assert!(
            mid_second_row < second_row_polls,
            "stop falls inside conformance"
        );
        for lanes in [2, 4] {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(lanes)
                .build()
                .unwrap();
            let (stopped, polls) = pool.install(|| run(&rows, Some(mid_second_row)));
            assert!(matches!(
                stopped,
                Err(Stop::Cancelled {
                    cause: CancelCause::Requested
                })
            ));
            assert_eq!(polls, mid_second_row);
        }
    }
}
