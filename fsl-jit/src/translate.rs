// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-560, FR-561, FR-562: the translator from the checked representation of
//! one function to a Cranelift function.
//!
//! Checked bounded integers use machine registers only when their complete
//! interval image fits. Unbounded or wide values use exact-value handles and
//! the same kernel operations and charges as the interpreter.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{types, AbiParam, Block, InstBuilder, MemFlagsData, Value as Clif};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITModule;
use cranelift_module::{FuncId, Module};
use filament_checked::integer_division::AdmittedIntegerDivision;
use filament_checked::key::DeclarationKey;
use filament_checked::node::{
    Arithmetic, Connective, IntegerDivisionOperator, NodeKind, OrderedKind, RecordField,
    RecordSlot, Visit,
};
use filament_checked::CheckedNode;
use filament_exact::{
    ArithmeticOperator, CardinalityBound, CollectionKind, CollectionType, DecimalType,
    DivisionMember, DivisionProfile, Integer, IntegerDomain, IntegerInterval, Meter,
    NativeIntegerInterval, NativeIntegerOperation, NativeIntegerPlan, NodeKey, OrderingOperator,
    Outcome, RationalDomain, ScalarLimits, Value, ValueType,
};
use filament_semantic_value::declaration::CheckedEquality;
use filament_semantic_value::declaration::EqualityOperand;
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::execution::{PrepareFailure, PrepareMeter};
use fsl_semantics::CheckedGraph;
use ix_trace_rs::implements;

use crate::exec::{Shim, Signature, ARGUMENTS_OFFSET, FAILED_OFFSET, RESULT_OFFSET};
use crate::prepared::fault;
use fsl_eval::execution::coverage::{first_outside_body, OutsideCoverage as Outside};
use fsl_eval::value::collections::Shape as IterationShape;

/// Deepest expression this backend translates. Translation recurses on the
/// host stack; a deeper tree is listed unsupported and the interpreter, which
/// evaluates without host recursion, runs it.
const MAX_DEPTH: usize = 192;

mod integer_division;
pub(crate) use integer_division::divide;
use integer_division::division_interval;
/// What one shim call computes.
pub(crate) enum OpKind {
    /// Charge a native operation before generated machine code computes it.
    ChargeNative(NativeCharge),
    /// An exact literal stored in the per-call value table.
    Literal(Value),
    /// Materialize a register integer as an exact-value-table handle.
    MaterializeInteger,
    PopulationObjects {
        population: DeclarationKey,
        value_type: ValueType,
    },
    NamedAllInstances {
        population: DeclarationKey,
        members: Vec<filament_exact::EffectiveId>,
        value_type: ValueType,
    },
    Arithmetic(Arithmetic),
    Rational {
        operator: ArithmeticOperator,
        domain: RationalDomain,
    },
    RationalNegate(RationalDomain),
    Decimal {
        operator: ArithmeticOperator,
        target: DecimalType,
    },
    DecimalNegate(DecimalType),
    Size,
    Field {
        field: RecordField,
        optional: bool,
        value_type: ValueType,
    },
    Contains {
        item_boolean: bool,
        item_integer: bool,
    },
    BuildStart,
    BuildValue {
        boolean: bool,
        integer: bool,
    },
    ChargeElement,
    BuildRecord {
        declaration: NodeKey,
        slots: Vec<RecordSlot<filament_checked::node::NodeId>>,
    },
    BuildTuple {
        declaration: NodeKey,
    },
    BuildCollection {
        collection_type: CollectionType,
    },
    TupleProject {
        declaration: NodeKey,
        position: usize,
    },
    Index,
    DropFirst,
    RemoveOne {
        item_boolean: bool,
        item_integer: bool,
    },
    Flatten {
        result_type: ValueType,
    },
    ConvertCollection {
        target: CollectionType,
    },
    ConvertDecimal {
        target: DecimalType,
    },
    ConvertText {
        target: ValueType,
    },
    /// Convert an equality operand using the checked equality's conversion.
    ConvertScalar {
        operand: EqualityOperand,
        source_boolean: bool,
        source_integer: bool,
        integer_result: bool,
    },
    IterationStart {
        shape: IterationShape,
        value_type: ValueType,
        only_source_filter: bool,
        reduce: bool,
        has_identity: bool,
        identity_boolean: bool,
        identity_integer: bool,
    },
    IterationNext {
        shape: IterationShape,
        value_type: ValueType,
        only_source_filter: bool,
        element_boolean: bool,
        element_integer: bool,
    },
    IterationAccumulator {
        boolean: bool,
        integer: bool,
    },
    IterationAbsorb {
        shape: IterationShape,
        value_type: ValueType,
        only_source_filter: bool,
        result_boolean: bool,
        result_integer: bool,
    },
    IterationFinish {
        shape: IterationShape,
        value_type: ValueType,
        only_source_filter: bool,
        result_boolean: bool,
        result_integer: bool,
    },
    Negate,
    Divide {
        operator: IntegerDivisionOperator,
        selection: Option<AdmittedIntegerDivision>,
    },
    ExactDivide(RationalDomain),
    Order {
        operator: OrderingOperator,
        kind: OrderedKind,
    },
    Coerce(IntegerInterval),
    /// `=` or `!=` (the checked equality), over operands carried as
    /// Booleans (`true`) or Integers (`false`).
    Equality {
        checked: Box<CheckedEquality>,
        left_boolean: bool,
        left_integer: bool,
        right_boolean: bool,
        right_integer: bool,
    },
    Not,
    /// The `boolean.result-retain` charge of a connective's result.
    Retain,
    /// The `function.call` charge of a call.
    ChargeCall,
    FrameStart,
    FrameArgument {
        boolean: bool,
        integer: bool,
        target_boolean: bool,
        target_integer: bool,
        count_occurrence: bool,
    },
    FrameEnter,
    FrameAddress,
    ContinuationStart,
    ContinuationStore {
        slot: usize,
    },
    ContinuationLoad {
        slot: usize,
    },
    ContinuationRelease,
    FrameLeave,
}

/// The exact meter schedule for a fast-path operation.
#[derive(Clone, Copy)]
pub(crate) enum NativeCharge {
    /// Checked arithmetic with the interpreter's native meter schedule.
    Arithmetic {
        plan: NativeIntegerPlan,
        unary: bool,
    },
}

/// How a generated 64-bit operand is represented at a shim boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Repr {
    /// A Boolean or a checked bounded Integer in a machine register.
    Register,
    /// An index into the call-local exact value table.
    Handle,
}

/// One kernel operation of a translated function and where it is.
pub(crate) struct Op {
    pub(crate) kind: OpKind,
    pub(crate) operands: [Repr; 2],
    pub(crate) location: ExpressionLocation,
}

/// The register representation of a checked value: a Boolean (`0` or `1`),
/// a proven bounded integer, or an exact-value handle.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Ty {
    Boolean,
    Int(i128, i128),
    /// A value carried by an exact-value-table handle.
    Opaque,
}

impl Ty {
    fn repr(self) -> Repr {
        match self {
            Self::Boolean | Self::Int(..) => Repr::Register,
            Self::Opaque => Repr::Handle,
        }
    }
}

fn fits_i64((low, high): (i128, i128)) -> bool {
    low >= i128::from(i64::MIN) && high <= i128::from(i64::MAX)
}

#[implements("FR-560-AC-2")]
fn same_register_type(left: Ty, right: Ty) -> bool {
    matches!(
        (left, right),
        (Ty::Boolean, Ty::Boolean) | (Ty::Int(..) | Ty::Opaque, Ty::Int(..) | Ty::Opaque)
    )
}

/// What an entry was translated to.
pub(crate) struct Translated {
    /// The `extern "C" fn(*const EntryFrame) -> u32` trampoline of the entry.
    pub(crate) id: FuncId,
    pub(crate) result_is_boolean: bool,
    pub(crate) result_is_integer: bool,
    /// The signature the translator declared for the trampoline.
    pub(crate) signature: Signature,
}

/// Why a function was not translated.
pub(crate) enum Failure {
    /// The function holds a construct this backend does not translate.
    Unsupported(Outside),
    /// `prepare` stops (a limit, the handle, or a backend invariant).
    Prepare(PrepareFailure),
}

impl From<PrepareFailure> for Failure {
    fn from(failure: PrepareFailure) -> Self {
        Self::Prepare(failure)
    }
}

fn untranslated(node: CheckedNode<'_>) -> Outside {
    let form = match node.kind() {
        NodeKind::Local(_) => "name",
        NodeKind::Literal(_) => "literal",
        NodeKind::Let { .. } => "let",
        NodeKind::If { .. } => "if",
        NodeKind::Call { .. } | NodeKind::ImportedCall { .. } | NodeKind::Dispatch { .. } => "call",
        _ => "operator",
    };
    Outside {
        construct: filament_eval::UntranslatableConstruct::ExpressionForm(form.to_owned()),
        location: node.location().clone(),
    }
}

/// The register representation and any proven machine-width interval.
#[implements("FR-560-AC-2")]
pub(crate) fn type_of(value_type: &ValueType) -> Option<Ty> {
    match value_type {
        ValueType::Boolean => Some(Ty::Boolean),
        ValueType::Integer => Some(Ty::Opaque),
        ValueType::Int(interval) => {
            let bound = |value: &Integer| {
                value.to_string().parse::<i128>().unwrap_or_else(|_| {
                    if value.is_negative() {
                        i128::MIN
                    } else {
                        i128::MAX
                    }
                })
            };
            let (lo, hi) = (bound(interval.lower()), bound(interval.upper()));
            Some(if fits_i64((lo, hi)) {
                Ty::Int(lo, hi)
            } else {
                Ty::Opaque
            })
        }
        ValueType::Rational(_)
        | ValueType::Decimal(_)
        | ValueType::Text(_)
        | ValueType::Reference(_)
        | ValueType::Composite(_)
        | ValueType::Collection(_)
        | ValueType::Option(_) => Some(Ty::Opaque),
        _ => None,
    }
}

/// A parameter's Boolean word or exact-value handle representation.
/// `None` means the backend does not carry that type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegisterKind {
    Boolean,
    Integer,
    ExactValue,
}

pub(crate) fn register_kind(value_type: &ValueType) -> Option<RegisterKind> {
    match type_of(value_type)? {
        Ty::Boolean => Some(RegisterKind::Boolean),
        Ty::Int(..) => Some(RegisterKind::Integer),
        Ty::Opaque => Some(RegisterKind::ExactValue),
    }
}

/// `value` as a signed 64-bit integer, when it fits.
pub(crate) fn integer_to_i64(value: &Integer) -> Option<i64> {
    let magnitude = if value.is_negative() {
        value.neg().to_u64()?
    } else {
        value.to_u64()?
    };
    let wide = i128::from(magnitude);
    i64::try_from(if value.is_negative() { -wide } else { wide }).ok()
}

fn native_interval((low, high): (i128, i128)) -> Result<NativeIntegerInterval, PrepareFailure> {
    NativeIntegerInterval::new(low, high).map_err(|_| fault("jit-native-interval-is-ordered"))
}

#[implements("FR-1056-AC-1")]
fn contains_call(root: CheckedNode<'_>) -> bool {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if matches!(node.kind(), NodeKind::Call { .. }) {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

enum State {
    Declared(FuncId, Ty),
    Done(FuncId, Ty),
    Unsupported,
}

struct FunctionCompileFrame<'a> {
    index: usize,
    id: FuncId,
    result_ty: Ty,
    parameters: Vec<Option<Ty>>,
    body: CheckedNode<'a>,
    calls: Vec<(usize, CheckedNode<'a>)>,
    next_call: usize,
}

#[derive(Clone, Copy)]
struct ArithmeticContinuationStep<'a> {
    node: CheckedNode<'a>,
    operator: Arithmetic,
    pending: CheckedNode<'a>,
}

/// Values completed while evaluating one checked node. A recursive call can
/// suspend the active parent chain; these values are the live operands the
/// generated continuations must carry forward instead of evaluating twice.
#[derive(Clone, Copy)]
enum EvaluationFrameKind {
    Node,
    IterationDriver,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum EvaluationStateKind {
    Builder,
    Iteration,
}

#[derive(Clone)]
struct EvaluationFrame {
    node: filament_checked::node::NodeId,
    tail_position: bool,
    kind: EvaluationFrameKind,
    state: Vec<(EvaluationStateKind, Clif)>,
    prepared: Vec<filament_checked::node::NodeId>,
    completed: Vec<(filament_checked::node::NodeId, Clif, Ty)>,
}

/// The translator of one prepared value: the functions it has translated, the
/// operation table their shim calls index, and the prepare meter.
pub(crate) struct Compiler<'a, 'm> {
    module: &'a mut JITModule,
    shim: FuncId,
    graph: &'a CheckedGraph,
    coverage: &'a fsl_eval::execution::BackendCoverage,
    ops: &'a mut Vec<Op>,
    meter: &'a mut PrepareMeter<'m>,
    state: HashMap<usize, State>,
    recursive_group: HashMap<usize, usize>,
    analyzed_functions: HashSet<usize>,
    identity_continuation: Option<FuncId>,
}

struct Emitter<'a, 'b, 'm> {
    builder: FunctionBuilder<'b>,
    module: &'a mut JITModule,
    graph: &'a CheckedGraph,
    shim: FuncId,
    context: Clif,
    exit: Block,
    ops: &'a mut Vec<Op>,
    state: &'a HashMap<usize, State>,
    current_function: usize,
    current_recursive: bool,
    recursive_group: &'a HashMap<usize, usize>,
    identity_continuation: Option<FuncId>,
    iteration_driver: Option<FuncId>,
    return_function: Option<Clif>,
    return_data: Option<Clif>,
    slots: HashMap<usize, (Clif, Ty)>,
    evaluation_frames: Vec<EvaluationFrame>,
    resume_states: HashMap<(filament_checked::node::NodeId, EvaluationStateKind), Clif>,
    resume_prepared: HashSet<(
        filament_checked::node::NodeId,
        filament_checked::node::NodeId,
    )>,
    /// Direct child values supplied by a suspended parent continuation.
    resume_values: Vec<(filament_checked::node::NodeId, Clif, Ty, bool)>,
    last_emitted: Option<(filament_checked::node::NodeId, bool)>,
    meter: &'a mut PrepareMeter<'m>,
    terminated: bool,
    /// A backend invariant a code-generation step could not uphold.
    refused: Option<&'static str>,
}

impl<'a, 'm> Compiler<'a, 'm> {
    pub(crate) fn new(
        module: &'a mut JITModule,
        shim: &Shim,
        graph: &'a CheckedGraph,
        coverage: &'a fsl_eval::execution::BackendCoverage,
        ops: &'a mut Vec<Op>,
        meter: &'a mut PrepareMeter<'m>,
    ) -> Self {
        Self {
            module,
            shim: shim.id(),
            graph,
            coverage,
            ops,
            meter,
            state: HashMap::new(),
            recursive_group: HashMap::new(),
            analyzed_functions: HashSet::new(),
            identity_continuation: None,
        }
    }

    /// The index of the function whose identity is `identity`.
    pub(crate) fn index_of(&self, identity: &filament_exact::NodeKey) -> Option<usize> {
        (0..)
            .map_while(|index| self.graph.function_identity_at(index))
            .position(|candidate| candidate == *identity)
    }

    /// Translate the function at `index` and its callees, then the entry
    /// trampoline that adapts it to the one entry signature (FR-568).
    pub(crate) fn entry(&mut self, index: usize) -> Result<Translated, Failure> {
        self.ensure_identity_continuation()?;
        let (block, ty) = self.function(index)?;
        let recursive = self.recursive_group.contains_key(&index);
        self.entry_for(index, block, ty, recursive)
    }

    #[implements("FR-1056-AC-2")]
    fn ensure_identity_continuation(&mut self) -> Result<FuncId, Failure> {
        if let Some(id) = self.identity_continuation {
            return Ok(id);
        }
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.push(AbiParam::new(pointer));
        signature.params.push(AbiParam::new(types::I64));
        signature.params.push(AbiParam::new(pointer));
        signature.params.push(AbiParam::new(pointer));
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-identity-continuation"))?;
        let mut context = module.make_context();
        context.func.signature = signature;
        let frontend = module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let result = builder.block_params(entry)[1];
            builder.ins().return_(&[result]);
            builder.seal_all_blocks();
            builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-identity-continuation"))?;
        module.clear_context(&mut context);
        self.identity_continuation = Some(id);
        Ok(id)
    }

    /// Translate a state clause body with no bound inputs. Clause callers only
    /// use this route after coverage analysis proves that the implicit `self`
    /// and all other clause bindings are absent from the expression.
    pub(crate) fn clause_entry(
        &mut self,
        index: usize,
        parameters: &[Option<Ty>],
        body: CheckedNode<'_>,
    ) -> Result<Translated, Failure> {
        self.ensure_identity_continuation()?;
        let mut pending = vec![body];
        while let Some(node) = pending.pop() {
            if let NodeKind::Call {
                function: callee, ..
            } = node.kind()
            {
                match self.function(*callee) {
                    Ok(_) => {}
                    Err(Failure::Unsupported(_)) => {
                        let key = self
                            .graph
                            .node_key(node)
                            .ok_or_else(|| fault("jit-call-site-has-node-key"))?;
                        return Err(Failure::Unsupported(Outside {
                            construct: filament_eval::UntranslatableConstruct::Operation(
                                key.clone(),
                            ),
                            location: node.location().clone(),
                        }));
                    }
                    Err(other) => return Err(other),
                }
            }
            pending.extend(node.children().into_iter().rev());
        }
        let (block, ty) = self.build(index, parameters, body)?;
        self.entry_for(index, block, ty, false)
    }

    #[implements("FR-1056-AC-2")]
    fn entry_for(
        &mut self,
        index: usize,
        block: FuncId,
        ty: Ty,
        recursive: bool,
    ) -> Result<Translated, Failure> {
        let pointer = self.module.target_config().pointer_type();
        let mut signature = self.module.make_signature();
        signature.params.push(AbiParam::new(pointer));
        signature.returns.push(AbiParam::new(types::I32));
        let id = self
            .module
            .declare_function(
                &format!("qsl_entry_{index}"),
                cranelift_module::Linkage::Export,
                &signature,
            )
            .map_err(|_| fault("jit-declare-entry"))?;
        let frontend = self.module.target_config();
        let mut context = self.module.make_context();
        let recorded = Signature::of(&signature, pointer);
        context.func.signature = signature;
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let body = builder.create_block();
            builder.append_block_params_for_function_params(body);
            builder.switch_to_block(body);
            let frame = builder.block_params(body)[0];
            let flags = MemFlagsData::trusted();
            let arguments = builder.ins().load(pointer, flags, frame, ARGUMENTS_OFFSET);
            let callee = self.module.declare_func_in_func(block, builder.func);
            let call = if recursive {
                let identity = self
                    .identity_continuation
                    .ok_or_else(|| fault("jit-identity-continuation-present"))?;
                let identity_ref = self.module.declare_func_in_func(identity, builder.func);
                let return_function = builder.ins().func_addr(pointer, identity_ref);
                let return_data = builder.ins().iconst(pointer, 0);
                builder
                    .ins()
                    .call(callee, &[frame, arguments, return_function, return_data])
            } else {
                builder.ins().call(callee, &[frame, arguments])
            };
            let result = builder.inst_results(call)[0];
            builder.ins().store(flags, result, frame, RESULT_OFFSET);
            let failed = builder.ins().load(types::I64, flags, frame, FAILED_OFFSET);
            let status = builder.ins().ireduce(types::I32, failed);
            builder.ins().return_(&[status]);
            builder.seal_all_blocks();
            builder.finalize(frontend);
        }
        self.module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-entry"))?;
        self.module.clear_context(&mut context);
        Ok(Translated {
            id,
            result_is_boolean: ty == Ty::Boolean,
            result_is_integer: matches!(ty, Ty::Int(..)),
            signature: recorded,
        })
    }

    /// Translate the function at `index` (once) after the functions it calls.
    #[implements("FR-1056-AC-2")]
    #[implements("FR-560-AC-2")]
    fn function(&mut self, index: usize) -> Result<(FuncId, Ty), Failure> {
        match self.state.get(&index) {
            Some(State::Declared(id, ty)) | Some(State::Done(id, ty)) => {
                return Ok((*id, *ty));
            }
            Some(State::Unsupported) => return Err(self.placeholder(index)),
            None => self.ensure_recursive_groups(index)?,
        }
        let Some(first) = self.prepare_function(index)? else {
            return Err(self.placeholder(index));
        };
        let mut stack = vec![first];
        while let Some(action) = stack.last().map(|frame| {
            if let Some((callee, site)) = frame.calls.get(frame.next_call) {
                (frame.index, Some((*callee, *site)))
            } else {
                (frame.index, None)
            }
        }) {
            let (current, next_call) = action;
            if let Some((callee, site)) = next_call {
                match self.state.get(&callee) {
                    Some(State::Declared(..) | State::Done(..)) => {
                        if let Some(frame) = stack.last_mut() {
                            frame.next_call += 1;
                        }
                    }
                    Some(State::Unsupported) => {
                        let outside = self.unsupported_call(site)?;
                        let Some(frame) = stack.pop() else {
                            return Err(fault("jit-function-compile-stack-present").into());
                        };
                        self.define_stub(
                            frame.id,
                            self.recursive_group.contains_key(&frame.index),
                        )?;
                        self.state.insert(frame.index, State::Unsupported);
                        if current == index {
                            return Err(Failure::Unsupported(outside));
                        }
                    }
                    None => match self.prepare_function(callee) {
                        Ok(Some(frame)) => stack.push(frame),
                        Ok(None) => {}
                        Err(Failure::Unsupported(_)) => {}
                        Err(other) => return Err(other),
                    },
                }
            } else {
                let Some(frame) = stack.pop() else {
                    return Err(fault("jit-function-compile-stack-present").into());
                };
                let recursive = self.recursive_group.contains_key(&frame.index);
                match self.build_declared(
                    frame.index,
                    frame.id,
                    &frame.parameters,
                    frame.body,
                    recursive,
                ) {
                    // A function outside a recursive group is built after its
                    // callees and called only once built, so the type its body
                    // emitted is the one callers see. A recursive-group member
                    // is called while still declared, so its body must emit
                    // exactly the declared type.
                    Ok(result_ty) if !recursive || result_ty == frame.result_ty => {
                        self.state
                            .insert(frame.index, State::Done(frame.id, result_ty));
                    }
                    Ok(_) => return Err(fault("jit-function-result-type-matches").into()),
                    Err(Failure::Unsupported(outside)) => {
                        self.define_stub(
                            frame.id,
                            self.recursive_group.contains_key(&frame.index),
                        )?;
                        self.state.insert(frame.index, State::Unsupported);
                        if frame.index == index {
                            return Err(Failure::Unsupported(outside));
                        }
                    }
                    Err(other) => return Err(other),
                }
            }
        }
        match self.state.get(&index) {
            Some(State::Done(id, ty)) => Ok((*id, *ty)),
            Some(State::Unsupported) => Err(self.placeholder(index)),
            Some(State::Declared(..)) | None => Err(fault("jit-function-compile-completed").into()),
        }
    }

    #[implements("FR-1056-AC-2")]
    fn ensure_recursive_groups(&mut self, root: usize) -> Result<(), Failure> {
        if self.analyzed_functions.contains(&root) {
            return Ok(());
        }

        let mut edges = HashMap::<usize, Vec<usize>>::new();
        let mut nodes = Vec::new();
        let mut pending = vec![root];
        while let Some(index) = pending.pop() {
            if self.analyzed_functions.contains(&index) || edges.contains_key(&index) {
                continue;
            }
            let Some(function) = self.graph.function_state(index) else {
                return Err(fault("jit-function-index").into());
            };
            let mut calls = Vec::new();
            let mut body_pending = vec![function.body()];
            while let Some(node) = body_pending.pop() {
                self.meter.charge_node()?;
                if let NodeKind::Call {
                    function: callee, ..
                } = node.kind()
                {
                    calls.push(*callee);
                    pending.push(*callee);
                }
                body_pending.extend(node.children().into_iter().rev());
            }
            edges.insert(index, calls);
            nodes.push(index);
        }

        let node_set: HashSet<usize> = nodes.iter().copied().collect();
        let mut visited = HashSet::new();
        let mut finish_order = Vec::with_capacity(nodes.len());
        for start in nodes.iter().copied() {
            if !visited.insert(start) {
                continue;
            }
            let mut stack = vec![(start, 0usize)];
            loop {
                let Some((node, next_edge)) = stack.last_mut() else {
                    break;
                };
                let successors = edges.get(node).map_or(&[][..], Vec::as_slice);
                if *next_edge < successors.len() {
                    let successor = successors[*next_edge];
                    *next_edge += 1;
                    if node_set.contains(&successor) && visited.insert(successor) {
                        stack.push((successor, 0));
                    }
                } else if let Some((finished, _)) = stack.pop() {
                    finish_order.push(finished);
                }
            }
        }

        let mut reverse = HashMap::<usize, Vec<usize>>::new();
        for &node in &nodes {
            reverse.entry(node).or_default();
        }
        for (&caller, callees) in &edges {
            for &callee in callees {
                if node_set.contains(&callee) {
                    reverse.entry(callee).or_default().push(caller);
                }
            }
        }

        let mut assigned = HashSet::new();
        for start in finish_order.into_iter().rev() {
            if !assigned.insert(start) {
                continue;
            }
            let mut component = Vec::new();
            let mut stack = vec![start];
            while let Some(node) = stack.pop() {
                component.push(node);
                if let Some(predecessors) = reverse.get(&node) {
                    for &predecessor in predecessors {
                        if assigned.insert(predecessor) {
                            stack.push(predecessor);
                        }
                    }
                }
            }
            let self_recursive = component.len() == 1
                && edges
                    .get(&start)
                    .is_some_and(|successors| successors.contains(&start));
            if component.len() > 1 || self_recursive {
                let group = component.iter().copied().min().unwrap_or(start);
                for member in component {
                    self.recursive_group.insert(member, group);
                }
            }
        }
        self.analyzed_functions.extend(nodes);
        Ok(())
    }

    fn prepare_function(
        &mut self,
        index: usize,
    ) -> Result<Option<FunctionCompileFrame<'a>>, Failure> {
        let graph = self.graph;
        let (Some(function), Some(identity)) = (
            graph.function_state(index),
            graph.function_identity_at(index),
        ) else {
            return Err(fault("jit-function-index").into());
        };
        let Some(callable) = graph.callable_by_identity(identity) else {
            self.state.insert(index, State::Unsupported);
            return Ok(None);
        };
        let outside =
            first_outside_body(graph, callable.parameters(), function.body(), self.coverage)
                .map_err(|fault| Failure::Prepare(PrepareFailure::Fault(fault)))?;
        if let Some(outside) = outside {
            self.state.insert(index, State::Unsupported);
            return Err(Failure::Unsupported(outside));
        }
        let parameters: Vec<Option<Ty>> = callable
            .parameters()
            .iter()
            .map(|(_, t)| type_of(t))
            .collect();
        let Some(result_ty) = type_of(function.body().value_type()) else {
            self.state.insert(index, State::Unsupported);
            return Err(Failure::Unsupported(untranslated(function.body())));
        };
        let recursive = self.recursive_group.contains_key(&index);
        let id = self.declare_function(index, recursive)?;
        self.state.insert(index, State::Declared(id, result_ty));
        // Keep this source-order walk iterative; an acyclic call chain has no
        // backend depth limit and must not consume the compiler's host stack.
        let mut pending = vec![function.body()];
        let mut calls = Vec::new();
        while let Some(node) = pending.pop() {
            if let NodeKind::Call {
                function: callee, ..
            } = node.kind()
            {
                calls.push((*callee, node));
            }
            pending.extend(node.children().into_iter().rev());
        }
        Ok(Some(FunctionCompileFrame {
            index,
            id,
            result_ty,
            parameters,
            body: function.body(),
            calls,
            next_call: 0,
        }))
    }

    fn unsupported_call(&self, node: CheckedNode<'_>) -> Result<Outside, Failure> {
        let key = self
            .graph
            .node_key(node)
            .ok_or_else(|| fault("jit-call-site-has-node-key"))?;
        Ok(Outside {
            construct: filament_eval::UntranslatableConstruct::Operation(key.clone()),
            location: node.location().clone(),
        })
    }

    fn placeholder(&self, index: usize) -> Failure {
        match self.graph.function_state(index) {
            Some(function) => Failure::Unsupported(untranslated(function.body())),
            None => fault("jit-function-index").into(),
        }
    }

    fn build(
        &mut self,
        index: usize,
        parameters: &[Option<Ty>],
        body: CheckedNode<'_>,
    ) -> Result<(FuncId, Ty), Failure> {
        let id = self.declare_function(index, false)?;
        let ty = self.build_declared(index, id, parameters, body, false)?;
        Ok((id, ty))
    }

    #[implements("FR-1056-AC-2")]
    fn declare_function(&mut self, index: usize, recursive: bool) -> Result<FuncId, Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.push(AbiParam::new(pointer));
        signature.params.push(AbiParam::new(pointer));
        if recursive {
            signature.params.push(AbiParam::new(pointer));
            signature.params.push(AbiParam::new(pointer));
        }
        signature.returns.push(AbiParam::new(types::I64));
        module
            .declare_function(
                &format!("qsl_f{index}"),
                cranelift_module::Linkage::Export,
                &signature,
            )
            .map_err(|_| fault("jit-declare-function").into())
    }

    #[implements("FR-560-AC-3")]
    fn define_stub(&mut self, id: FuncId, recursive: bool) -> Result<(), Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut context = module.make_context();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.push(AbiParam::new(pointer));
        signature.params.push(AbiParam::new(pointer));
        if recursive {
            signature.params.push(AbiParam::new(pointer));
            signature.params.push(AbiParam::new(pointer));
        }
        signature.returns.push(AbiParam::new(types::I64));
        context.func.signature = signature;
        let frontend = module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let block = builder.create_block();
            builder.append_block_params_for_function_params(block);
            builder.switch_to_block(block);
            let zero = builder.ins().iconst(types::I64, 0);
            builder.ins().return_(&[zero]);
            builder.seal_all_blocks();
            builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-function"))?;
        module.clear_context(&mut context);
        Ok(())
    }

    #[implements("FR-1056-AC-2")]
    fn build_declared(
        &mut self,
        index: usize,
        id: FuncId,
        parameters: &[Option<Ty>],
        body: CheckedNode<'_>,
        recursive: bool,
    ) -> Result<Ty, Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.push(AbiParam::new(pointer));
        signature.params.push(AbiParam::new(pointer));
        if recursive {
            signature.params.push(AbiParam::new(pointer));
            signature.params.push(AbiParam::new(pointer));
        }
        signature.returns.push(AbiParam::new(types::I64));
        let frontend = module.target_config();
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut return_signature = module.make_signature();
        return_signature.call_conv = CallConv::Tail;
        return_signature.params.push(AbiParam::new(pointer));
        return_signature.params.push(AbiParam::new(types::I64));
        return_signature.params.push(AbiParam::new(pointer));
        return_signature.params.push(AbiParam::new(pointer));
        return_signature.returns.push(AbiParam::new(types::I64));
        let continuation_signature = context.func.dfg.signatures.push(return_signature);
        let mut builder_context = FunctionBuilderContext::new();
        let ty = {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let (ctx_value, args) = (
                builder.block_params(entry)[0],
                builder.block_params(entry)[1],
            );
            let (return_function, return_data) = if recursive {
                (
                    Some(builder.block_params(entry)[2]),
                    Some(builder.block_params(entry)[3]),
                )
            } else {
                (None, None)
            };
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx_value,
                exit,
                ops: &mut *self.ops,
                state: &self.state,
                current_function: index,
                current_recursive: recursive,
                recursive_group: &self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: None,
                return_function,
                return_data,
                slots: HashMap::new(),
                evaluation_frames: Vec::new(),
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            for (position, ty) in parameters.iter().enumerate() {
                if let Some(ty) = ty {
                    let offset =
                        i32::try_from(position * 8).map_err(|_| fault("jit-parameter-offset"))?;
                    let value = emitter.builder.ins().load(
                        types::I64,
                        MemFlagsData::trusted(),
                        args,
                        offset,
                    );
                    emitter.slots.insert(position, (value, *ty));
                }
            }
            let (result, ty) = emitter.emit_tail(body, 0)?;
            if let Some(invariant) = emitter.refused {
                return Err(fault(invariant).into());
            }
            if !emitter.terminated {
                if recursive {
                    let return_function =
                        return_function.ok_or_else(|| fault("jit-return-function-present"))?;
                    let return_data =
                        return_data.ok_or_else(|| fault("jit-return-data-present"))?;
                    let zero = emitter.builder.ins().iconst(pointer, 0);
                    emitter.builder.ins().return_call_indirect(
                        continuation_signature,
                        return_function,
                        &[ctx_value, result, return_data, zero],
                    );
                } else {
                    emitter.builder.ins().return_(&[result]);
                }
            }
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
            ty
        };
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-function"))?;
        let code_bytes = match context.compiled_code() {
            Some(code) => {
                u64::try_from(code.code_buffer().len()).map_err(|_| fault("jit-code-size"))?
            }
            None => return Err(fault("jit-code-missing").into()),
        };
        module.clear_context(&mut context);
        self.meter.charge_block(code_bytes)?;
        Ok(ty)
    }
}

impl Emitter<'_, '_, '_> {
    fn unsupported(&self, node: CheckedNode<'_>) -> Failure {
        Failure::Unsupported(untranslated(node))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn frame_argument_kind(
        &self,
        call: CheckedNode<'_>,
        position: usize,
        source_ty: Ty,
    ) -> Result<OpKind, Failure> {
        let NodeKind::Call { function, .. } = call.kind() else {
            return Err(self.unsupported(call));
        };
        let Some((_, parameter_type)) = self
            .graph
            .function_state(*function)
            .and_then(|function| function.parameters().get(position))
        else {
            return Err(fault("jit-call-parameter-present").into());
        };
        let target_ty = type_of(parameter_type).unwrap_or(Ty::Opaque);
        Ok(OpKind::FrameArgument {
            boolean: source_ty == Ty::Boolean,
            integer: matches!(source_ty, Ty::Int(..)),
            target_boolean: target_ty == Ty::Boolean,
            target_integer: matches!(target_ty, Ty::Int(..)),
            count_occurrence: true,
        })
    }

    fn unsupported_operation(&self, node: CheckedNode<'_>) -> Failure {
        let Some(key) = self.graph.node_key(node) else {
            return fault("jit-unsupported-operation-has-node-key").into();
        };
        Failure::Unsupported(Outside {
            construct: filament_eval::UntranslatableConstruct::Operation(key.clone()),
            location: node.location().clone(),
        })
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn set_evaluation_state(
        &mut self,
        node: CheckedNode<'_>,
        kind: EvaluationStateKind,
        value: Clif,
    ) {
        if let Some(frame) = self.evaluation_frames.last_mut() {
            if let Some((_, state)) = frame.state.iter_mut().find(|(saved, _)| *saved == kind) {
                *state = value;
            } else {
                frame.state.push((kind, value));
            }
        }
        let _ = node;
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn evaluation_state(
        &mut self,
        node: CheckedNode<'_>,
        kind: EvaluationStateKind,
    ) -> Option<Clif> {
        self.resume_states.remove(&(node.id(), kind))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn last_child_already_processed(&self, child: filament_checked::node::NodeId) -> bool {
        self.last_emitted
            .is_some_and(|(id, processed)| id == child && processed)
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn child_was_prepared(
        &self,
        parent: CheckedNode<'_>,
        child: filament_checked::node::NodeId,
    ) -> bool {
        self.resume_prepared.contains(&(parent.id(), child))
            || self
                .evaluation_frames
                .iter()
                .rev()
                .find(|frame| frame.node == parent.id())
                .is_some_and(|frame| frame.prepared.contains(&child))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn mark_child_prepared(
        &mut self,
        parent: CheckedNode<'_>,
        child: filament_checked::node::NodeId,
    ) {
        let frame = self
            .evaluation_frames
            .iter_mut()
            .rev()
            .find(|frame| frame.node == parent.id());
        if let Some(frame) = frame {
            if !frame.prepared.contains(&child) {
                frame.prepared.push(child);
            }
        }
    }

    #[implements("FR-1056-AC-2")]
    fn is_recursive_call(&self, function: usize) -> bool {
        self.current_recursive
            && self
                .recursive_group
                .get(&self.current_function)
                .is_some_and(|group| self.recursive_group.get(&function) == Some(group))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn contains_recursive_call(&self, root: CheckedNode<'_>) -> bool {
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            match node.kind() {
                NodeKind::Call { function, .. } if self.is_recursive_call(*function) => {
                    return true;
                }
                _ => pending.extend(node.children()),
            }
        }
        false
    }

    fn is_tail_recursive_arithmetic(&self, left: CheckedNode<'_>, right: CheckedNode<'_>) -> bool {
        let NodeKind::Call { function, .. } = left.kind() else {
            return false;
        };
        let pure_right = matches!(right.kind(), NodeKind::Literal(_) | NodeKind::Local(_));
        self.is_recursive_call(*function)
            && pure_right
            && type_of(left.value_type()) == Some(Ty::Opaque)
            && matches!(type_of(right.value_type()), Some(Ty::Int(..)))
    }

    fn recursive_left_arithmetic_chain<'g>(
        &self,
        root: CheckedNode<'g>,
    ) -> Option<(CheckedNode<'g>, Vec<ArithmeticContinuationStep<'g>>)> {
        let mut current = root;
        let mut steps = Vec::new();
        loop {
            match current.kind() {
                NodeKind::Call { function, .. }
                    if self.is_recursive_call(*function)
                        && type_of(current.value_type()) == Some(Ty::Opaque)
                        && !steps.is_empty() =>
                {
                    steps.reverse();
                    return Some((current, steps));
                }
                NodeKind::Arithmetic(operator, left, right)
                    if !contains_call(current.at(*right))
                        && type_of(current.value_type()) == Some(Ty::Opaque) =>
                {
                    steps.push(ArithmeticContinuationStep {
                        node: current,
                        operator: *operator,
                        pending: current.at(*right),
                    });
                    current = current.at(*left);
                }
                _ => return None,
            }
        }
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn emit_recursive_left_chain<'g>(
        &mut self,
        root: CheckedNode<'g>,
        call_node: CheckedNode<'g>,
        steps: Vec<ArithmeticContinuationStep<'g>>,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        self.meter.charge_node()?;
        for _ in steps.iter().take(steps.len().saturating_sub(1)) {
            self.meter.charge_node()?;
        }
        let NodeKind::Call {
            function,
            arguments,
        } = call_node.kind()
        else {
            return Err(self.unsupported(root));
        };
        let Some((callee, result_ty)) = self.state.get(function).and_then(|state| match state {
            State::Declared(id, ty) | State::Done(id, ty) => Some((*id, *ty)),
            State::Unsupported => None,
        }) else {
            return Err(self.unsupported(root));
        };
        let mut captured = HashMap::<usize, (Clif, Ty)>::new();
        for step in &steps {
            let mut pending = vec![step.pending];
            while let Some(node) = pending.pop() {
                match node.kind() {
                    NodeKind::Local(slot) => {
                        if let Some(value) = self.slots.get(slot).copied() {
                            captured.entry(*slot).or_insert(value);
                        }
                    }
                    _ => pending.extend(node.children()),
                }
            }
        }
        let captured: Vec<_> = captured.into_iter().collect();
        let callback = self.arithmetic_chain_continuation(root, &steps, result_ty, &captured)?;
        let mut call_values = Vec::with_capacity(arguments.len());
        for argument in arguments {
            call_values.push(self.emit(call_node.at(*argument), depth + 1)?);
        }
        let zero = self.builder.ins().iconst(types::I64, 0);
        let _ = self.shim_call(call_node, OpKind::ChargeCall, zero, zero);
        let continuation = self.shim_call(root, OpKind::ContinuationStart, zero, zero);
        let arguments_builder = self.shim_call(call_node, OpKind::FrameStart, zero, zero);
        for (position, (value, ty)) in call_values.iter().enumerate() {
            let _ = self.shim_call_typed(
                call_node,
                self.frame_argument_kind(call_node, position, *ty)?,
                (arguments_builder, Ty::Opaque),
                (*value, *ty),
            );
        }
        for (_, (value, ty)) in &captured {
            let _ = self.shim_call_typed(
                root,
                OpKind::FrameArgument {
                    boolean: *ty == Ty::Boolean,
                    integer: matches!(ty, Ty::Int(..)),
                    target_boolean: *ty == Ty::Boolean,
                    target_integer: matches!(ty, Ty::Int(..)),
                    count_occurrence: false,
                },
                (arguments_builder, Ty::Opaque),
                (*value, *ty),
            );
        }
        let _ = self.shim_call(call_node, OpKind::FrameEnter, arguments_builder, zero);
        let pointer = self.module.target_config().pointer_type();
        let return_function = self
            .return_function
            .ok_or_else(|| fault("jit-return-function-present"))?;
        let return_data = self
            .return_data
            .ok_or_else(|| fault("jit-return-data-present"))?;
        let return_function_bits = if pointer == types::I64 {
            return_function
        } else {
            self.builder.ins().uextend(types::I64, return_function)
        };
        let return_data_bits = if pointer == types::I64 {
            return_data
        } else {
            self.builder.ins().uextend(types::I64, return_data)
        };
        let _ = self.shim_call(
            root,
            OpKind::ContinuationStore { slot: 0 },
            continuation,
            return_function_bits,
        );
        let _ = self.shim_call(
            root,
            OpKind::ContinuationStore { slot: 1 },
            continuation,
            return_data_bits,
        );
        for (offset, (_, (value, ty))) in captured.iter().enumerate() {
            let _ = self.shim_call_typed(
                root,
                OpKind::ContinuationStore { slot: offset + 2 },
                (continuation, Ty::Opaque),
                (*value, *ty),
            );
        }
        let address_bits = self.shim_call(root, OpKind::FrameAddress, arguments_builder, zero);
        let address = if pointer == types::I64 {
            address_bits
        } else {
            self.builder.ins().ireduce(pointer, address_bits)
        };
        let continuation_address = if pointer == types::I64 {
            continuation
        } else {
            self.builder.ins().ireduce(pointer, continuation)
        };
        let function_ref = self.module.declare_func_in_func(callee, self.builder.func);
        let callback_ref = self
            .module
            .declare_func_in_func(callback, self.builder.func);
        let callback_pointer = self.builder.ins().func_addr(pointer, callback_ref);
        let result = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().return_call(
            function_ref,
            &[
                self.context,
                address,
                callback_pointer,
                continuation_address,
            ],
        );
        self.terminated = true;
        Ok((result, Ty::Opaque))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn evaluation_continuation(
        &mut self,
        node: CheckedNode<'_>,
        tail_position: bool,
        saved_children: &[(filament_checked::node::NodeId, usize, Ty)],
        current_child: filament_checked::node::NodeId,
        current_ty: Ty,
        captured_slots: &[(usize, usize, Ty)],
        captured_states: &[(filament_checked::node::NodeId, EvaluationStateKind, usize)],
        prepared_children: &[(
            filament_checked::node::NodeId,
            filament_checked::node::NodeId,
        )],
        parent_callback: Option<FuncId>,
        outermost: bool,
    ) -> Result<FuncId, Failure> {
        let cleanup = if outermost {
            Some(self.continuation_cleanup(node)?)
        } else {
            None
        };
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-evaluation-continuation"))?;
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut return_signature = module.make_signature();
        return_signature.call_conv = CallConv::Tail;
        return_signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        return_signature.returns.push(AbiParam::new(types::I64));
        let return_signature = context.func.dfg.signatures.push(return_signature);
        let frontend = module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let (ctx, result, record) = (
                builder.block_params(entry)[0],
                builder.block_params(entry)[1],
                builder.block_params(entry)[2],
            );
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx,
                exit,
                ops: &mut *self.ops,
                state: self.state,
                current_function: self.current_function,
                current_recursive: true,
                recursive_group: self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: self.iteration_driver,
                return_function: None,
                return_data: None,
                slots: HashMap::new(),
                evaluation_frames: Vec::new(),
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            let record_bits = if pointer == types::I64 {
                record
            } else {
                emitter.builder.ins().uextend(types::I64, record)
            };
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            for (slot, offset, ty) in captured_slots {
                let value = emitter.shim_call(
                    node,
                    OpKind::ContinuationLoad { slot: *offset },
                    record_bits,
                    zero,
                );
                emitter.slots.insert(*slot, (value, *ty));
            }
            for (parent, kind, offset) in captured_states {
                let value = emitter.shim_call(
                    node,
                    OpKind::ContinuationLoad { slot: *offset },
                    record_bits,
                    zero,
                );
                emitter.resume_states.insert((*parent, *kind), value);
            }
            emitter
                .resume_prepared
                .extend(prepared_children.iter().copied());
            for (child, offset, ty) in saved_children {
                let value = emitter.shim_call(
                    node,
                    OpKind::ContinuationLoad { slot: *offset },
                    record_bits,
                    zero,
                );
                emitter.resume_values.push((*child, value, *ty, true));
            }
            emitter
                .resume_values
                .push((current_child, result, current_ty, false));
            if let Some(parent_callback) = parent_callback {
                let parent_ref = emitter
                    .module
                    .declare_func_in_func(parent_callback, emitter.builder.func);
                emitter.return_function =
                    Some(emitter.builder.ins().func_addr(pointer, parent_ref));
                emitter.return_data = Some(record);
            } else {
                let cleanup = cleanup.ok_or_else(|| fault("jit-continuation-cleanup-present"))?;
                let cleanup_ref = emitter
                    .module
                    .declare_func_in_func(cleanup, emitter.builder.func);
                emitter.return_function =
                    Some(emitter.builder.ins().func_addr(pointer, cleanup_ref));
                emitter.return_data = Some(record);
            }
            let (resumed, _) = if tail_position {
                emitter.emit_tail(node, 0)?
            } else {
                emitter.emit(node, 0)?
            };
            if let Some(invariant) = emitter.refused {
                return Err(fault(invariant).into());
            }
            let return_function = emitter
                .return_function
                .ok_or_else(|| fault("jit-return-function-present"))?;
            let return_data = emitter
                .return_data
                .ok_or_else(|| fault("jit-return-data-present"))?;
            if !emitter.terminated {
                let zero_pointer = emitter.builder.ins().iconst(pointer, 0);
                emitter.builder.ins().return_call_indirect(
                    return_signature,
                    return_function,
                    &[ctx, resumed, return_data, zero_pointer],
                );
            }
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-evaluation-continuation"))?;
        let code_bytes = context
            .compiled_code()
            .map(|code| code.code_buffer().len())
            .ok_or_else(|| fault("jit-code-missing"))?;
        self.meter
            .charge_block(u64::try_from(code_bytes).map_err(|_| fault("jit-code-size"))?)?;
        module.clear_context(&mut context);
        Ok(id)
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn continuation_cleanup(&mut self, node: CheckedNode<'_>) -> Result<FuncId, Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-continuation-cleanup"))?;
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut return_signature = module.make_signature();
        return_signature.call_conv = CallConv::Tail;
        return_signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        return_signature.returns.push(AbiParam::new(types::I64));
        let return_signature = context.func.dfg.signatures.push(return_signature);
        let frontend = module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let (ctx, result, record) = (
                builder.block_params(entry)[0],
                builder.block_params(entry)[1],
                builder.block_params(entry)[2],
            );
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx,
                exit,
                ops: &mut *self.ops,
                state: self.state,
                current_function: self.current_function,
                current_recursive: false,
                recursive_group: self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: None,
                return_function: None,
                return_data: None,
                slots: HashMap::new(),
                evaluation_frames: Vec::new(),
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            let record_bits = if pointer == types::I64 {
                record
            } else {
                emitter.builder.ins().uextend(types::I64, record)
            };
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            let parent_function = emitter.shim_call(
                node,
                OpKind::ContinuationLoad { slot: 0 },
                record_bits,
                zero,
            );
            let parent_data = emitter.shim_call(
                node,
                OpKind::ContinuationLoad { slot: 1 },
                record_bits,
                zero,
            );
            let _ = emitter.shim_call(node, OpKind::ContinuationRelease, record_bits, zero);
            emitter.leave_on_failure();
            let parent_function = if pointer == types::I64 {
                parent_function
            } else {
                emitter.builder.ins().ireduce(pointer, parent_function)
            };
            let parent_data = if pointer == types::I64 {
                parent_data
            } else {
                emitter.builder.ins().ireduce(pointer, parent_data)
            };
            let zero_pointer = emitter.builder.ins().iconst(pointer, 0);
            emitter.builder.ins().return_call_indirect(
                return_signature,
                parent_function,
                &[ctx, result, parent_data, zero_pointer],
            );
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-continuation-cleanup"))?;
        let code_bytes = context
            .compiled_code()
            .map(|code| code.code_buffer().len())
            .ok_or_else(|| fault("jit-code-missing"))?;
        self.meter
            .charge_block(u64::try_from(code_bytes).map_err(|_| fault("jit-code-size"))?)?;
        module.clear_context(&mut context);
        Ok(id)
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn iteration_step_continuation(
        &mut self,
        node: CheckedNode<'_>,
        iteration_slot: usize,
        result_ty: Ty,
        driver: FuncId,
    ) -> Result<FuncId, Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
        ]);
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-iteration-step-continuation"))?;
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut driver_signature = module.make_signature();
        driver_signature.call_conv = CallConv::Tail;
        driver_signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        driver_signature.returns.push(AbiParam::new(types::I64));
        let _driver_signature = context.func.dfg.signatures.push(driver_signature);
        let frontend = module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let (ctx, result, record) = (
                builder.block_params(entry)[0],
                builder.block_params(entry)[1],
                builder.block_params(entry)[2],
            );
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx,
                exit,
                ops: &mut *self.ops,
                state: self.state,
                current_function: self.current_function,
                current_recursive: false,
                recursive_group: self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: Some(driver),
                return_function: None,
                return_data: None,
                slots: HashMap::new(),
                evaluation_frames: Vec::new(),
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            let record_bits = if pointer == types::I64 {
                record
            } else {
                emitter.builder.ins().uextend(types::I64, record)
            };
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            let iteration = emitter.shim_call(
                node,
                OpKind::ContinuationLoad {
                    slot: iteration_slot,
                },
                record_bits,
                zero,
            );
            let (shape, only_source_filter) = match node.kind() {
                NodeKind::Fold { .. } => (IterationShape::Fold, false),
                NodeKind::Query { visit, source, .. } => (
                    IterationShape::Query(*visit),
                    matches!(
                        node.at(*source).kind(),
                        NodeKind::Query {
                            visit: Visit::Filter,
                            ..
                        }
                    ),
                ),
                _ => return Err(emitter.unsupported(node)),
            };
            let _ = emitter.shim_call_typed(
                node,
                OpKind::IterationAbsorb {
                    shape,
                    value_type: node.value_type().clone(),
                    only_source_filter,
                    result_boolean: result_ty == Ty::Boolean,
                    result_integer: matches!(result_ty, Ty::Int(..)),
                },
                (iteration, Ty::Opaque),
                (result, result_ty),
            );
            let parent_function = emitter.shim_call(
                node,
                OpKind::ContinuationLoad { slot: 0 },
                record_bits,
                zero,
            );
            let parent_data = emitter.shim_call(
                node,
                OpKind::ContinuationLoad { slot: 1 },
                record_bits,
                zero,
            );
            let _ = emitter.shim_call(node, OpKind::ContinuationRelease, record_bits, zero);
            emitter.leave_on_failure();
            let parent_function = if pointer == types::I64 {
                parent_function
            } else {
                emitter.builder.ins().ireduce(pointer, parent_function)
            };
            let parent_data = if pointer == types::I64 {
                parent_data
            } else {
                emitter.builder.ins().ireduce(pointer, parent_data)
            };
            let driver_ref = emitter
                .module
                .declare_func_in_func(driver, emitter.builder.func);
            emitter.builder.ins().return_call(
                driver_ref,
                &[ctx, iteration, parent_function, parent_data, parent_data],
            );
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-iteration-step-continuation"))?;
        let code_bytes = context
            .compiled_code()
            .map(|code| code.code_buffer().len())
            .ok_or_else(|| fault("jit-code-missing"))?;
        self.meter
            .charge_block(u64::try_from(code_bytes).map_err(|_| fault("jit-code-size"))?)?;
        module.clear_context(&mut context);
        Ok(id)
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn compile_iteration_driver(
        &mut self,
        node: CheckedNode<'_>,
        element_ty: Ty,
        accumulator_ty: Option<Ty>,
        captured_slots: &[(usize, usize, Ty)],
    ) -> Result<FuncId, Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-iteration-driver"))?;
        let frontend = module.target_config();
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut return_signature = module.make_signature();
        return_signature.call_conv = CallConv::Tail;
        return_signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        return_signature.returns.push(AbiParam::new(types::I64));
        let return_signature = context.func.dfg.signatures.push(return_signature);
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let params = builder.block_params(entry);
            let (ctx, iteration, return_function, return_data, environment) =
                (params[0], params[1], params[2], params[3], params[4]);
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx,
                exit,
                ops: &mut *self.ops,
                state: self.state,
                current_function: self.current_function,
                current_recursive: true,
                recursive_group: self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: Some(id),
                return_function: Some(return_function),
                return_data: Some(return_data),
                slots: HashMap::new(),
                evaluation_frames: vec![EvaluationFrame {
                    node: node.id(),
                    tail_position: false,
                    kind: EvaluationFrameKind::IterationDriver,
                    state: vec![(EvaluationStateKind::Iteration, iteration)],
                    prepared: Vec::new(),
                    completed: Vec::new(),
                }],
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            let environment_bits = if pointer == types::I64 {
                environment
            } else {
                emitter.builder.ins().uextend(types::I64, environment)
            };
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            for (slot, offset, ty) in captured_slots {
                let value = emitter.shim_call(
                    node,
                    OpKind::ContinuationLoad { slot: *offset },
                    environment_bits,
                    zero,
                );
                emitter.slots.insert(*slot, (value, *ty));
            }
            let (shape, only_source_filter, body, binder, accumulator) = match node.kind() {
                NodeKind::Query {
                    visit,
                    slot,
                    body,
                    source,
                    ..
                } => (
                    IterationShape::Query(*visit),
                    matches!(
                        node.at(*source).kind(),
                        NodeKind::Query {
                            visit: Visit::Filter,
                            ..
                        }
                    ),
                    node.at(*body),
                    Some(*slot),
                    None,
                ),
                NodeKind::Fold {
                    accumulator,
                    binder,
                    step,
                    ..
                } => (
                    IterationShape::Fold,
                    false,
                    node.at(*step),
                    Some(*binder),
                    Some(*accumulator),
                ),
                _ => return Err(emitter.unsupported(node)),
            };
            let value_type = node.value_type().clone();
            let element_boolean = element_ty == Ty::Boolean;
            let element_integer = matches!(element_ty, Ty::Int(..));
            let (header, visit_block, finish_block) = (
                emitter.builder.create_block(),
                emitter.builder.create_block(),
                emitter.builder.create_block(),
            );
            emitter.builder.ins().jump(header, &[]);
            emitter.builder.switch_to_block(header);
            let item = emitter.shim_call(
                node,
                OpKind::IterationNext {
                    shape,
                    value_type: value_type.clone(),
                    only_source_filter,
                    element_boolean,
                    element_integer,
                },
                iteration,
                zero,
            );
            let available =
                emitter
                    .builder
                    .ins()
                    .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, item, 0);
            emitter
                .builder
                .ins()
                .brif(available, visit_block, &[], finish_block, &[]);
            emitter.builder.switch_to_block(visit_block);
            let mut prior_binder = Vec::new();
            if let Some(slot) = binder {
                let previous = emitter.slots.insert(slot, (item, element_ty));
                prior_binder.push((slot, previous));
            }
            if let (Some(slot), Some(accumulator_ty)) = (accumulator, accumulator_ty) {
                let accumulator_value = emitter.shim_call(
                    node,
                    OpKind::IterationAccumulator {
                        boolean: accumulator_ty == Ty::Boolean,
                        integer: matches!(accumulator_ty, Ty::Int(..)),
                    },
                    iteration,
                    zero,
                );
                let previous = emitter
                    .slots
                    .insert(slot, (accumulator_value, accumulator_ty));
                prior_binder.push((slot, previous));
            }
            let (body_value, body_ty) = emitter.emit(body, 0)?;
            for (slot, previous) in prior_binder {
                match previous {
                    Some(previous) => {
                        emitter.slots.insert(slot, previous);
                    }
                    None => {
                        emitter.slots.remove(&slot);
                    }
                }
            }
            let _ = emitter.shim_call_typed(
                node,
                OpKind::IterationAbsorb {
                    shape,
                    value_type: value_type.clone(),
                    only_source_filter,
                    result_boolean: body_ty == Ty::Boolean,
                    result_integer: matches!(body_ty, Ty::Int(..)),
                },
                (iteration, Ty::Opaque),
                (body_value, body_ty),
            );
            emitter.builder.ins().jump(header, &[]);
            emitter.builder.switch_to_block(finish_block);
            let result_ty = type_of(node.value_type()).ok_or_else(|| emitter.unsupported(node))?;
            let result = emitter.shim_call(
                node,
                OpKind::IterationFinish {
                    shape,
                    value_type,
                    only_source_filter,
                    result_boolean: result_ty == Ty::Boolean,
                    result_integer: matches!(result_ty, Ty::Int(..)),
                },
                iteration,
                zero,
            );
            if let Some(invariant) = emitter.refused {
                return Err(fault(invariant).into());
            }
            let zero_pointer = emitter.builder.ins().iconst(pointer, 0);
            emitter.builder.ins().return_call_indirect(
                return_signature,
                return_function,
                &[ctx, result, return_data, zero_pointer],
            );
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-iteration-driver"))?;
        let code_bytes = context
            .compiled_code()
            .map(|code| code.code_buffer().len())
            .ok_or_else(|| fault("jit-code-missing"))?;
        self.meter
            .charge_block(u64::try_from(code_bytes).map_err(|_| fault("jit-code-size"))?)?;
        module.clear_context(&mut context);
        Ok(id)
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn start_iteration_driver(
        &mut self,
        node: CheckedNode<'_>,
        iteration: Clif,
        driver: FuncId,
        result_ty: Ty,
    ) -> Result<(Clif, Ty), Failure> {
        let pointer = self.module.target_config().pointer_type();
        let zero = self.builder.ins().iconst(types::I64, 0);
        let continuation = self.shim_call(node, OpKind::ContinuationStart, zero, zero);
        let parent_function = self
            .return_function
            .ok_or_else(|| fault("jit-return-function-present"))?;
        let parent_data = self
            .return_data
            .ok_or_else(|| fault("jit-return-data-present"))?;
        let parent_function_bits = if pointer == types::I64 {
            parent_function
        } else {
            self.builder.ins().uextend(types::I64, parent_function)
        };
        let parent_data_bits = if pointer == types::I64 {
            parent_data
        } else {
            self.builder.ins().uextend(types::I64, parent_data)
        };
        let _ = self.shim_call(
            node,
            OpKind::ContinuationStore { slot: 0 },
            continuation,
            parent_function_bits,
        );
        let _ = self.shim_call(
            node,
            OpKind::ContinuationStore { slot: 1 },
            continuation,
            parent_data_bits,
        );
        let mut next_slot = 2;
        let mut slots = self
            .slots
            .iter()
            .map(|(slot, value)| (*slot, *value))
            .collect::<Vec<_>>();
        slots.sort_by_key(|(slot, _)| *slot);
        let mut captured_slots = Vec::with_capacity(slots.len());
        for (slot, (value, ty)) in slots {
            let offset = next_slot;
            next_slot += 1;
            let _ = self.shim_call_typed(
                node,
                OpKind::ContinuationStore { slot: offset },
                (continuation, Ty::Opaque),
                (value, ty),
            );
            captured_slots.push((slot, offset, ty));
        }

        let Some((_, parent_frames)) = self.evaluation_frames.split_last() else {
            return Err(self.unsupported(node));
        };
        let parent_frames = parent_frames.to_vec();
        let mut captured_states = Vec::new();
        for parent in &parent_frames {
            for (kind, value) in &parent.state {
                let offset = next_slot;
                next_slot += 1;
                let _ = self.shim_call(
                    node,
                    OpKind::ContinuationStore { slot: offset },
                    continuation,
                    *value,
                );
                captured_states.push((parent.node, *kind, offset));
            }
        }
        let mut saved_by_frame = Vec::with_capacity(parent_frames.len());
        let mut prepared_children = Vec::new();
        for parent in &parent_frames {
            prepared_children.extend(
                parent
                    .prepared
                    .iter()
                    .copied()
                    .map(|child| (parent.node, child)),
            );
            let mut saved = Vec::with_capacity(parent.completed.len());
            for (child, value, ty) in &parent.completed {
                let offset = next_slot;
                next_slot += 1;
                let _ = self.shim_call_typed(
                    node,
                    OpKind::ContinuationStore { slot: offset },
                    (continuation, Ty::Opaque),
                    (*value, *ty),
                );
                saved.push((*child, offset, *ty));
            }
            saved_by_frame.push(saved);
        }

        let mut callback = None;
        for (index, parent) in parent_frames.iter().enumerate() {
            let child = parent_frames
                .get(index + 1)
                .map_or_else(|| node.id(), |next| next.node);
            let child_ty = if child == node.id() {
                result_ty
            } else {
                match type_of(node.at(child).value_type()) {
                    Some(Ty::Boolean) => Ty::Boolean,
                    Some(Ty::Int(..) | Ty::Opaque) => Ty::Opaque,
                    None => return Err(self.unsupported(node.at(child))),
                }
            };
            callback = Some(match parent.kind {
                EvaluationFrameKind::IterationDriver => {
                    if index != 0 || callback.is_some() {
                        return Err(self.unsupported(node.at(parent.node)));
                    }
                    let iteration_slot = captured_states
                        .iter()
                        .find_map(|(saved_node, kind, slot)| {
                            (*saved_node == parent.node && *kind == EvaluationStateKind::Iteration)
                                .then_some(*slot)
                        })
                        .ok_or_else(|| fault("jit-iteration-state-present"))?;
                    self.iteration_step_continuation(
                        node.at(parent.node),
                        iteration_slot,
                        child_ty,
                        driver,
                    )?
                }
                EvaluationFrameKind::Node => self.evaluation_continuation(
                    node.at(parent.node),
                    parent.tail_position,
                    &saved_by_frame[index],
                    child,
                    child_ty,
                    &captured_slots,
                    &captured_states,
                    &prepared_children,
                    callback,
                    index == 0,
                )?,
            });
        }
        let callback = match callback {
            Some(callback) => callback,
            None => self.continuation_cleanup(node)?,
        };
        let callback_ref = self
            .module
            .declare_func_in_func(callback, self.builder.func);
        let callback_pointer = self.builder.ins().func_addr(pointer, callback_ref);
        let continuation_address = if pointer == types::I64 {
            continuation
        } else {
            self.builder.ins().ireduce(pointer, continuation)
        };
        let driver_ref = self.module.declare_func_in_func(driver, self.builder.func);
        self.builder.ins().return_call(
            driver_ref,
            &[
                self.context,
                iteration,
                callback_pointer,
                continuation_address,
                continuation_address,
            ],
        );
        let dead = self.builder.create_block();
        self.builder.switch_to_block(dead);
        self.terminated = false;
        Ok((self.builder.ins().iconst(types::I64, 0), result_ty))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn emit_suspended_recursive_call(
        &mut self,
        node: CheckedNode<'_>,
        callee: FuncId,
        frame: Clif,
        call_result_ty: Ty,
    ) -> Result<(Clif, Ty), Failure> {
        let NodeKind::Call { .. } = node.kind() else {
            return Err(self.unsupported(node));
        };
        let Some((_, parent_frames)) = self.evaluation_frames.split_last() else {
            return Err(self.unsupported(node));
        };
        let parent_frames = parent_frames.to_vec();

        let pointer = self.module.target_config().pointer_type();
        let zero = self.builder.ins().iconst(types::I64, 0);
        let continuation = self.shim_call(node, OpKind::ContinuationStart, zero, zero);
        let parent_function = self
            .return_function
            .ok_or_else(|| fault("jit-return-function-present"))?;
        let parent_data = self
            .return_data
            .ok_or_else(|| fault("jit-return-data-present"))?;
        let parent_function_bits = if pointer == types::I64 {
            parent_function
        } else {
            self.builder.ins().uextend(types::I64, parent_function)
        };
        let parent_data_bits = if pointer == types::I64 {
            parent_data
        } else {
            self.builder.ins().uextend(types::I64, parent_data)
        };
        let _ = self.shim_call(
            node,
            OpKind::ContinuationStore { slot: 0 },
            continuation,
            parent_function_bits,
        );
        let _ = self.shim_call(
            node,
            OpKind::ContinuationStore { slot: 1 },
            continuation,
            parent_data_bits,
        );

        let mut next_slot = 2;
        let mut captured_slots = Vec::with_capacity(self.slots.len());
        let mut slots = self
            .slots
            .iter()
            .map(|(slot, value)| (*slot, *value))
            .collect::<Vec<_>>();
        slots.sort_by_key(|(slot, _)| *slot);
        for (slot, (value, ty)) in slots {
            let offset = next_slot;
            next_slot += 1;
            let _ = self.shim_call_typed(
                node,
                OpKind::ContinuationStore { slot: offset },
                (continuation, Ty::Opaque),
                (value, ty),
            );
            captured_slots.push((slot, offset, ty));
        }

        let mut captured_states = Vec::new();
        for parent in &parent_frames {
            for (kind, value) in &parent.state {
                let offset = next_slot;
                next_slot += 1;
                let _ = self.shim_call(
                    node,
                    OpKind::ContinuationStore { slot: offset },
                    continuation,
                    *value,
                );
                captured_states.push((parent.node, *kind, offset));
            }
        }

        let mut saved_by_frame = Vec::with_capacity(parent_frames.len());
        let mut prepared_children = Vec::new();
        for parent in &parent_frames {
            prepared_children.extend(
                parent
                    .prepared
                    .iter()
                    .copied()
                    .map(|child| (parent.node, child)),
            );
            let mut saved = Vec::with_capacity(parent.completed.len());
            for (child, value, ty) in &parent.completed {
                let offset = next_slot;
                next_slot += 1;
                let _ = self.shim_call_typed(
                    node,
                    OpKind::ContinuationStore { slot: offset },
                    (continuation, Ty::Opaque),
                    (*value, *ty),
                );
                saved.push((*child, offset, *ty));
            }
            saved_by_frame.push(saved);
        }

        let mut callback = None;
        for (index, parent) in parent_frames.iter().enumerate() {
            let child = parent_frames
                .get(index + 1)
                .map_or_else(|| node.id(), |next| next.node);
            let child_ty = if child == node.id() {
                call_result_ty
            } else {
                match type_of(node.at(child).value_type()) {
                    Some(Ty::Boolean) => Ty::Boolean,
                    Some(Ty::Int(..) | Ty::Opaque) => Ty::Opaque,
                    None => return Err(self.unsupported(node.at(child))),
                }
            };
            callback = Some(match parent.kind {
                EvaluationFrameKind::IterationDriver => {
                    if index != 0 || callback.is_some() {
                        return Err(self.unsupported(node.at(parent.node)));
                    }
                    let iteration_slot = captured_states
                        .iter()
                        .find_map(|(saved_node, kind, slot)| {
                            (*saved_node == parent.node && *kind == EvaluationStateKind::Iteration)
                                .then_some(*slot)
                        })
                        .ok_or_else(|| fault("jit-fold-iteration-state-present"))?;
                    let driver = self
                        .iteration_driver
                        .ok_or_else(|| fault("jit-fold-driver-present"))?;
                    self.iteration_step_continuation(
                        node.at(parent.node),
                        iteration_slot,
                        child_ty,
                        driver,
                    )?
                }
                EvaluationFrameKind::Node => self.evaluation_continuation(
                    node.at(parent.node),
                    parent.tail_position,
                    &saved_by_frame[index],
                    child,
                    child_ty,
                    &captured_slots,
                    &captured_states,
                    &prepared_children,
                    callback,
                    index == 0,
                )?,
            });
        }
        let callback = match callback {
            Some(callback) => callback,
            None => self.continuation_cleanup(node)?,
        };

        let _ = self.shim_call(node, OpKind::FrameEnter, frame, zero);
        let address_bits = self.shim_call(node, OpKind::FrameAddress, frame, zero);
        let address = if pointer == types::I64 {
            address_bits
        } else {
            self.builder.ins().ireduce(pointer, address_bits)
        };
        let continuation_address = if pointer == types::I64 {
            continuation
        } else {
            self.builder.ins().ireduce(pointer, continuation)
        };
        let function_ref = self.module.declare_func_in_func(callee, self.builder.func);
        let callback_ref = self
            .module
            .declare_func_in_func(callback, self.builder.func);
        let callback_pointer = self.builder.ins().func_addr(pointer, callback_ref);
        self.builder.ins().return_call(
            function_ref,
            &[
                self.context,
                address,
                callback_pointer,
                continuation_address,
            ],
        );
        // The generated continuation re-emits the live evaluation chain. Keep
        // code generation in an unreachable block so enclosing emitters can
        // still finish their static CFGs.
        let dead = self.builder.create_block();
        self.builder.switch_to_block(dead);
        self.terminated = false;
        Ok((self.builder.ins().iconst(types::I64, 0), call_result_ty))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn emit_recursive_call_pair<'g>(
        &mut self,
        root: CheckedNode<'g>,
        operator: Arithmetic,
        left_call: CheckedNode<'g>,
        right_call: CheckedNode<'g>,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        self.meter.charge_node()?;
        self.meter.charge_node()?;
        let NodeKind::Call {
            function: left_function,
            arguments: left_arguments,
        } = left_call.kind()
        else {
            return Err(self.unsupported(root));
        };
        let NodeKind::Call {
            function: right_function,
            arguments: right_arguments,
        } = right_call.kind()
        else {
            return Err(self.unsupported(root));
        };
        let Some((left_callee, left_result_ty)) =
            self.state.get(left_function).and_then(|state| match state {
                State::Declared(id, ty) | State::Done(id, ty) => Some((*id, *ty)),
                State::Unsupported => None,
            })
        else {
            return Err(self.unsupported(root));
        };
        let Some((_right_callee, right_result_ty)) =
            self.state
                .get(right_function)
                .and_then(|state| match state {
                    State::Declared(id, ty) | State::Done(id, ty) => Some((*id, *ty)),
                    State::Unsupported => None,
                })
        else {
            return Err(self.unsupported(root));
        };
        if !self.is_recursive_call(*left_function)
            || !self.is_recursive_call(*right_function)
            || !right_arguments
                .iter()
                .all(|argument| !contains_call(right_call.at(*argument)))
        {
            return Err(self.unsupported(root));
        }

        let mut captured = HashMap::<usize, (Clif, Ty)>::new();
        for argument in right_arguments {
            let mut pending = vec![right_call.at(*argument)];
            while let Some(node) = pending.pop() {
                match node.kind() {
                    NodeKind::Local(slot) => {
                        if let Some(value) = self.slots.get(slot).copied() {
                            captured.entry(*slot).or_insert(value);
                        }
                    }
                    _ => pending.extend(node.children()),
                }
            }
        }
        let captured: Vec<_> = captured.into_iter().collect();
        let arithmetic_callback =
            self.arithmetic_continuation(root, operator, left_result_ty, right_result_ty, 0, true)?;
        let left_callback = self.recursive_pair_continuation(
            root,
            right_call,
            left_result_ty,
            right_result_ty,
            &captured,
            arithmetic_callback,
        )?;

        let mut values = Vec::with_capacity(left_arguments.len());
        for argument in left_arguments {
            values.push(self.emit(left_call.at(*argument), depth + 1)?);
        }
        let zero = self.builder.ins().iconst(types::I64, 0);
        let _ = self.shim_call(left_call, OpKind::ChargeCall, zero, zero);
        let continuation = self.shim_call(root, OpKind::ContinuationStart, zero, zero);
        let frame = self.shim_call(left_call, OpKind::FrameStart, zero, zero);
        for (position, (value, ty)) in values.iter().enumerate() {
            let _ = self.shim_call_typed(
                left_call,
                self.frame_argument_kind(left_call, position, *ty)?,
                (frame, Ty::Opaque),
                (*value, *ty),
            );
        }
        for (offset, (_, (value, ty))) in captured.iter().enumerate() {
            let _ = self.shim_call_typed(
                root,
                OpKind::ContinuationStore { slot: offset + 2 },
                (continuation, Ty::Opaque),
                (*value, *ty),
            );
        }
        let parent_function = self
            .return_function
            .ok_or_else(|| fault("jit-return-function-present"))?;
        let parent_data = self
            .return_data
            .ok_or_else(|| fault("jit-return-data-present"))?;
        let pointer = self.module.target_config().pointer_type();
        let parent_function = if pointer == types::I64 {
            parent_function
        } else {
            self.builder.ins().uextend(types::I64, parent_function)
        };
        let parent_data = if pointer == types::I64 {
            parent_data
        } else {
            self.builder.ins().uextend(types::I64, parent_data)
        };
        let _ = self.shim_call(
            root,
            OpKind::ContinuationStore { slot: 0 },
            continuation,
            parent_function,
        );
        let _ = self.shim_call(
            root,
            OpKind::ContinuationStore { slot: 1 },
            continuation,
            parent_data,
        );
        let _ = self.shim_call(left_call, OpKind::FrameEnter, frame, zero);
        let address_bits = self.shim_call(root, OpKind::FrameAddress, frame, zero);
        let address = if pointer == types::I64 {
            address_bits
        } else {
            self.builder.ins().ireduce(pointer, address_bits)
        };
        let continuation_address = if pointer == types::I64 {
            continuation
        } else {
            self.builder.ins().ireduce(pointer, continuation)
        };
        let function_ref = self
            .module
            .declare_func_in_func(left_callee, self.builder.func);
        let callback_ref = self
            .module
            .declare_func_in_func(left_callback, self.builder.func);
        let callback_pointer = self.builder.ins().func_addr(pointer, callback_ref);
        let result = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().return_call(
            function_ref,
            &[
                self.context,
                address,
                callback_pointer,
                continuation_address,
            ],
        );
        self.terminated = true;
        Ok((result, Ty::Opaque))
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn recursive_pair_continuation<'g>(
        &mut self,
        root: CheckedNode<'g>,
        right_call: CheckedNode<'g>,
        left_result_ty: Ty,
        right_result_ty: Ty,
        captured: &[(usize, (Clif, Ty))],
        arithmetic_callback: FuncId,
    ) -> Result<FuncId, Failure> {
        let NodeKind::Call {
            function,
            arguments,
        } = right_call.kind()
        else {
            return Err(self.unsupported(root));
        };
        let Some((callee, _)) = self.state.get(function).and_then(|state| match state {
            State::Declared(id, ty) | State::Done(id, ty) => Some((*id, *ty)),
            State::Unsupported => None,
        }) else {
            return Err(self.unsupported(root));
        };
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-recursive-pair-continuation"))?;
        let mut context = module.make_context();
        context.func.signature = signature;
        let frontend = module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let (ctx, left_result, record) = (
                builder.block_params(entry)[0],
                builder.block_params(entry)[1],
                builder.block_params(entry)[2],
            );
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx,
                exit,
                ops: &mut *self.ops,
                state: self.state,
                current_function: self.current_function,
                current_recursive: false,
                recursive_group: self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: self.iteration_driver,
                return_function: None,
                return_data: None,
                slots: HashMap::new(),
                evaluation_frames: Vec::new(),
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            let record_bits = if pointer == types::I64 {
                record
            } else {
                emitter.builder.ins().uextend(types::I64, record)
            };
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            let parent_function = emitter.shim_call(
                root,
                OpKind::ContinuationLoad { slot: 0 },
                record_bits,
                zero,
            );
            let parent_data = emitter.shim_call(
                root,
                OpKind::ContinuationLoad { slot: 1 },
                record_bits,
                zero,
            );
            for (offset, (slot, (_, ty))) in captured.iter().enumerate() {
                let value = emitter.shim_call(
                    root,
                    OpKind::ContinuationLoad { slot: offset + 2 },
                    record_bits,
                    zero,
                );
                emitter.slots.insert(*slot, (value, *ty));
            }
            let _ = emitter.shim_call(root, OpKind::ContinuationRelease, record_bits, zero);
            emitter.leave_on_failure();
            let mut values = Vec::with_capacity(arguments.len());
            for argument in arguments {
                values.push(emitter.emit(right_call.at(*argument), 0)?);
            }
            let _ = emitter.shim_call(right_call, OpKind::ChargeCall, zero, zero);
            let continuation = emitter.shim_call(root, OpKind::ContinuationStart, zero, zero);
            let frame = emitter.shim_call(right_call, OpKind::FrameStart, zero, zero);
            for (position, (value, ty)) in values.iter().enumerate() {
                let _ = emitter.shim_call_typed(
                    right_call,
                    emitter.frame_argument_kind(right_call, position, *ty)?,
                    (frame, Ty::Opaque),
                    (*value, *ty),
                );
            }
            let _ = emitter.shim_call_typed(
                root,
                OpKind::FrameArgument {
                    boolean: left_result_ty == Ty::Boolean,
                    integer: matches!(left_result_ty, Ty::Int(..)),
                    target_boolean: left_result_ty == Ty::Boolean,
                    target_integer: matches!(left_result_ty, Ty::Int(..)),
                    count_occurrence: false,
                },
                (frame, Ty::Opaque),
                (left_result, left_result_ty),
            );
            let parent_function = if pointer == types::I64 {
                parent_function
            } else {
                emitter.builder.ins().uextend(types::I64, parent_function)
            };
            let parent_data = if pointer == types::I64 {
                parent_data
            } else {
                emitter.builder.ins().uextend(types::I64, parent_data)
            };
            let _ = emitter.shim_call_typed(
                root,
                OpKind::ContinuationStore { slot: 0 },
                (continuation, Ty::Opaque),
                (left_result, left_result_ty),
            );
            let _ = emitter.shim_call(
                root,
                OpKind::ContinuationStore { slot: 1 },
                continuation,
                parent_function,
            );
            let _ = emitter.shim_call(
                root,
                OpKind::ContinuationStore { slot: 2 },
                continuation,
                parent_data,
            );
            let _ = emitter.shim_call(right_call, OpKind::FrameEnter, frame, zero);
            let address_bits = emitter.shim_call(root, OpKind::FrameAddress, frame, zero);
            let address = if pointer == types::I64 {
                address_bits
            } else {
                emitter.builder.ins().ireduce(pointer, address_bits)
            };
            let continuation_address = if pointer == types::I64 {
                continuation
            } else {
                emitter.builder.ins().ireduce(pointer, continuation)
            };
            let function_ref = emitter
                .module
                .declare_func_in_func(callee, emitter.builder.func);
            let callback_ref = emitter
                .module
                .declare_func_in_func(arithmetic_callback, emitter.builder.func);
            let callback_pointer = emitter.builder.ins().func_addr(pointer, callback_ref);
            emitter.builder.ins().return_call(
                function_ref,
                &[ctx, address, callback_pointer, continuation_address],
            );
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-recursive-pair-continuation"))?;
        let code_bytes = context
            .compiled_code()
            .map(|code| code.code_buffer().len())
            .ok_or_else(|| fault("jit-code-missing"))?;
        self.meter
            .charge_block(u64::try_from(code_bytes).map_err(|_| fault("jit-code-size"))?)?;
        module.clear_context(&mut context);
        let _ = right_result_ty;
        Ok(id)
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-3")]
    fn arithmetic_chain_continuation<'g>(
        &mut self,
        root: CheckedNode<'g>,
        steps: &[ArithmeticContinuationStep<'g>],
        result_ty: Ty,
        captured: &[(usize, (Clif, Ty))],
    ) -> Result<FuncId, Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-arithmetic-continuation"))?;
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut return_signature = module.make_signature();
        return_signature.call_conv = CallConv::Tail;
        return_signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
        ]);
        return_signature.returns.push(AbiParam::new(types::I64));
        let return_signature = context.func.dfg.signatures.push(return_signature);
        let frontend = module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let (ctx, mut result, record) = (
                builder.block_params(entry)[0],
                builder.block_params(entry)[1],
                builder.block_params(entry)[2],
            );
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx,
                exit,
                ops: &mut *self.ops,
                state: self.state,
                current_function: self.current_function,
                current_recursive: false,
                recursive_group: self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: self.iteration_driver,
                return_function: None,
                return_data: None,
                slots: HashMap::new(),
                evaluation_frames: Vec::new(),
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            let record_bits = if pointer == types::I64 {
                record
            } else {
                emitter.builder.ins().uextend(types::I64, record)
            };
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            let mut current_ty = result_ty;
            let parent_function = emitter.shim_call(
                root,
                OpKind::ContinuationLoad { slot: 0 },
                record_bits,
                zero,
            );
            let parent_data = emitter.shim_call(
                root,
                OpKind::ContinuationLoad { slot: 1 },
                record_bits,
                zero,
            );
            for (offset, (slot, (_, ty))) in captured.iter().enumerate() {
                let value = emitter.shim_call(
                    root,
                    OpKind::ContinuationLoad { slot: offset + 2 },
                    record_bits,
                    zero,
                );
                emitter.slots.insert(*slot, (value, *ty));
            }
            for step in steps {
                let (pending, pending_ty) = emitter.emit(step.pending, 0)?;
                result = emitter.shim_call_typed(
                    step.node,
                    OpKind::Arithmetic(step.operator),
                    (result, current_ty),
                    (pending, pending_ty),
                );
                current_ty = Ty::Opaque;
                emitter.leave_on_failure();
            }
            let _ = emitter.shim_call(root, OpKind::ContinuationRelease, record_bits, zero);
            emitter.leave_on_failure();
            let parent_function = if pointer == types::I64 {
                parent_function
            } else {
                emitter.builder.ins().ireduce(pointer, parent_function)
            };
            let parent_data = if pointer == types::I64 {
                parent_data
            } else {
                emitter.builder.ins().ireduce(pointer, parent_data)
            };
            let zero_pointer = emitter.builder.ins().iconst(pointer, 0);
            emitter.builder.ins().return_call_indirect(
                return_signature,
                parent_function,
                &[ctx, result, parent_data, zero_pointer],
            );
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-arithmetic-continuation"))?;
        let code_bytes = context
            .compiled_code()
            .map(|code| code.code_buffer().len())
            .ok_or_else(|| fault("jit-code-missing"))?;
        self.meter
            .charge_block(u64::try_from(code_bytes).map_err(|_| fault("jit-code-size"))?)?;
        module.clear_context(&mut context);
        Ok(id)
    }

    #[implements("FR-1056-AC-1", "FR-1056-AC-3")]
    fn emit_recursive_arithmetic_continuation(
        &mut self,
        node: CheckedNode<'_>,
        operator: Arithmetic,
        call_node: CheckedNode<'_>,
        pending_node: Option<CheckedNode<'_>>,
        call_is_right: bool,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        self.meter.charge_node()?;
        let NodeKind::Call {
            function,
            arguments,
        } = call_node.kind()
        else {
            return Err(self.unsupported(node));
        };
        let Some((callee, result_ty)) = self.state.get(function).and_then(|state| match state {
            State::Declared(id, ty) | State::Done(id, ty) => Some((*id, *ty)),
            State::Unsupported => None,
        }) else {
            return Err(self.unsupported(node));
        };
        let (pending, pending_ty) = match pending_node {
            Some(pending_node) => self.emit(pending_node, depth + 1)?,
            None => (self.builder.ins().iconst(types::I64, 0), Ty::Opaque),
        };
        let callback =
            self.arithmetic_continuation(node, operator, result_ty, pending_ty, 0, call_is_right)?;
        let mut call_values = Vec::with_capacity(arguments.len());
        for argument in arguments {
            call_values.push(self.emit(call_node.at(*argument), depth + 1)?);
        }
        let zero = self.builder.ins().iconst(types::I64, 0);
        let _ = self.shim_call(call_node, OpKind::ChargeCall, zero, zero);
        let continuation = self.shim_call(node, OpKind::ContinuationStart, zero, zero);
        let record = self.shim_call(call_node, OpKind::FrameStart, zero, zero);
        for (position, (value, ty)) in call_values.iter().enumerate() {
            let _ = self.shim_call_typed(
                call_node,
                self.frame_argument_kind(call_node, position, *ty)?,
                (record, Ty::Opaque),
                (*value, *ty),
            );
        }
        let _ = self.shim_call_typed(
            node,
            OpKind::FrameArgument {
                boolean: false,
                integer: matches!(pending_ty, Ty::Int(..)),
                target_boolean: false,
                target_integer: matches!(pending_ty, Ty::Int(..)),
                count_occurrence: false,
            },
            (record, Ty::Opaque),
            (pending, pending_ty),
        );
        let _ = self.shim_call(call_node, OpKind::FrameEnter, record, zero);
        let return_function = self
            .return_function
            .ok_or_else(|| fault("jit-return-function-present"))?;
        let return_data = self
            .return_data
            .ok_or_else(|| fault("jit-return-data-present"))?;
        let pointer = self.module.target_config().pointer_type();
        let return_function_bits = if pointer == types::I64 {
            return_function
        } else {
            self.builder.ins().uextend(types::I64, return_function)
        };
        let return_data_bits = if pointer == types::I64 {
            return_data
        } else {
            self.builder.ins().uextend(types::I64, return_data)
        };
        let parent_function_slot = 1;
        let parent_data_slot = 2;
        let _ = self.shim_call_typed(
            node,
            OpKind::ContinuationStore { slot: 0 },
            (continuation, Ty::Opaque),
            (pending, pending_ty),
        );
        let _ = self.shim_call(
            node,
            OpKind::ContinuationStore {
                slot: parent_function_slot,
            },
            continuation,
            return_function_bits,
        );
        let _ = self.shim_call(
            node,
            OpKind::ContinuationStore {
                slot: parent_data_slot,
            },
            continuation,
            return_data_bits,
        );
        let address_bits = self.shim_call(node, OpKind::FrameAddress, record, zero);
        let address = if pointer == types::I64 {
            address_bits
        } else {
            self.builder.ins().ireduce(pointer, address_bits)
        };
        let function_ref = self.module.declare_func_in_func(callee, self.builder.func);
        let callback_ref = self
            .module
            .declare_func_in_func(callback, self.builder.func);
        let callback_pointer = self.builder.ins().func_addr(pointer, callback_ref);
        let continuation_address = if pointer == types::I64 {
            continuation
        } else {
            self.builder.ins().ireduce(pointer, continuation)
        };
        let result = self.builder.ins().iconst(types::I64, 0);
        self.builder.ins().return_call(
            function_ref,
            &[
                self.context,
                address,
                callback_pointer,
                continuation_address,
            ],
        );
        self.terminated = true;
        Ok((result, Ty::Opaque))
    }

    fn arithmetic_continuation(
        &mut self,
        node: CheckedNode<'_>,
        operator: Arithmetic,
        result_ty: Ty,
        pending_ty: Ty,
        pending_slot: usize,
        call_is_right: bool,
    ) -> Result<FuncId, Failure> {
        let module = &mut *self.module;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.call_conv = CallConv::Tail;
        signature.params.push(AbiParam::new(pointer));
        signature.params.push(AbiParam::new(types::I64));
        signature.params.push(AbiParam::new(pointer));
        signature.params.push(AbiParam::new(pointer));
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .map_err(|_| fault("jit-declare-arithmetic-continuation"))?;
        let frontend = module.target_config();
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut return_signature = module.make_signature();
        return_signature.call_conv = CallConv::Tail;
        return_signature.params.push(AbiParam::new(pointer));
        return_signature.params.push(AbiParam::new(types::I64));
        return_signature.params.push(AbiParam::new(pointer));
        return_signature.params.push(AbiParam::new(pointer));
        return_signature.returns.push(AbiParam::new(types::I64));
        let return_signature = context.func.dfg.signatures.push(return_signature);
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let (ctx, result, record) = (
                builder.block_params(entry)[0],
                builder.block_params(entry)[1],
                builder.block_params(entry)[2],
            );
            let exit = builder.create_block();
            let mut emitter = Emitter {
                builder,
                module: &mut *module,
                graph: self.graph,
                shim: self.shim,
                context: ctx,
                exit,
                ops: &mut *self.ops,
                state: self.state,
                current_function: self.current_function,
                current_recursive: false,
                recursive_group: self.recursive_group,
                identity_continuation: self.identity_continuation,
                iteration_driver: None,
                return_function: None,
                return_data: None,
                slots: HashMap::new(),
                evaluation_frames: Vec::new(),
                resume_states: HashMap::new(),
                resume_prepared: HashSet::new(),
                resume_values: Vec::new(),
                last_emitted: None,
                meter: &mut *self.meter,
                terminated: false,
                refused: None,
            };
            let record_bits = if pointer == types::I64 {
                record
            } else {
                emitter.builder.ins().uextend(types::I64, record)
            };
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            let pending = emitter.shim_call(
                node,
                OpKind::ContinuationLoad { slot: pending_slot },
                record_bits,
                zero,
            );
            let parent_function = emitter.shim_call(
                node,
                OpKind::ContinuationLoad {
                    slot: pending_slot + 1,
                },
                record_bits,
                zero,
            );
            let parent_data = emitter.shim_call(
                node,
                OpKind::ContinuationLoad {
                    slot: pending_slot + 2,
                },
                record_bits,
                zero,
            );
            let result = if matches!(node.kind(), NodeKind::Negate(_)) {
                emitter.shim_call_typed(
                    node,
                    OpKind::Negate,
                    (result, result_ty),
                    (pending, pending_ty),
                )
            } else {
                emitter.shim_call_typed(
                    node,
                    OpKind::Arithmetic(operator),
                    if call_is_right {
                        (pending, pending_ty)
                    } else {
                        (result, result_ty)
                    },
                    if call_is_right {
                        (result, result_ty)
                    } else {
                        (pending, pending_ty)
                    },
                )
            };
            emitter.leave_on_failure();
            let _ = emitter.shim_call(node, OpKind::ContinuationRelease, record_bits, zero);
            emitter.leave_on_failure();
            let parent_function = if pointer == types::I64 {
                parent_function
            } else {
                emitter.builder.ins().ireduce(pointer, parent_function)
            };
            let parent_data = if pointer == types::I64 {
                parent_data
            } else {
                emitter.builder.ins().ireduce(pointer, parent_data)
            };
            let zero = emitter.builder.ins().iconst(pointer, 0);
            emitter.builder.ins().return_call_indirect(
                return_signature,
                parent_function,
                &[ctx, result, parent_data, zero],
            );
            emitter.builder.switch_to_block(exit);
            let zero = emitter.builder.ins().iconst(types::I64, 0);
            emitter.builder.ins().return_(&[zero]);
            emitter.builder.seal_all_blocks();
            emitter.builder.finalize(frontend);
        }
        module
            .define_function(id, &mut context)
            .map_err(|_| fault("jit-define-arithmetic-continuation"))?;
        let code_bytes = context
            .compiled_code()
            .map(|code| code.code_buffer().len())
            .ok_or_else(|| fault("jit-code-missing"))?;
        self.meter
            .charge_block(u64::try_from(code_bytes).map_err(|_| fault("jit-code-size"))?)?;
        module.clear_context(&mut context);
        Ok(id)
    }

    fn emit(&mut self, node: CheckedNode<'_>, depth: usize) -> Result<(Clif, Ty), Failure> {
        self.terminated = false;
        self.emit_position(node, depth, false)
    }

    fn emit_tail(&mut self, node: CheckedNode<'_>, depth: usize) -> Result<(Clif, Ty), Failure> {
        self.terminated = false;
        self.emit_position(node, depth, true)
    }

    #[implements("FR-560-AC-2", "FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    #[implements("FR-560-AC-3")]
    fn emit_position(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
        tail_position: bool,
    ) -> Result<(Clif, Ty), Failure> {
        if self
            .resume_values
            .first()
            .is_some_and(|(id, _, _, _)| *id == node.id())
        {
            let (_, value, ty, completed) = self.resume_values.remove(0);
            self.last_emitted = Some((node.id(), completed));
            if let Some(parent) = self.evaluation_frames.last_mut() {
                parent.completed.push((node.id(), value, ty));
            }
            return Ok((value, ty));
        }
        self.evaluation_frames.push(EvaluationFrame {
            node: node.id(),
            tail_position,
            kind: EvaluationFrameKind::Node,
            state: Vec::new(),
            prepared: Vec::new(),
            completed: Vec::new(),
        });
        let result = self.emit_position_inner(node, depth, tail_position);
        let frame = self
            .evaluation_frames
            .pop()
            .ok_or_else(|| fault("jit-evaluation-frame-present"))?;
        if !self.terminated {
            if let Ok((value, ty)) = &result {
                self.last_emitted = Some((frame.node, false));
                if let Some(parent) = self.evaluation_frames.last_mut() {
                    parent.completed.push((frame.node, *value, *ty));
                }
            }
        }
        result
    }

    #[implements("FR-560-AC-2", "FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn emit_position_inner(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
        tail_position: bool,
    ) -> Result<(Clif, Ty), Failure> {
        if depth > MAX_DEPTH {
            return Err(self.unsupported(node));
        }
        self.meter.charge_node()?;
        match node.kind() {
            NodeKind::Literal(literal) => match &literal.0 {
                Value::Boolean(value) => {
                    let v = self.builder.ins().iconst(types::I64, i64::from(*value));
                    Ok((v, Ty::Boolean))
                }
                value @ Value::Integer(_) => {
                    let Value::Integer(integer) = value else {
                        unreachable!("the matched integer literal is an Integer")
                    };
                    let ty = match (node.value_type(), integer_to_i64(integer)) {
                        (ValueType::Int(_), Some(exact)) => {
                            Ty::Int(i128::from(exact), i128::from(exact))
                        }
                        _ => Ty::Opaque,
                    };
                    if let (Ty::Int(..), Some(exact)) = (ty, integer_to_i64(integer)) {
                        let register = self.builder.ins().iconst(types::I64, exact);
                        Ok((register, ty))
                    } else {
                        let zero = self.builder.ins().iconst(types::I64, 0);
                        let handle =
                            self.shim_call(node, OpKind::Literal(value.clone()), zero, zero);
                        Ok((handle, Ty::Opaque))
                    }
                }
                value => {
                    if type_of(node.value_type()) != Some(Ty::Opaque) {
                        return Err(self.unsupported(node));
                    }
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    let handle = self.shim_call(node, OpKind::Literal(value.clone()), zero, zero);
                    Ok((handle, Ty::Opaque))
                }
            },
            NodeKind::Local(slot) => self
                .slots
                .get(slot)
                .copied()
                .ok_or_else(|| self.unsupported(node)),
            NodeKind::Let {
                slot, value, body, ..
            } => {
                let bound = self.emit(node.at(*value), depth + 1)?;
                let previous = self.slots.insert(*slot, bound);
                let result = if tail_position {
                    self.emit_tail(node.at(*body), depth + 1)
                } else {
                    self.emit(node.at(*body), depth + 1)
                };
                match previous {
                    Some(previous) => self.slots.insert(*slot, previous),
                    None => self.slots.remove(slot),
                };
                result
            }
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => self.emit_if(node, (*condition, *then, *otherwise), depth, tail_position),
            NodeKind::Record { .. } | NodeKind::Tuple { .. } | NodeKind::Collection { .. } => {
                self.emit_composite_construction(node, depth)
            }
            NodeKind::Arithmetic(..)
            | NodeKind::Rational { .. }
            | NodeKind::RationalNegate(..)
            | NodeKind::Decimal { .. }
            | NodeKind::DecimalNegate(..) => {
                self.emit_numeric_arithmetic(node, depth, tail_position)
            }
            NodeKind::Size(_)
            | NodeKind::Field { .. }
            | NodeKind::Contains(..)
            | NodeKind::TupleProject { .. }
            | NodeKind::Index { .. }
            | NodeKind::DropFirst(_)
            | NodeKind::RemoveOne(..)
            | NodeKind::Flatten(_)
            | NodeKind::ConvertCollection { .. } => self.emit_reads_and_collections(node, depth),
            NodeKind::ConvertDecimal(..)
            | NodeKind::ConvertText(..)
            | NodeKind::ConvertScalar(..) => self.emit_conversions(node, depth),
            NodeKind::Query { .. }
            | NodeKind::PopulationObjects { .. }
            | NodeKind::AllInstances { .. } => self.emit_query_population(node, depth),
            NodeKind::Fold { .. } => self.emit_fold(node, depth),
            NodeKind::Negate(_)
            | NodeKind::IntegerDivision { .. }
            | NodeKind::Divide { .. }
            | NodeKind::Order(..)
            | NodeKind::Coerce(..)
            | NodeKind::Equality(..)
            | NodeKind::Not(_)
            | NodeKind::Connective(..) => self.emit_logic_and_integer(node, depth),
            NodeKind::Call { .. } => self.emit_call(node, depth, tail_position),
            _ => Err(self.unsupported(node)),
        }
    }

    /// Record, tuple and collection construction.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    fn emit_composite_construction(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::Record { declaration, slots } => {
                let zero = self.builder.ins().iconst(types::I64, 0);
                let builder = match self.evaluation_state(node, EvaluationStateKind::Builder) {
                    Some(builder) => builder,
                    None => self.shim_call(node, OpKind::BuildStart, zero, zero),
                };
                self.set_evaluation_state(node, EvaluationStateKind::Builder, builder);
                for slot in slots {
                    if let RecordSlot::Present(child) = slot {
                        let (value, ty) = self.emit(node.at(*child), depth + 1)?;
                        if self.last_child_already_processed(*child) {
                            continue;
                        }
                        let (boolean, integer) = match ty {
                            Ty::Boolean => (true, false),
                            Ty::Int(..) => (false, true),
                            Ty::Opaque => (false, false),
                        };
                        let _ = self.shim_call_typed(
                            node,
                            OpKind::BuildValue { boolean, integer },
                            (builder, Ty::Opaque),
                            (value, ty),
                        );
                    }
                }
                let result = self.shim_call(
                    node,
                    OpKind::BuildRecord {
                        declaration: declaration.clone(),
                        slots: slots.clone(),
                    },
                    builder,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::Tuple {
                declaration,
                arguments,
            } => {
                let zero = self.builder.ins().iconst(types::I64, 0);
                let builder = match self.evaluation_state(node, EvaluationStateKind::Builder) {
                    Some(builder) => builder,
                    None => self.shim_call(node, OpKind::BuildStart, zero, zero),
                };
                self.set_evaluation_state(node, EvaluationStateKind::Builder, builder);
                for child in arguments {
                    let (value, ty) = self.emit(node.at(*child), depth + 1)?;
                    if self.last_child_already_processed(*child) {
                        continue;
                    }
                    let (boolean, integer) = match ty {
                        Ty::Boolean => (true, false),
                        Ty::Int(..) => (false, true),
                        Ty::Opaque => (false, false),
                    };
                    let _ = self.shim_call_typed(
                        node,
                        OpKind::BuildValue { boolean, integer },
                        (builder, Ty::Opaque),
                        (value, ty),
                    );
                }
                let result = self.shim_call(
                    node,
                    OpKind::BuildTuple {
                        declaration: declaration.clone(),
                    },
                    builder,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::Collection {
                collection_type,
                elements,
            } => {
                let zero = self.builder.ins().iconst(types::I64, 0);
                let builder = match self.evaluation_state(node, EvaluationStateKind::Builder) {
                    Some(builder) => builder,
                    None => self.shim_call(node, OpKind::BuildStart, zero, zero),
                };
                self.set_evaluation_state(node, EvaluationStateKind::Builder, builder);
                for child in elements {
                    if !self.child_was_prepared(node, *child) {
                        self.mark_child_prepared(node, *child);
                        let _ = self.shim_call(node, OpKind::ChargeElement, zero, zero);
                    }
                    let (value, ty) = self.emit(node.at(*child), depth + 1)?;
                    if self.last_child_already_processed(*child) {
                        continue;
                    }
                    let (boolean, integer) = match ty {
                        Ty::Boolean => (true, false),
                        Ty::Int(..) => (false, true),
                        Ty::Opaque => (false, false),
                    };
                    let _ = self.shim_call_typed(
                        node,
                        OpKind::BuildValue { boolean, integer },
                        (builder, Ty::Opaque),
                        (value, ty),
                    );
                }
                let result = self.shim_call(
                    node,
                    OpKind::BuildCollection {
                        collection_type: collection_type.clone(),
                    },
                    builder,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            _ => Err(self.unsupported(node)),
        }
    }

    /// Arithmetic, rational and decimal arms.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    #[implements("FR-1056-AC-2")]
    fn emit_numeric_arithmetic(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
        tail_position: bool,
    ) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::Arithmetic(operator, left, right) => {
                let left_call = match node.at(*left).kind() {
                    NodeKind::Call { function, .. } => Some(*function),
                    _ => None,
                };
                let right_call = match node.at(*right).kind() {
                    NodeKind::Call { function, .. } => Some(*function),
                    _ => None,
                };
                if tail_position
                    && left_call.is_some_and(|function| self.is_recursive_call(function))
                    && right_call.is_some_and(|function| self.is_recursive_call(function))
                {
                    return self.emit_recursive_call_pair(
                        node,
                        *operator,
                        node.at(*left),
                        node.at(*right),
                        depth,
                    );
                }
                if tail_position && type_of(node.value_type()) == Some(Ty::Opaque) {
                    if let Some((call, steps)) = self.recursive_left_arithmetic_chain(node) {
                        return self.emit_recursive_left_chain(node, call, steps, depth);
                    }
                }
                if tail_position
                    && type_of(node.value_type()) == Some(Ty::Opaque)
                    && self.is_tail_recursive_arithmetic(node.at(*right), node.at(*left))
                {
                    return self.emit_recursive_arithmetic_continuation(
                        node,
                        *operator,
                        node.at(*right),
                        Some(node.at(*left)),
                        true,
                        depth,
                    );
                }
                let (a, left_ty) = self.emit(node.at(*left), depth + 1)?;
                let (b, right_ty) = self.emit(node.at(*right), depth + 1)?;
                let (Ty::Int(al, ah), Ty::Int(bl, bh)) = (left_ty, right_ty) else {
                    let result = self.shim_call_typed(
                        node,
                        OpKind::Arithmetic(*operator),
                        (a, left_ty),
                        (b, right_ty),
                    );
                    return Ok((result, Ty::Opaque));
                };
                let (low, high) = match operator {
                    Arithmetic::Add => (al.saturating_add(bl), ah.saturating_add(bh)),
                    Arithmetic::Subtract => (al.saturating_sub(bh), ah.saturating_sub(bl)),
                    Arithmetic::Multiply => {
                        let products = [
                            al.saturating_mul(bl),
                            al.saturating_mul(bh),
                            ah.saturating_mul(bl),
                            ah.saturating_mul(bh),
                        ];
                        (
                            products.into_iter().min().unwrap_or(0),
                            products.into_iter().max().unwrap_or(0),
                        )
                    }
                };
                if fits_i64((low, high)) {
                    let (native_operation, result) = match operator {
                        Arithmetic::Add => (
                            NativeIntegerOperation::Add {
                                left: native_interval((al, ah))?,
                                right: native_interval((bl, bh))?,
                            },
                            self.builder.ins().iadd(a, b),
                        ),
                        Arithmetic::Subtract => (
                            NativeIntegerOperation::Subtract {
                                left: native_interval((al, ah))?,
                                right: native_interval((bl, bh))?,
                            },
                            self.builder.ins().isub(a, b),
                        ),
                        Arithmetic::Multiply => (
                            NativeIntegerOperation::Multiply {
                                left: native_interval((al, ah))?,
                                right: native_interval((bl, bh))?,
                            },
                            self.builder.ins().imul(a, b),
                        ),
                    };
                    if let Ok(plan) = NativeIntegerPlan::new(native_operation, None) {
                        let _ = self.shim_call_with_repr(
                            node,
                            OpKind::ChargeNative(NativeCharge::Arithmetic { plan, unary: false }),
                            a,
                            b,
                            [Repr::Register; 2],
                        );
                        Ok((result, Ty::Int(low, high)))
                    } else {
                        let result = self.shim_call_typed(
                            node,
                            OpKind::Arithmetic(*operator),
                            (a, left_ty),
                            (b, right_ty),
                        );
                        Ok((result, Ty::Opaque))
                    }
                } else {
                    let result = self.shim_call_typed(
                        node,
                        OpKind::Arithmetic(*operator),
                        (a, left_ty),
                        (b, right_ty),
                    );
                    Ok((result, Ty::Opaque))
                }
            }
            NodeKind::Rational {
                operator,
                left,
                right,
                domain,
            } => {
                let (a, left_ty) = self.emit(node.at(*left), depth + 1)?;
                let (b, right_ty) = self.emit(node.at(*right), depth + 1)?;
                if left_ty != Ty::Opaque || right_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let kind = OpKind::Rational {
                    operator: *operator,
                    domain: domain.clone(),
                };
                let result = self.shim_call_typed(node, kind, (a, left_ty), (b, right_ty));
                Ok((result, Ty::Opaque))
            }
            NodeKind::RationalNegate(operand, domain) => {
                let (value, value_ty) = self.emit(node.at(*operand), depth + 1)?;
                if value_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result =
                    self.shim_call(node, OpKind::RationalNegate(domain.clone()), value, zero);
                Ok((result, Ty::Opaque))
            }
            NodeKind::Decimal {
                operator,
                left,
                right,
                target,
            } => {
                let (a, left_ty) = self.emit(node.at(*left), depth + 1)?;
                let (b, right_ty) = self.emit(node.at(*right), depth + 1)?;
                if left_ty != Ty::Opaque || right_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let result = self.shim_call(
                    node,
                    OpKind::Decimal {
                        operator: *operator,
                        target: target.clone(),
                    },
                    a,
                    b,
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::DecimalNegate(operand, target) => {
                let (value, value_ty) = self.emit(node.at(*operand), depth + 1)?;
                if value_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result =
                    self.shim_call(node, OpKind::DecimalNegate(target.clone()), value, zero);
                Ok((result, Ty::Opaque))
            }
            _ => Err(self.unsupported(node)),
        }
    }

    /// Size, field, containment, projection, indexing and collection-shaping arms.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    fn emit_reads_and_collections(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::Size(operand) => {
                let (value, value_ty) = self.emit(node.at(*operand), depth + 1)?;
                if value_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let result_type =
                    type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(node, OpKind::Size, value, zero);
                Ok((
                    result,
                    if matches!(result_type, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_type
                    },
                ))
            }
            NodeKind::Field {
                operand,
                field,
                optional,
            } => {
                let (record, record_ty) = self.emit(node.at(*operand), depth + 1)?;
                if record_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let value_type = node.value_type().clone();
                if type_of(&value_type).is_none() {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(
                    node,
                    OpKind::Field {
                        field: field.clone(),
                        optional: *optional,
                        value_type,
                    },
                    record,
                    zero,
                );
                let result_type =
                    type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                Ok((
                    result,
                    if matches!(result_type, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_type
                    },
                ))
            }
            NodeKind::Contains(collection, item) => {
                let (collection, collection_ty) = self.emit(node.at(*collection), depth + 1)?;
                let (item_value, item_ty) = self.emit(node.at(*item), depth + 1)?;
                if collection_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let (item_boolean, item_integer) = match item_ty {
                    Ty::Boolean => (true, false),
                    Ty::Int(..) => (false, true),
                    Ty::Opaque => (false, false),
                };
                let result = self.shim_call_typed(
                    node,
                    OpKind::Contains {
                        item_boolean,
                        item_integer,
                    },
                    (collection, collection_ty),
                    (item_value, item_ty),
                );
                Ok((result, Ty::Boolean))
            }
            NodeKind::TupleProject {
                operand,
                declaration,
                position,
            } => {
                let (tuple, tuple_ty) = self.emit(node.at(*operand), depth + 1)?;
                if tuple_ty != Ty::Opaque || type_of(node.value_type()).is_none() {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(
                    node,
                    OpKind::TupleProject {
                        declaration: declaration.clone(),
                        position: *position,
                    },
                    tuple,
                    zero,
                );
                let result_type = type_of(node.value_type()).unwrap_or(Ty::Opaque);
                Ok((
                    result,
                    if matches!(result_type, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_type
                    },
                ))
            }
            NodeKind::Index {
                collection,
                index,
                kind:
                    filament_checked::node::IndexedKind::Sequence
                    | filament_checked::node::IndexedKind::OrderedSet,
            } => {
                let (collection, collection_ty) = self.emit(node.at(*collection), depth + 1)?;
                let (index_value, index_ty) = self.emit(node.at(*index), depth + 1)?;
                if collection_ty != Ty::Opaque || index_ty == Ty::Boolean {
                    return Err(self.unsupported(node));
                }
                let result_type =
                    type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                let result = self.shim_call_typed(
                    node,
                    OpKind::Index,
                    (collection, collection_ty),
                    (index_value, index_ty),
                );
                Ok((
                    result,
                    if matches!(result_type, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_type
                    },
                ))
            }
            NodeKind::DropFirst(collection) => {
                let (collection, collection_ty) = self.emit(node.at(*collection), depth + 1)?;
                if collection_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(node, OpKind::DropFirst, collection, zero);
                Ok((result, Ty::Opaque))
            }
            NodeKind::RemoveOne(collection, item) => {
                let (collection, collection_ty) = self.emit(node.at(*collection), depth + 1)?;
                let (item, item_ty) = self.emit(node.at(*item), depth + 1)?;
                if collection_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let (item_boolean, item_integer) = match item_ty {
                    Ty::Boolean => (true, false),
                    Ty::Int(..) => (false, true),
                    Ty::Opaque => (false, false),
                };
                let result = self.shim_call_typed(
                    node,
                    OpKind::RemoveOne {
                        item_boolean,
                        item_integer,
                    },
                    (collection, collection_ty),
                    (item, item_ty),
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::Flatten(collection) => {
                let (collection, collection_ty) = self.emit(node.at(*collection), depth + 1)?;
                if collection_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(
                    node,
                    OpKind::Flatten {
                        result_type: node.value_type().clone(),
                    },
                    collection,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::ConvertCollection { target, operand } => {
                let (collection, collection_ty) = self.emit(node.at(*operand), depth + 1)?;
                if collection_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(
                    node,
                    OpKind::ConvertCollection {
                        target: target.clone(),
                    },
                    collection,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            _ => Err(self.unsupported(node)),
        }
    }

    /// Decimal, text and scalar conversion arms.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    fn emit_conversions(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::ConvertDecimal(operand, target) => {
                let (value, value_ty) = self.emit(node.at(*operand), depth + 1)?;
                if value_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(
                    node,
                    OpKind::ConvertDecimal {
                        target: target.clone(),
                    },
                    value,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::ConvertText(target, operand) => {
                let (source, source_ty) = self.emit(node.at(*operand), depth + 1)?;
                if source_ty == Ty::Boolean {
                    return Err(self.unsupported(node));
                }
                let result_ty = type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call_typed(
                    node,
                    OpKind::ConvertText {
                        target: target.clone(),
                    },
                    (source, source_ty),
                    (zero, Ty::Opaque),
                );
                Ok((
                    result,
                    if matches!(result_ty, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_ty
                    },
                ))
            }
            NodeKind::ConvertScalar(operand, source) => {
                let (source, source_ty) = self.emit(node.at(*source), depth + 1)?;
                if source_ty == Ty::Boolean {
                    return Err(self.unsupported(node));
                }
                let result_ty = type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                if !matches!(result_ty, Ty::Int(..) | Ty::Opaque) {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call_typed(
                    node,
                    OpKind::ConvertScalar {
                        operand: operand.clone(),
                        source_boolean: source_ty == Ty::Boolean,
                        source_integer: matches!(source_ty, Ty::Int(..)),
                        integer_result: matches!(result_ty, Ty::Int(..)),
                    },
                    (source, source_ty),
                    (zero, Ty::Opaque),
                );
                Ok((
                    result,
                    if matches!(result_ty, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_ty
                    },
                ))
            }
            _ => Err(self.unsupported(node)),
        }
    }

    /// Query, population-objects and all-instances arms.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    fn emit_query_population(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::Query {
                visit,
                slot,
                source,
                body,
                ..
            } => {
                if matches!(visit, Visit::Only) {
                    return Err(self.unsupported_operation(node));
                }
                if matches!(visit, Visit::Forall | Visit::Exists) {
                    return Err(self.unsupported(node));
                }
                let source_node = node.at(*source);
                let (source_value, source_ty, collection_type) = match source_node.kind() {
                    NodeKind::NamedPopulation {
                        population,
                        members,
                    } if members.len() == 1 => {
                        let ValueType::Population(maximum) = source_node.value_type() else {
                            return Err(self.unsupported(source_node));
                        };
                        let collection_type = Arc::new(CollectionType::new(
                            CollectionKind::Set,
                            ValueType::Reference(members[0].clone()),
                            maximum.map(CardinalityBound::at_most),
                        ));
                        let value_type = ValueType::Collection(Arc::clone(&collection_type));
                        let zero = self.builder.ins().iconst(types::I64, 0);
                        let result = self.shim_call(
                            node,
                            OpKind::NamedAllInstances {
                                population: population.clone(),
                                members: members.clone(),
                                value_type,
                            },
                            zero,
                            zero,
                        );
                        (result, Ty::Opaque, collection_type)
                    }
                    NodeKind::NamedPopulation { .. } => return Err(self.unsupported(source_node)),
                    _ => {
                        let ValueType::Collection(collection_type) = source_node.value_type()
                        else {
                            return Err(self.unsupported(node));
                        };
                        let (value, ty) = self.emit(source_node, depth + 1)?;
                        (value, ty, collection_type.clone())
                    }
                };
                let element_ty =
                    type_of(collection_type.element()).ok_or_else(|| self.unsupported(node))?;
                let element_ty = if matches!(element_ty, Ty::Int(..)) {
                    Ty::Opaque
                } else {
                    element_ty
                };
                let element_boolean = element_ty == Ty::Boolean;
                let element_integer = matches!(element_ty, Ty::Int(..));
                let only_source_filter = matches!(
                    source_node.kind(),
                    NodeKind::Query {
                        visit: Visit::Filter,
                        ..
                    }
                );
                if source_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let shape = IterationShape::Query(*visit);
                let zero = self.builder.ins().iconst(types::I64, 0);
                let iteration = self.shim_call(
                    node,
                    OpKind::IterationStart {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter,
                        reduce: false,
                        has_identity: false,
                        identity_boolean: false,
                        identity_integer: false,
                    },
                    source_value,
                    zero,
                );
                if self.current_recursive
                    && self.return_function.is_some()
                    && self.contains_recursive_call(node.at(*body))
                {
                    let mut slots = self.slots.iter().collect::<Vec<_>>();
                    slots.sort_by_key(|(slot, _)| **slot);
                    let captured_slots = slots
                        .into_iter()
                        .enumerate()
                        .map(|(offset, (slot, (_, ty)))| (*slot, offset + 2, *ty))
                        .collect::<Vec<_>>();
                    let driver =
                        self.compile_iteration_driver(node, element_ty, None, &captured_slots)?;
                    let result_ty =
                        type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                    let result_ty = if matches!(result_ty, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_ty
                    };
                    return self.start_iteration_driver(node, iteration, driver, result_ty);
                }
                let header = self.builder.create_block();
                let visit_block = self.builder.create_block();
                let finish_block = self.builder.create_block();
                self.builder.ins().jump(header, &[]);
                self.builder.switch_to_block(header);
                let item = self.shim_call(
                    node,
                    OpKind::IterationNext {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter,
                        element_boolean,
                        element_integer,
                    },
                    iteration,
                    zero,
                );
                let available =
                    self.builder
                        .ins()
                        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, item, 0);
                self.builder
                    .ins()
                    .brif(available, visit_block, &[], finish_block, &[]);
                self.builder.switch_to_block(visit_block);
                let previous = self.slots.insert(*slot, (item, element_ty));
                let body_result = self.emit(node.at(*body), depth + 1);
                match previous {
                    Some(previous) => self.slots.insert(*slot, previous),
                    None => self.slots.remove(slot),
                };
                let (body_value, body_ty) = body_result?;
                let _ = self.shim_call_typed(
                    node,
                    OpKind::IterationAbsorb {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter,
                        result_boolean: body_ty == Ty::Boolean,
                        result_integer: matches!(body_ty, Ty::Int(..)),
                    },
                    (iteration, Ty::Opaque),
                    (body_value, body_ty),
                );
                self.builder.ins().jump(header, &[]);
                self.builder.switch_to_block(finish_block);
                let result_ty = type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                let result = self.shim_call(
                    node,
                    OpKind::IterationFinish {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter,
                        result_boolean: result_ty == Ty::Boolean,
                        result_integer: matches!(result_ty, Ty::Int(..)),
                    },
                    iteration,
                    zero,
                );
                Ok((
                    result,
                    if matches!(result_ty, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_ty
                    },
                ))
            }
            NodeKind::PopulationObjects { population } => {
                let value_type = node.value_type().clone();
                if !matches!(value_type, ValueType::Collection(_)) {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(
                    node,
                    OpKind::PopulationObjects {
                        population: population.clone(),
                        value_type,
                    },
                    zero,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::AllInstances { population } => {
                let NodeKind::NamedPopulation {
                    population,
                    members,
                } = node.at(*population).kind()
                else {
                    return Err(self.unsupported(node));
                };
                let value_type = node.value_type().clone();
                if !matches!(value_type, ValueType::Collection(_)) {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(
                    node,
                    OpKind::NamedAllInstances {
                        population: population.clone(),
                        members: members.clone(),
                        value_type,
                    },
                    zero,
                    zero,
                );
                Ok((result, Ty::Opaque))
            }
            _ => Err(self.unsupported(node)),
        }
    }

    /// Fold arm.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    fn emit_fold(&mut self, node: CheckedNode<'_>, depth: usize) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::Fold {
                accumulator,
                binder,
                source,
                step,
                identity,
                ..
            } => {
                let source_node = node.at(*source);
                let ValueType::Collection(collection_type) = source_node.value_type() else {
                    return Err(self.unsupported(node));
                };
                let element_ty =
                    type_of(collection_type.element()).ok_or_else(|| self.unsupported(node))?;
                let element_ty = if matches!(element_ty, Ty::Int(..)) {
                    Ty::Opaque
                } else {
                    element_ty
                };
                let element_boolean = element_ty == Ty::Boolean;
                let element_integer = matches!(element_ty, Ty::Int(..));
                let (source_value, source_ty) = self.emit(source_node, depth + 1)?;
                if source_ty != Ty::Opaque {
                    return Err(self.unsupported(node));
                }
                let identity_value = identity
                    .map(|identity| self.emit(node.at(identity), depth + 1))
                    .transpose()?;
                let (identity_value, identity_ty) = identity_value.map_or(
                    (self.builder.ins().iconst(types::I64, 0), None),
                    |(value, ty)| (value, Some(ty)),
                );
                let identity_boolean = identity_ty == Some(Ty::Boolean);
                let identity_integer = matches!(identity_ty, Some(Ty::Int(..)));
                let mut accumulator_ty =
                    type_of(node.at(*step).value_type()).ok_or_else(|| self.unsupported(node))?;
                if let (
                    Some(Ty::Int(identity_low, identity_high)),
                    Ty::Int(_, _),
                    Ty::Int(element_low, element_high),
                ) = (identity_ty, accumulator_ty, element_ty)
                {
                    if let NodeKind::Arithmetic(Arithmetic::Add, left, right) =
                        node.at(*step).kind()
                    {
                        let accumulator_left = matches!(
                            node.at(*left).kind(),
                            NodeKind::Local(slot) if *slot == *accumulator
                        );
                        let accumulator_right = matches!(
                            node.at(*right).kind(),
                            NodeKind::Local(slot) if *slot == *accumulator
                        );
                        let matching_binder = (accumulator_left
                            && matches!(node.at(*right).kind(), NodeKind::Local(slot) if *slot == *binder))
                            || (accumulator_right
                                && matches!(node.at(*left).kind(), NodeKind::Local(slot) if *slot == *binder));
                        if matching_binder {
                            let maximum = collection_type
                                .bound()
                                .map(|bound| i128::from(bound.maximum()))
                                .ok_or_else(|| self.unsupported(node))?;
                            let low = identity_low
                                .checked_add(
                                    element_low
                                        .min(0)
                                        .checked_mul(maximum)
                                        .ok_or_else(|| self.unsupported(node))?,
                                )
                                .ok_or_else(|| self.unsupported(node))?;
                            let high = identity_high
                                .checked_add(
                                    element_high
                                        .max(0)
                                        .checked_mul(maximum)
                                        .ok_or_else(|| self.unsupported(node))?,
                                )
                                .ok_or_else(|| self.unsupported(node))?;
                            if !fits_i64((low, high)) {
                                return Err(self.unsupported(node));
                            }
                            accumulator_ty = Ty::Int(low, high);
                        }
                    }
                }
                if identity_ty.is_some_and(|ty| !same_register_type(ty, accumulator_ty)) {
                    return Err(self.unsupported(node));
                }
                let shape = IterationShape::Fold;
                let reduce = identity.is_none();
                let iteration = self.shim_call_typed(
                    node,
                    OpKind::IterationStart {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter: false,
                        reduce,
                        has_identity: identity.is_some(),
                        identity_boolean,
                        identity_integer,
                    },
                    (source_value, source_ty),
                    (identity_value, identity_ty.unwrap_or(Ty::Opaque)),
                );
                if self.current_recursive
                    && self.return_function.is_some()
                    && self.contains_recursive_call(node.at(*step))
                {
                    let mut slots = self.slots.iter().collect::<Vec<_>>();
                    slots.sort_by_key(|(slot, _)| **slot);
                    let captured_slots = slots
                        .into_iter()
                        .enumerate()
                        .map(|(offset, (slot, (_, ty)))| (*slot, offset + 2, *ty))
                        .collect::<Vec<_>>();
                    let driver = self.compile_iteration_driver(
                        node,
                        element_ty,
                        Some(accumulator_ty),
                        &captured_slots,
                    )?;
                    let result_ty =
                        type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                    let result_ty = if matches!(result_ty, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_ty
                    };
                    return self.start_iteration_driver(node, iteration, driver, result_ty);
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let header = self.builder.create_block();
                let visit_block = self.builder.create_block();
                let finish_block = self.builder.create_block();
                self.builder.ins().jump(header, &[]);
                self.builder.switch_to_block(header);
                let item = self.shim_call(
                    node,
                    OpKind::IterationNext {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter: false,
                        element_boolean,
                        element_integer,
                    },
                    iteration,
                    zero,
                );
                let available =
                    self.builder
                        .ins()
                        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, item, 0);
                self.builder
                    .ins()
                    .brif(available, visit_block, &[], finish_block, &[]);
                self.builder.switch_to_block(visit_block);
                let accumulator_value = self.shim_call(
                    node,
                    OpKind::IterationAccumulator {
                        boolean: accumulator_ty == Ty::Boolean,
                        integer: matches!(accumulator_ty, Ty::Int(..)),
                    },
                    iteration,
                    zero,
                );
                let prior_accumulator = self
                    .slots
                    .insert(*accumulator, (accumulator_value, accumulator_ty));
                let prior_binder = self.slots.insert(*binder, (item, element_ty));
                let step_result = self.emit(node.at(*step), depth + 1);
                match prior_accumulator {
                    Some(previous) => self.slots.insert(*accumulator, previous),
                    None => self.slots.remove(accumulator),
                };
                match prior_binder {
                    Some(previous) => self.slots.insert(*binder, previous),
                    None => self.slots.remove(binder),
                };
                let (step_value, step_ty) = step_result?;
                let _ = self.shim_call_typed(
                    node,
                    OpKind::IterationAbsorb {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter: false,
                        result_boolean: step_ty == Ty::Boolean,
                        result_integer: matches!(step_ty, Ty::Int(..)),
                    },
                    (iteration, Ty::Opaque),
                    (step_value, step_ty),
                );
                self.builder.ins().jump(header, &[]);
                self.builder.switch_to_block(finish_block);
                let result_ty = type_of(node.value_type()).ok_or_else(|| self.unsupported(node))?;
                let result = self.shim_call(
                    node,
                    OpKind::IterationFinish {
                        shape,
                        value_type: node.value_type().clone(),
                        only_source_filter: false,
                        result_boolean: result_ty == Ty::Boolean,
                        result_integer: matches!(result_ty, Ty::Int(..)),
                    },
                    iteration,
                    zero,
                );
                Ok((
                    result,
                    if matches!(result_ty, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_ty
                    },
                ))
            }
            _ => Err(self.unsupported(node)),
        }
    }

    /// Negation, integer division, ordering, equality and boolean arms.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    #[implements("FR-1056-AC-2")]
    fn emit_logic_and_integer(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::Negate(operand) => {
                if let NodeKind::Call { function, .. } = node.at(*operand).kind() {
                    if self.is_recursive_call(*function)
                        && type_of(node.value_type()) == Some(Ty::Opaque)
                    {
                        return self.emit_recursive_arithmetic_continuation(
                            node,
                            Arithmetic::Subtract,
                            node.at(*operand),
                            None,
                            true,
                            depth,
                        );
                    }
                }
                let (a, ty) = self.emit(node.at(*operand), depth + 1)?;
                let Ty::Int(low, high) = ty else {
                    let zero = self.builder.ins().iconst(types::I64, 0);
                    let result =
                        self.shim_call_typed(node, OpKind::Negate, (a, ty), (zero, Ty::Opaque));
                    return Ok((result, Ty::Opaque));
                };
                let interval = (high.saturating_neg(), low.saturating_neg());
                if fits_i64(interval) {
                    let operation = NativeIntegerOperation::Negate {
                        operand: native_interval((low, high))?,
                    };
                    if let Ok(plan) = NativeIntegerPlan::new(operation, None) {
                        let zero = self.builder.ins().iconst(types::I64, 0);
                        let _ = self.shim_call_with_repr(
                            node,
                            OpKind::ChargeNative(NativeCharge::Arithmetic { plan, unary: true }),
                            a,
                            zero,
                            [Repr::Register, Repr::Register],
                        );
                        return Ok((self.builder.ins().ineg(a), Ty::Int(interval.0, interval.1)));
                    }
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result =
                    self.shim_call_typed(node, OpKind::Negate, (a, ty), (zero, Ty::Opaque));
                Ok((result, Ty::Opaque))
            }
            NodeKind::IntegerDivision {
                operator,
                selection,
                left,
                right,
            } => {
                let (a, left_ty) = self.emit(node.at(*left), depth + 1)?;
                let (b, right_ty) = self.emit(node.at(*right), depth + 1)?;
                if !matches!(operator, IntegerDivisionOperator::Mod) && selection.is_none() {
                    return Err(self.unsupported(node));
                }
                let kind = OpKind::Divide {
                    operator: *operator,
                    selection: *selection,
                };
                if *operator == IntegerDivisionOperator::Mod {
                    if let (Ty::Int(al, ah), Ty::Int(bl, bh)) = (left_ty, right_ty) {
                        if bl > 0 {
                            if let Some((low, high)) =
                                division_interval(*operator, *selection, (al, ah), (bl, bh))
                            {
                                if fits_i64((low, high)) {
                                    let operation = NativeIntegerOperation::Modulo {
                                        dividend: native_interval((al, ah))?,
                                        divisor: native_interval((bl, bh))?,
                                    };
                                    if let Ok(plan) = NativeIntegerPlan::new(operation, None) {
                                        let _ = self.shim_call_with_repr(
                                            node,
                                            OpKind::ChargeNative(NativeCharge::Arithmetic {
                                                plan,
                                                unary: false,
                                            }),
                                            a,
                                            b,
                                            [Repr::Register; 2],
                                        );
                                        let remainder = self.builder.ins().srem(a, b);
                                        let negative = self.builder.ins().icmp_imm_s(
                                            IntCC::SignedLessThan,
                                            remainder,
                                            0,
                                        );
                                        let adjusted = self.builder.ins().iadd(remainder, b);
                                        let result = self
                                            .builder
                                            .ins()
                                            .select(negative, adjusted, remainder);
                                        return Ok((result, Ty::Int(low, high)));
                                    }
                                }
                            }
                        }
                    }
                }
                let result = self.shim_call_typed(node, kind, (a, left_ty), (b, right_ty));
                Ok((result, Ty::Opaque))
            }
            NodeKind::Divide {
                left,
                right,
                domain,
            } => {
                let (a, left_ty) = self.emit(node.at(*left), depth + 1)?;
                let (b, right_ty) = self.emit(node.at(*right), depth + 1)?;
                if left_ty == Ty::Boolean || right_ty == Ty::Boolean {
                    return Err(self.unsupported(node));
                }
                let result = self.shim_call_typed(
                    node,
                    OpKind::ExactDivide(domain.clone()),
                    (a, left_ty),
                    (b, right_ty),
                );
                Ok((result, Ty::Opaque))
            }
            NodeKind::Order(operator, kind, left, right) => {
                let (a, left_ty) = self.emit(node.at(*left), depth + 1)?;
                let (b, right_ty) = self.emit(node.at(*right), depth + 1)?;
                let supported = match kind {
                    OrderedKind::Integers => left_ty != Ty::Boolean && right_ty != Ty::Boolean,
                    OrderedKind::Rationals | OrderedKind::Decimals | OrderedKind::Texts => {
                        left_ty == Ty::Opaque && right_ty == Ty::Opaque
                    }
                    _ => false,
                };
                if !supported {
                    return Err(self.unsupported(node));
                }
                let result = self.shim_call_typed(
                    node,
                    OpKind::Order {
                        operator: *operator,
                        kind: *kind,
                    },
                    (a, left_ty),
                    (b, right_ty),
                );
                Ok((result, Ty::Boolean))
            }
            NodeKind::Coerce(operand, target) => {
                let (a, ty) = self.emit(node.at(*operand), depth + 1)?;
                if ty == Ty::Boolean {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call_typed(
                    node,
                    OpKind::Coerce(target.clone()),
                    (a, ty),
                    (zero, Ty::Opaque),
                );
                let result_type = type_of(node.value_type()).unwrap_or(ty);
                Ok((
                    result,
                    if matches!(result_type, Ty::Int(..)) {
                        Ty::Opaque
                    } else {
                        result_type
                    },
                ))
            }
            NodeKind::Equality(_, checked, left, right) => {
                let (a, left_ty) = self.emit(node.at(*left), depth + 1)?;
                let (b, right_ty) = self.emit(node.at(*right), depth + 1)?;
                let left_boolean = left_ty == Ty::Boolean;
                let left_integer = matches!(left_ty, Ty::Int(..));
                let right_boolean = right_ty == Ty::Boolean;
                let right_integer = matches!(right_ty, Ty::Int(..));
                let kind = OpKind::Equality {
                    checked: checked.clone(),
                    left_boolean,
                    left_integer,
                    right_boolean,
                    right_integer,
                };
                let result = self.shim_call_typed(node, kind, (a, left_ty), (b, right_ty));
                Ok((result, Ty::Boolean))
            }
            NodeKind::Not(operand) => {
                let (a, ty) = self.emit(node.at(*operand), depth + 1)?;
                if ty != Ty::Boolean {
                    return Err(self.unsupported(node));
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let result = self.shim_call(node, OpKind::Not, a, zero);
                Ok((result, Ty::Boolean))
            }
            NodeKind::Connective(connective, _, left, right) => {
                self.emit_connective(node, (*connective, *left, *right), depth)
            }
            _ => Err(self.unsupported(node)),
        }
    }

    /// Call arm.
    ///
    /// One group of `emit_position_inner`'s node arms, moved out unchanged;
    /// `emit_position_inner` dispatches only the variants of this group here.
    #[implements("FR-1056-AC-2")]
    fn emit_call(
        &mut self,
        node: CheckedNode<'_>,
        depth: usize,
        tail_position: bool,
    ) -> Result<(Clif, Ty), Failure> {
        match node.kind() {
            NodeKind::Call {
                function,
                arguments,
            } => {
                let Some((callee, result_ty)) =
                    self.state.get(function).and_then(|state| match state {
                        State::Declared(id, ty) | State::Done(id, ty) => Some((id, ty)),
                        State::Unsupported => None,
                    })
                else {
                    return Err(self.unsupported(node));
                };
                let (callee, result_ty) = (*callee, *result_ty);
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    values.push(self.emit(node.at(*argument), depth + 1)?);
                }
                let zero = self.builder.ins().iconst(types::I64, 0);
                let charged = self.shim_call(node, OpKind::ChargeCall, zero, zero);
                let _ = charged;
                let arguments_builder = self.shim_call(node, OpKind::FrameStart, zero, zero);
                for (position, (value, ty)) in values.iter().enumerate() {
                    let _ = self.shim_call_typed(
                        node,
                        self.frame_argument_kind(node, position, *ty)?,
                        (arguments_builder, Ty::Opaque),
                        (*value, *ty),
                    );
                }
                let pointer = self.module.target_config().pointer_type();
                let address_bits =
                    self.shim_call(node, OpKind::FrameAddress, arguments_builder, zero);
                let address = if pointer == types::I64 {
                    address_bits
                } else {
                    self.builder.ins().ireduce(pointer, address_bits)
                };
                let function_ref = self.module.declare_func_in_func(callee, self.builder.func);
                if self.recursive_group.contains_key(function) {
                    let same_group = self.is_recursive_call(*function);
                    if same_group && !tail_position {
                        let recursive_result_ty = if matches!(result_ty, Ty::Int(..)) {
                            Ty::Opaque
                        } else {
                            result_ty
                        };
                        return self.emit_suspended_recursive_call(
                            node,
                            callee,
                            arguments_builder,
                            recursive_result_ty,
                        );
                    }
                    let same_group_tail = same_group && tail_position;
                    let (return_function, return_data) = if same_group_tail {
                        (self.return_function, self.return_data)
                    } else {
                        let identity = self
                            .identity_continuation
                            .ok_or_else(|| fault("jit-identity-continuation-present"))?;
                        let identity_ref = self
                            .module
                            .declare_func_in_func(identity, self.builder.func);
                        let function = self.builder.ins().func_addr(pointer, identity_ref);
                        let data = self.builder.ins().iconst(pointer, 0);
                        (Some(function), Some(data))
                    };
                    let return_function =
                        return_function.ok_or_else(|| fault("jit-return-function-present"))?;
                    let return_data =
                        return_data.ok_or_else(|| fault("jit-return-data-present"))?;
                    if same_group_tail {
                        let _ = self.shim_call(node, OpKind::FrameEnter, arguments_builder, zero);
                        let result = self.builder.ins().iconst(types::I64, 0);
                        self.builder.ins().return_call(
                            function_ref,
                            &[self.context, address, return_function, return_data],
                        );
                        self.terminated = true;
                        return Ok((result, result_ty));
                    }
                    let _ = self.shim_call(node, OpKind::FrameEnter, arguments_builder, zero);
                    let call = self.builder.ins().call(
                        function_ref,
                        &[self.context, address, return_function, return_data],
                    );
                    let result = self.builder.inst_results(call)[0];
                    self.leave_on_failure();
                    let _ = self.shim_call(node, OpKind::FrameLeave, arguments_builder, zero);
                    return Ok((
                        result,
                        if matches!(result_ty, Ty::Int(..)) {
                            Ty::Opaque
                        } else {
                            result_ty
                        },
                    ));
                }
                if tail_position && self.is_recursive_call(*function) {
                    let _ = self.shim_call(node, OpKind::FrameEnter, arguments_builder, zero);
                    let result = self.builder.ins().iconst(types::I64, 0);
                    self.builder
                        .ins()
                        .return_call(function_ref, &[self.context, address]);
                    self.terminated = true;
                    return Ok((result, result_ty));
                }
                let _ = self.shim_call(node, OpKind::FrameEnter, arguments_builder, zero);
                let call = self
                    .builder
                    .ins()
                    .call(function_ref, &[self.context, address]);
                let result = self.builder.inst_results(call)[0];
                self.leave_on_failure();
                let _ = self.shim_call(node, OpKind::FrameLeave, arguments_builder, zero);
                // The callee returns its body register in the representation of
                // its recorded result type, so the call keeps that type.
                Ok((result, result_ty))
            }
            _ => Err(self.unsupported(node)),
        }
    }

    fn emit_connective(
        &mut self,
        node: CheckedNode<'_>,
        (connective, left, right): (
            Connective,
            filament_checked::node::NodeId,
            filament_checked::node::NodeId,
        ),
        depth: usize,
    ) -> Result<(Clif, Ty), Failure> {
        let (selector, left_ty) = self.emit(node.at(left), depth + 1)?;
        if left_ty != Ty::Boolean {
            return Err(self.unsupported(node));
        }
        let (skip, evaluate, merge) = (
            self.builder.create_block(),
            self.builder.create_block(),
            self.builder.create_block(),
        );
        self.builder.append_block_param(merge, types::I64);
        // The left operand alone decides `and` when false, `or` when true and
        // `implies` when false; the decided result is retained (charged) like
        // any other connective result.
        let (decided, when_decided) = match connective {
            Connective::And => (false, false),
            Connective::Or => (true, true),
            Connective::Implies => (true, false),
        };
        if when_decided {
            self.builder.ins().brif(selector, skip, &[], evaluate, &[]);
        } else {
            self.builder.ins().brif(selector, evaluate, &[], skip, &[]);
        }
        self.builder.switch_to_block(skip);
        let constant = self.builder.ins().iconst(types::I64, i64::from(decided));
        let zero = self.builder.ins().iconst(types::I64, 0);
        let retained = self.shim_call(node, OpKind::Retain, constant, zero);
        self.builder.ins().jump(merge, &[retained.into()]);
        self.builder.switch_to_block(evaluate);
        let (value, right_ty) = self.emit(node.at(right), depth + 1)?;
        if right_ty != Ty::Boolean {
            return Err(self.unsupported(node));
        }
        let zero = self.builder.ins().iconst(types::I64, 0);
        let retained = self.shim_call(node, OpKind::Retain, value, zero);
        self.builder.ins().jump(merge, &[retained.into()]);
        self.builder.switch_to_block(merge);
        let joined = self.builder.block_params(merge)[0];
        Ok((joined, Ty::Boolean))
    }

    #[implements("FR-560-AC-2", "FR-1056-AC-1", "FR-1056-AC-2", "FR-1056-AC-3")]
    fn emit_if(
        &mut self,
        node: CheckedNode<'_>,
        (condition, then, otherwise): (
            filament_checked::node::NodeId,
            filament_checked::node::NodeId,
            filament_checked::node::NodeId,
        ),
        depth: usize,
        tail_position: bool,
    ) -> Result<(Clif, Ty), Failure> {
        let (selector, condition_ty) = self.emit(node.at(condition), depth + 1)?;
        if condition_ty != Ty::Boolean {
            return Err(self.unsupported(node));
        }
        let (then_block, else_block, then_exit, else_exit, merge) = (
            self.builder.create_block(),
            self.builder.create_block(),
            self.builder.create_block(),
            self.builder.create_block(),
            self.builder.create_block(),
        );
        self.builder.append_block_param(then_exit, types::I64);
        self.builder.append_block_param(else_exit, types::I64);
        self.builder.append_block_param(merge, types::I64);
        self.builder
            .ins()
            .brif(selector, then_block, &[], else_block, &[]);
        let completed_before_arms = self
            .evaluation_frames
            .last()
            .map_or(0, |frame| frame.completed.len());
        self.builder.switch_to_block(then_block);
        let (taken, then_ty) = if tail_position {
            self.emit_tail(node.at(then), depth + 1)?
        } else {
            self.emit(node.at(then), depth + 1)?
        };
        let then_terminated = self.terminated;
        if !then_terminated {
            self.builder.ins().jump(then_exit, &[taken.into()]);
        }
        if let Some(frame) = self.evaluation_frames.last_mut() {
            frame.completed.truncate(completed_before_arms);
        }
        self.builder.switch_to_block(else_block);
        let (other, else_ty) = if tail_position {
            self.emit_tail(node.at(otherwise), depth + 1)?
        } else {
            self.emit(node.at(otherwise), depth + 1)?
        };
        let else_terminated = self.terminated;
        if !else_terminated {
            self.builder.ins().jump(else_exit, &[other.into()]);
        }
        let ty = match (then_ty, else_ty) {
            (Ty::Boolean, Ty::Boolean) => Ty::Boolean,
            (Ty::Int(a, b), Ty::Int(c, d)) => Ty::Int(a.min(c), b.max(d)),
            (Ty::Int(..) | Ty::Opaque, Ty::Int(..) | Ty::Opaque) => Ty::Opaque,
            _ => return Err(self.unsupported(node)),
        };
        if then_terminated {
            self.builder.switch_to_block(then_exit);
            let zero = self.builder.ins().iconst(types::I64, 0);
            self.builder.ins().return_(&[zero]);
        } else {
            self.builder.switch_to_block(then_exit);
            let taken = self.builder.block_params(then_exit)[0];
            let taken = if ty == Ty::Opaque && matches!(then_ty, Ty::Int(..)) {
                let zero = self.builder.ins().iconst(types::I64, 0);
                self.shim_call_typed(
                    node,
                    OpKind::MaterializeInteger,
                    (taken, then_ty),
                    (zero, Ty::Opaque),
                )
            } else {
                taken
            };
            self.builder.ins().jump(merge, &[taken.into()]);
        }
        if else_terminated {
            self.builder.switch_to_block(else_exit);
            let zero = self.builder.ins().iconst(types::I64, 0);
            self.builder.ins().return_(&[zero]);
        } else {
            self.builder.switch_to_block(else_exit);
            let other = self.builder.block_params(else_exit)[0];
            let other = if ty == Ty::Opaque && matches!(else_ty, Ty::Int(..)) {
                let zero = self.builder.ins().iconst(types::I64, 0);
                self.shim_call_typed(
                    node,
                    OpKind::MaterializeInteger,
                    (other, else_ty),
                    (zero, Ty::Opaque),
                )
            } else {
                other
            };
            self.builder.ins().jump(merge, &[other.into()]);
        }
        if then_terminated && else_terminated {
            self.builder.switch_to_block(merge);
            let zero = self.builder.ins().iconst(types::I64, 0);
            self.builder.ins().return_(&[zero]);
            self.terminated = true;
            return Ok((zero, ty));
        }
        self.builder.switch_to_block(merge);
        let joined = self.builder.block_params(merge)[0];
        self.terminated = false;
        Ok((joined, ty))
    }

    /// Call the kernel shim for `kind` at `node`, then leave through `exit`
    /// when the shim recorded a stop (FR-561: the status is passed up
    /// unchanged).
    fn shim_call(&mut self, node: CheckedNode<'_>, kind: OpKind, a: Clif, b: Clif) -> Clif {
        self.shim_call_with_repr(node, kind, a, b, [Repr::Handle; 2])
    }

    fn shim_call_typed(
        &mut self,
        node: CheckedNode<'_>,
        kind: OpKind,
        (a, a_ty): (Clif, Ty),
        (b, b_ty): (Clif, Ty),
    ) -> Clif {
        self.shim_call_with_repr(node, kind, a, b, [a_ty.repr(), b_ty.repr()])
    }

    fn shim_call_with_repr(
        &mut self,
        node: CheckedNode<'_>,
        kind: OpKind,
        a: Clif,
        b: Clif,
        operands: [Repr; 2],
    ) -> Clif {
        let Ok(index) = i64::try_from(self.ops.len()) else {
            self.refused = Some("jit-operation-index");
            return a;
        };
        self.ops.push(Op {
            kind,
            operands,
            location: node.location().clone(),
        });
        let function = self
            .module
            .declare_func_in_func(self.shim, self.builder.func);
        let index = self.builder.ins().iconst(types::I64, index);
        let call = self
            .builder
            .ins()
            .call(function, &[self.context, index, a, b]);
        let result = self.builder.inst_results(call)[0];
        self.leave_on_failure();
        result
    }

    /// Return from the function when the call just made recorded a stop.
    fn leave_on_failure(&mut self) {
        let failed = self.builder.ins().load(
            types::I64,
            MemFlagsData::trusted(),
            self.context,
            FAILED_OFFSET,
        );
        let next = self.builder.create_block();
        self.builder.ins().brif(failed, self.exit, &[], next, &[]);
        self.builder.switch_to_block(next);
    }
}

/// A sound interval for the kernel's `div`, `rem` or `mod` of operands in
/// the given intervals (FR-562), or `None` when no 64-bit interval is known.
///
/// The quotient is monotone in each operand while the divisor keeps one sign,
/// so its extremes are found by running the kernel, with an unlimited meter,
/// at the dividend's ends against the ends of each sign's part of the divisor
/// interval. A divisor of 0 yields no value. The remainder is not monotone
/// (`a mod 5` is 0 at both ends of `[0, 10]` and 4 in between), so its
/// interval comes from the largest divisor magnitude and the law.
fn division_interval(
    operator: IntegerDivisionOperator,
    selection: Option<AdmittedIntegerDivision>,
    (al, ah): (i128, i128),
    (bl, bh): (i128, i128),
) -> Option<(i128, i128)> {
    let remainder_law = match operator {
        IntegerDivisionOperator::Mod => Some(DivisionProfile::Euclidean),
        IntegerDivisionOperator::Rem => Some(selection?.profile()),
        IntegerDivisionOperator::Div => None,
    };
    if let Some(law) = remainder_law {
        let bound = bl
            .saturating_abs()
            .max(bh.saturating_abs())
            .saturating_sub(1)
            .max(0);
        return Some(match law {
            DivisionProfile::Euclidean => (0, bound),
            DivisionProfile::Floor if bl > 0 => (0, bound),
            DivisionProfile::Floor if bh < 0 => (-bound, 0),
            DivisionProfile::Truncating if al >= 0 => (0, bound),
            DivisionProfile::Truncating if ah <= 0 => (-bound, 0),
            DivisionProfile::Floor | DivisionProfile::Truncating => (-bound, bound),
        });
    }
    let mut meter = Meter::new(ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: u64::MAX,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    });
    // The ends of the negative and of the positive part of the divisor.
    let divisors = [bl, bh, -1, 1]
        .into_iter()
        .filter(|divisor| *divisor != 0 && (bl..=bh).contains(divisor));
    let mut interval: Option<(i128, i128)> = None;
    for divisor in divisors {
        for dividend in [al, ah] {
            let result = divide(
                operator,
                selection.as_ref(),
                &Integer::from(dividend),
                &Integer::from(divisor),
                &mut meter,
            )?;
            let Outcome::Completed(result) = result else {
                return None;
            };
            let value = i128::from(integer_to_i64(&result)?);
            interval = Some(interval.map_or((value, value), |(low, high)| {
                (low.min(value), high.max(value))
            }));
        }
    }
    // A divisor that is only ever 0 yields no value, so any interval is sound.
    Some(interval.unwrap_or((0, 0)))
}

/// The kernel call the interpreter makes for `operator` (S6a,
/// `IntegerDivision`), or `None` when `div` or `rem` has no admitted
/// selection.
pub(crate) fn divide(
    operator: IntegerDivisionOperator,
    selection: Option<&AdmittedIntegerDivision>,
    dividend: &Integer,
    divisor: &Integer,
    meter: &mut Meter,
) -> Option<Outcome<Integer>> {
    let member = match operator {
        IntegerDivisionOperator::Mod => {
            return Some(filament_eval::modulo(
                dividend,
                divisor,
                &IntegerDomain::Mathematical,
                meter,
            ))
        }
        IntegerDivisionOperator::Div => DivisionMember::Quotient,
        IntegerDivisionOperator::Rem => DivisionMember::Remainder,
    };
    Some(fsl_semantics::value::divide(
        selection?,
        member,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        meter,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A remainder with no admitted division selection has no interval, so the
    /// entry is listed unsupported at prepare instead of faulting at run time
    /// (`jit-division-selection-missing`); `mod` needs none.
    #[test]
    fn a_remainder_without_a_selection_has_no_interval() {
        assert_eq!(
            division_interval(IntegerDivisionOperator::Rem, None, (0, 10), (1, 5)),
            None
        );
        assert_eq!(
            division_interval(IntegerDivisionOperator::Mod, None, (0, 10), (1, 5)),
            Some((0, 4))
        );
    }
}
