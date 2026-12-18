// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-568 (ADR-035): the one module of `fsl-jit` that holds `unsafe` code.
//!
//! Three things need it, and nothing else in the crate does:
//!
//! 1. the `extern "C"` kernel shim, which turns the context pointer generated
//!    code passes into a reference;
//! 2. the cast of a finalized function's address to a callable entry, and the
//!    call through it;
//! 3. releasing the executable memory of a module on drop.
//!
//! The translator ([`crate::translate`]) and every kernel operation
//! ([`crate::kernel`]) are safe code. Generated code reads
//! `EntryFrame::failed` and leaves the function when a shim set it; the
//! offsets it uses are the `offset_of!` constants below.

use std::ffi::c_void;

use cranelift_codegen::ir::{types, AbiParam};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module};
use filament_exact::Meter;
#[cfg(feature = "test-support")]
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::incomplete::UnavailableObservation;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::loss::LocatedLoss;
use filament_semantic_value::stop::Stop;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use crate::invariant::JitInvariant;
use crate::kernel::{self, Halt as KernelHalt, KernelState};
use crate::translate::Op;

/// One Cranelift relocation captured from a generated block for integration tests.
#[cfg(feature = "test-support")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelocationForTest {
    /// Function ID of the block that owns the relocation.
    pub block: u32,
    /// Relocation offset within the block.
    pub offset: u32,
    /// Cranelift relocation kind.
    pub kind: String,
    /// User function ID when the relocation names a function in this module.
    pub target_function: Option<(u32, u32)>,
    /// Whether the relocation is a local label rather than an external target.
    pub local_label: bool,
    /// Human-readable target for non-function targets and diagnostics.
    pub target: String,
}

/// Relocation records captured from a prepared JIT value for tests.
#[cfg(feature = "test-support")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelocationsForTest {
    /// ID of the imported kernel shim.
    pub kernel_shim: u32,
    /// Relocations grouped by generated function ID.
    pub blocks: Vec<GeneratedBlockForTest>,
}

/// Aggregate relocation result for a run that prepares many generated units.
#[cfg(feature = "test-support")]
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RelocationRunForTest {
    /// Number of generated blocks inspected.
    pub blocks: usize,
    /// Number of relocation records that target the kernel shim.
    pub kernel_shim_targets: usize,
    /// Number of compiled entries whose recorded signatures were checked.
    pub entry_signatures: usize,
    /// Number of compiled entries whose recorded signature was not the ABI entry signature.
    pub bad_entry_signatures: usize,
    /// Unexpected targets or indirect calls, with block attribution.
    pub findings: Vec<String>,
}

/// A generated block and the relocations and indirect calls it contains.
#[cfg(feature = "test-support")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GeneratedBlockForTest {
    /// Cranelift function ID.
    pub function: u32,
    /// Relocations emitted by Cranelift for this function.
    pub relocations: Vec<RelocationForTest>,
    /// Function targets of indirect calls; `None` means the pointer came
    /// from a value other than a `func_addr` relocation.
    pub indirect_call_targets: Vec<Option<(u32, u32)>>,
}

#[cfg(feature = "test-support")]
impl RelocationsForTest {
    /// Return unexpected external targets and indirect calls for this prepared value.
    #[must_use]
    pub fn unexpected_call_targets(&self) -> Vec<String> {
        let prepared = self
            .blocks
            .iter()
            .map(|block| block.function)
            .collect::<std::collections::BTreeSet<_>>();
        let mut findings = Vec::new();
        for block in &self.blocks {
            for relocation in &block.relocations {
                if relocation.local_label {
                    continue;
                }
                match relocation.target_function {
                    Some((0, index)) if index == self.kernel_shim || prepared.contains(&index) => {}
                    _ => findings.push(format!(
                        "block u0:{} relocates to {}",
                        block.function, relocation.target
                    )),
                }
            }
            for target in &block.indirect_call_targets {
                let Some((namespace, index)) = target else {
                    findings.push(format!(
                        "block u0:{} has an indirect call through a non-function pointer",
                        block.function
                    ));
                    continue;
                };
                let absolute_shim = *namespace == 0
                    && *index == self.kernel_shim
                    && block.relocations.iter().any(|relocation| {
                        relocation.target_function == Some((*namespace, *index))
                            && relocation.kind == "Abs8"
                    });
                if !absolute_shim {
                    findings.push(format!(
                        "block u0:{} has an indirect call without an absolute kernel-shim relocation",
                        block.function
                    ));
                }
            }
        }
        findings
    }
}

#[cfg(feature = "test-support")]
std::thread_local! {
    static TEST_RELOCATIONS: std::cell::RefCell<Vec<GeneratedBlockForTest>> = const { std::cell::RefCell::new(Vec::new()) };
    static TEST_KERNEL_SHIM: std::cell::Cell<Option<u32>> = const { std::cell::Cell::new(None) };
    static TEST_RELOCATION_RUN: std::cell::RefCell<Option<RelocationRunForTest>> = const { std::cell::RefCell::new(None) };
    static CANCEL_BEFORE_FIRST_CHARGE: std::cell::RefCell<Option<Cancel>> = const { std::cell::RefCell::new(None) };
}

#[cfg(feature = "test-support")]
/// Arm deterministic cancellation after call entry but before its first meter charge.
pub fn cancel_before_first_charge_for_test(cancel: Cancel) {
    CANCEL_BEFORE_FIRST_CHARGE.with(|pending| *pending.borrow_mut() = Some(cancel));
}

#[cfg(feature = "test-support")]
pub(crate) fn cancel_before_first_charge_if_armed() {
    CANCEL_BEFORE_FIRST_CHARGE.with(|pending| {
        if let Some(cancel) = pending.borrow_mut().take() {
            cancel.cancel(CancelCause::Requested);
        }
    });
}

#[cfg(feature = "test-support")]
/// Begin collecting generated block relocations and entry signatures for a
/// parity run.
pub fn begin_relocation_run_for_test() {
    TEST_RELOCATION_RUN.with(|run| *run.borrow_mut() = Some(RelocationRunForTest::default()));
}

#[cfg(feature = "test-support")]
/// Finish collecting generated block relocations and entry signatures.
///
/// Returns an empty summary when collection was not started on this thread.
pub fn finish_relocation_run_for_test() -> RelocationRunForTest {
    TEST_RELOCATION_RUN.with(|run| run.borrow_mut().take().unwrap_or_default())
}

#[cfg(feature = "test-support")]
pub(crate) fn record_entry_signatures_for_test(total: usize, bad: usize) {
    TEST_RELOCATION_RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            run.entry_signatures += total;
            run.bad_entry_signatures += bad;
        }
    });
}

#[cfg(feature = "test-support")]
pub(crate) fn clear_relocations_for_test() {
    TEST_RELOCATIONS.with(|records| records.borrow_mut().clear());
    TEST_KERNEL_SHIM.with(|shim| shim.set(None));
}

#[cfg(feature = "test-support")]
pub(crate) fn set_kernel_shim_for_test(shim: cranelift_module::FuncId) {
    TEST_KERNEL_SHIM.with(|recorded| recorded.set(Some(shim.as_u32())));
}

#[cfg(feature = "test-support")]
pub(crate) fn record_relocations_for_test(
    function: cranelift_module::FuncId,
    context: &cranelift_codegen::Context,
) {
    use cranelift_codegen::ir::ExternalName;
    use cranelift_codegen::RelocTarget;

    let relocations = context
        .compiled_code()
        .map(|code| {
            code.buffer
                .relocs()
                .iter()
                .map(|relocation| {
                    let (target_function, target) = match &relocation.target {
                        RelocTarget::ExternalName(ExternalName::User(reference)) => {
                            let name = &context.func.params.user_named_funcs()[*reference];
                            (
                                Some((name.namespace, name.index)),
                                format!("u{}:{}", name.namespace, name.index),
                            )
                        }
                        RelocTarget::ExternalName(name) => (None, name.display(None).to_string()),
                        RelocTarget::Label(label) => (None, format!("func+{label}")),
                    };
                    RelocationForTest {
                        block: function.as_u32(),
                        offset: relocation.offset,
                        kind: format!("{:?}", relocation.kind),
                        target_function,
                        local_label: matches!(&relocation.target, RelocTarget::Label(_)),
                        target,
                    }
                })
                .collect()
        })
        .unwrap_or_default();
    let mut indirect_call_targets = Vec::new();
    for block in context.func.layout.blocks() {
        for instruction in context.func.layout.block_insts(block) {
            use cranelift_codegen::ir::Opcode;
            let data = &context.func.dfg.insts[instruction];
            if !matches!(
                data.opcode(),
                Opcode::CallIndirect | Opcode::ReturnCallIndirect
            ) {
                continue;
            }
            let function_address = context
                .func
                .dfg
                .inst_args(instruction)
                .first()
                .copied()
                .and_then(|callee| context.func.dfg.value_def(callee).inst())
                .and_then(|definition| match &context.func.dfg.insts[definition] {
                    cranelift_codegen::ir::InstructionData::FuncAddr { func_ref, .. } => {
                        let external = &context.func.dfg.ext_funcs[*func_ref];
                        match &external.name {
                            ExternalName::User(reference) => context
                                .func
                                .params
                                .user_named_funcs()
                                .get(*reference)
                                .map(|name| (name.namespace, name.index)),
                            _ => None,
                        }
                    }
                    _ => None,
                });
            indirect_call_targets.push(function_address);
        }
    }
    TEST_RELOCATIONS.with(|all| {
        all.borrow_mut().push(GeneratedBlockForTest {
            function: function.as_u32(),
            relocations,
            indirect_call_targets,
        })
    });
}

#[cfg(feature = "test-support")]
pub(crate) fn take_relocations_for_test() -> RelocationsForTest {
    let blocks = TEST_RELOCATIONS.with(|records| std::mem::take(&mut *records.borrow_mut()));
    let kernel_shim = TEST_KERNEL_SHIM.with(|shim| shim.get().unwrap_or(u32::MAX));
    let snapshot = RelocationsForTest {
        kernel_shim,
        blocks,
    };
    TEST_RELOCATION_RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            run.blocks += snapshot.blocks.len();
            run.kernel_shim_targets += snapshot
                .blocks
                .iter()
                .flat_map(|block| &block.relocations)
                .filter(|relocation| relocation.target_function == Some((0, snapshot.kernel_shim)))
                .count();
            run.findings.extend(snapshot.unexpected_call_targets());
        }
    });
    snapshot
}

/// Why the backend stopped a run.
pub(crate) enum Halt {
    /// A kernel stop, at the node that made the call.
    Stop(Stop, ExpressionLocation),
    /// A semantic incomplete result from a collection operation.
    FamilyIncomplete(Box<UnavailableObservation>, ExpressionLocation),
    /// A backend invariant broke.
    Fault(&'static str),
}

/// FR-561: the fixed set of kernel entry points generated code may call.
/// This backend's table has one entry, the shim, which dispatches on the
/// operation table by index.
#[derive(Clone, Copy)]
pub(crate) struct KernelTable {
    shim: unsafe extern "C" fn(*mut c_void, i64, i64, i64) -> i64,
}

impl KernelTable {
    /// The shim this table lists.
    pub(crate) fn shim(self) -> unsafe extern "C" fn(*mut c_void, i64, i64, i64) -> i64 {
        self.shim
    }
}

/// FR-568: the frame generated code runs over. Generated code reads
/// `failed`, `arguments` and `result` at the offsets [`FAILED_OFFSET`],
/// [`ARGUMENTS_OFFSET`] and [`RESULT_OFFSET`]; every other field is read only
/// by `exec`. The kernel table is the module's imported shim symbol
/// (registered in [`Machine::new`]), so the frame does not carry it.
#[repr(C)]
pub(crate) struct EntryFrame<'a> {
    failed: u64,
    arguments: *const i64,
    result: i64,
    state: KernelState<'a>,
    ops: &'a [Op],
    halt: Option<Halt>,
    /// The depth when the entry returned, kept because unwinding the open
    /// activations brings `state.frame_depth` back to 0.
    exit_frame_depth: u32,
}

/// The `repr(C)` offset of `EntryFrame::failed`.
pub(crate) const FAILED_OFFSET: i32 = std::mem::offset_of!(EntryFrame<'static>, failed) as i32;
/// The `repr(C)` offset of `EntryFrame::arguments`.
pub(crate) const ARGUMENTS_OFFSET: i32 =
    std::mem::offset_of!(EntryFrame<'static>, arguments) as i32;
/// The `repr(C)` offset of `EntryFrame::result`.
pub(crate) const RESULT_OFFSET: i32 = std::mem::offset_of!(EntryFrame<'static>, result) as i32;

impl<'a> EntryFrame<'a> {
    /// A frame with nothing failed, metering into `meter`.
    #[implements("NFR-130-AC-5")]
    pub(crate) fn new(
        meter: &'a mut Meter,
        ops: &'a [Op],
        graph: &'a SourceCheckedGraph,
        environment: Option<&'a ObjectEnvironment>,
        initial_live_occurrences: u64,
        live_occurrence_limit: u64,
    ) -> Self {
        Self {
            failed: 0,
            arguments: std::ptr::null(),
            result: 0,
            state: KernelState::new(
                meter,
                graph,
                environment,
                initial_live_occurrences,
                live_occurrence_limit,
            ),
            ops,
            halt: None,
            exit_frame_depth: 0,
        }
    }

    /// Why the run stopped, if it did.
    pub(crate) fn into_halt(self) -> Option<Halt> {
        self.halt
    }

    #[implements("FR-1056-AC-3")]
    fn finish_entry(&mut self, status: u32) -> Result<Status, EntryRefusal> {
        let exit_frame_depth = self.state.frame_depth;
        if let Err(invariant) = self.state.unwind_calls() {
            self.halt = Some(Halt::Fault(invariant.invariant()));
            self.failed = 1;
            return Err(EntryRefusal::Status);
        }
        self.exit_frame_depth = exit_frame_depth;
        match status {
            0 => Ok(Status::Completed),
            1 => Ok(Status::Stopped),
            _ => Err(EntryRefusal::Status),
        }
    }

    pub(crate) fn peak_live_occurrences(&self) -> u64 {
        self.state.peak_live_occurrences
    }

    pub(crate) fn frame_depth(&self) -> u32 {
        self.exit_frame_depth
    }

    /// The value the entry returned.
    pub(crate) fn result(&self) -> i64 {
        self.result
    }

    /// Store an exact value and return its register handle.
    pub(crate) fn store_value(
        &mut self,
        value: filament_exact::Value,
    ) -> Result<i64, JitInvariant> {
        let index = i64::try_from(self.state.values.len())
            .map_err(|_| JitInvariant::ValueHandleOverflow)?;
        self.state.values.push(value);
        Ok(index)
    }

    /// Read an exact value from a register handle.
    pub(crate) fn value(&self, handle: i64) -> Option<&filament_exact::Value> {
        usize::try_from(handle)
            .ok()
            .and_then(|index| self.state.values.get(index))
    }

    /// Clone the exact value returned in the result register.
    pub(crate) fn result_value(&self) -> Option<filament_exact::Value> {
        self.value(self.result).cloned()
    }

    /// The loss records produced by completed kernel operations.
    pub(crate) fn losses(&self) -> &[LocatedLoss] {
        &self.state.losses
    }
}

/// The kernel shim every generated operation calls: `(frame, op index,
/// left, right) -> value`. On a stop it records the stop and the node's
/// location in the frame, sets `failed`, and returns 0; the generated code
/// then returns without another call.
///
/// # Safety
/// `frame` is the `*mut EntryFrame` that [`Entry::call`] passed to the
/// generated function: valid, exclusively borrowed for the call, and not
/// aliased while the generated function runs.
unsafe extern "C" fn shim(frame: *mut c_void, node: i64, a: i64, b: i64) -> i64 {
    // SAFETY: `frame` is the `&mut EntryFrame` that `Entry::call` passed to
    // the generated function, which passes it back unchanged to every shim
    // call; the frame outlives the call and nothing else aliases it while the
    // generated function runs.
    let frame = unsafe { &mut *frame.cast::<EntryFrame<'_>>() };
    let Some(op) = usize::try_from(node)
        .ok()
        .and_then(|index| frame.ops.get(index))
    else {
        frame.halt = Some(Halt::Fault("jit-shim-operation-index"));
        frame.failed = 1;
        return 0;
    };
    match kernel::run(op, a, b, &mut frame.state) {
        Ok(value) => value,
        Err(KernelHalt::Stop(stop)) => {
            frame.halt = Some(Halt::Stop(stop, op.location.clone()));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::FamilyIncomplete(cause)) => {
            frame.halt = Some(Halt::FamilyIncomplete(cause, op.location.clone()));
            frame.failed = 1;
            0
        }
        Err(KernelHalt::Fault(invariant)) => {
            frame.halt = Some(Halt::Fault(invariant));
            frame.failed = 1;
            0
        }
    }
}

/// The declared kernel shim of a module.
pub(crate) struct Shim(FuncId);

impl Shim {
    pub(crate) fn id(&self) -> FuncId {
        self.0
    }
}

/// A module of generated functions and the executable memory behind them.
pub(crate) struct Machine {
    module: Option<JITModule>,
}

/// Why a machine could not be initialized or finalized.
pub(crate) enum MachineError {
    /// The target/configuration is unavailable or inconsistent.
    Unavailable,
    /// The OS refused an executable allocation.
    ExecutableMemoryRefused,
}

impl Machine {
    /// A module with the kernel shim declared, built for the host. The
    /// generated code is position-dependent only through the shim's address,
    /// and Cranelift reads no ambient clock, so equal inputs give equal code.
    #[implements("FR-1056-AC-2")]
    pub(crate) fn new() -> Result<(Self, Shim), MachineError> {
        let mut flags = settings::builder();
        flags
            .set("opt_level", "speed")
            .map_err(|_| MachineError::Unavailable)?;
        flags
            .set("is_pic", "false")
            .map_err(|_| MachineError::Unavailable)?;
        flags
            .set("preserve_frame_pointers", "true")
            .map_err(|_| MachineError::Unavailable)?;
        let isa = cranelift_native::builder()
            .map_err(|_| MachineError::Unavailable)?
            .finish(settings::Flags::new(flags))
            .map_err(|_| MachineError::Unavailable)?;
        let mut builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        builder.symbol("fsl_jit_shim", KernelTable { shim }.shim() as *const u8);
        let mut module = JITModule::new(builder);
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        for ty in [pointer, types::I64, types::I64, types::I64] {
            signature.params.push(AbiParam::new(ty));
        }
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_function("fsl_jit_shim", Linkage::Import, &signature)
            .map_err(|_| MachineError::Unavailable)?;
        Ok((
            Self {
                module: Some(module),
            },
            Shim(id),
        ))
    }

    /// The module generated functions are defined in.
    pub(crate) fn module(&mut self) -> &mut JITModule {
        self.module
            .as_mut()
            .unwrap_or_else(|| unreachable!("a module is present until drop"))
    }

    /// Make every defined function callable.
    pub(crate) fn finalize(&mut self) -> Result<(), MachineError> {
        self.module()
            .finalize_definitions()
            .map_err(|error| match error {
                cranelift_module::ModuleError::Allocation { .. } => {
                    MachineError::ExecutableMemoryRefused
                }
                _ => MachineError::Unavailable,
            })
    }

    /// The callable entry of the finalized function `id`, taking `arity`
    /// arguments of 64 bits, with the signature the translator recorded for it.
    pub(crate) fn entry(&mut self, id: FuncId, arity: usize, signature: Signature) -> Entry {
        let address = self.module().get_finalized_function(id);
        Entry {
            address,
            arity,
            signature,
        }
    }
}

#[cfg(all(test, feature = "test-support"))]
mod relocation_tests {
    use super::*;
    use cranelift_codegen::ir::{types, InstBuilder, MemFlagsData};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

    fn machine() -> (Machine, Shim) {
        match Machine::new() {
            Ok(machine) => machine,
            Err(_) => panic!("the host JIT is available"),
        }
    }

    fn finish_recording(
        id: FuncId,
        context: &cranelift_codegen::Context,
        shim: &Shim,
    ) -> RelocationsForTest {
        clear_relocations_for_test();
        set_kernel_shim_for_test(shim.id());
        record_relocations_for_test(id, context);
        take_relocations_for_test()
    }

    #[test]
    fn an_extracted_direct_call_to_an_unlisted_import_is_rejected() {
        let (mut machine, shim) = machine();
        let module = machine.module();
        let mut target_signature = module.make_signature();
        target_signature.returns.push(AbiParam::new(types::I64));
        let target = module
            .declare_function("test_unlisted_target", Linkage::Import, &target_signature)
            .expect("the adversarial import is declared");
        let mut signature = module.make_signature();
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .expect("the probe entry is declared");
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.switch_to_block(entry);
            let target = module.declare_func_in_func(target, builder.func);
            let call = builder.ins().call(target, &[]);
            let result = builder.inst_results(call)[0];
            builder.ins().return_(&[result]);
            builder.seal_all_blocks();
            builder.finalize(module.target_config());
        }
        module
            .define_function(id, &mut context)
            .expect("the probe code compiles");

        let records = finish_recording(id, &context, &shim);
        assert!(
            !records.unexpected_call_targets().is_empty(),
            "extraction must retain the actual forbidden relocation: {:?}",
            records.blocks
        );
    }

    #[test]
    fn an_extracted_indirect_call_loaded_from_memory_is_rejected() {
        let (mut machine, shim) = machine();
        let module = machine.module();
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.params.push(AbiParam::new(pointer));
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .expect("the probe entry is declared");
        let mut context = module.make_context();
        context.func.signature = signature;
        let mut callee_signature = module.make_signature();
        callee_signature.returns.push(AbiParam::new(types::I64));
        let callee_signature = context.func.dfg.signatures.push(callee_signature);
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.append_block_params_for_function_params(entry);
            builder.switch_to_block(entry);
            let address = builder.block_params(entry)[0];
            let function = builder
                .ins()
                .load(types::I64, MemFlagsData::new(), address, 0);
            let call = builder.ins().call_indirect(callee_signature, function, &[]);
            let result = builder.inst_results(call)[0];
            builder.ins().return_(&[result]);
            builder.seal_all_blocks();
            builder.finalize(module.target_config());
        }
        module
            .define_function(id, &mut context)
            .expect("the probe code compiles");

        let records = finish_recording(id, &context, &shim);
        assert!(
            records
                .unexpected_call_targets()
                .iter()
                .any(|finding| finding.contains("non-function pointer")),
            "extraction must retain the frame-loaded indirect call: {:?}",
            records.blocks
        );
    }

    #[test]
    fn an_indirect_call_requires_an_absolute_relocation_to_the_kernel_shim() {
        let (mut machine, shim) = machine();
        let module = machine.module();
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_anonymous_function(&signature)
            .expect("the probe entry is declared");
        let mut context = module.make_context();
        context.func.signature = signature;
        let shim_ref = module.declare_func_in_func(shim.id(), &mut context.func);
        let address = context.func.dfg.ext_funcs[shim_ref].signature;
        let mut builder_context = FunctionBuilderContext::new();
        {
            let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
            let entry = builder.create_block();
            builder.switch_to_block(entry);
            let function = builder.ins().func_addr(pointer, shim_ref);
            let args = [
                builder.ins().iconst(pointer, 0),
                builder.ins().iconst(types::I64, 0),
                builder.ins().iconst(types::I64, 0),
                builder.ins().iconst(types::I64, 0),
            ];
            let call = builder.ins().call_indirect(address, function, &args);
            let result = builder.inst_results(call)[0];
            builder.ins().return_(&[result]);
            builder.seal_all_blocks();
            builder.finalize(module.target_config());
        }
        module
            .define_function(id, &mut context)
            .expect("the probe code compiles");

        let records = finish_recording(id, &context, &shim);
        assert!(records.unexpected_call_targets().is_empty(), "{records:?}");
        assert!(records.blocks.iter().any(|block| {
            block.indirect_call_targets == [Some((0, records.kernel_shim))]
                && block
                    .relocations
                    .iter()
                    .any(|relocation| relocation.kind == "Abs8")
        }));
    }
}

impl Drop for Machine {
    fn drop(&mut self) {
        if let Some(module) = self.module.take() {
            // SAFETY: no entry of this module is called after the machine is
            // dropped: `Entry` is stored beside the machine in one prepared
            // value, and the machine is its last field.
            unsafe { module.free_memory() };
        }
    }
}

/// The signature of an entry as recorded at generation, read from the
/// Cranelift signature the translator declared: the parameter count, whether
/// the first parameter is a pointer, and whether the result is a `u32`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Signature {
    parameters: u8,
    first_is_pointer: bool,
    returns_u32: bool,
}

/// The one entry signature, `extern "C" fn(*const EntryFrame) -> u32`.
pub(crate) const ENTRY_SIGNATURE: Signature = Signature {
    parameters: 1,
    first_is_pointer: true,
    returns_u32: true,
};

impl Signature {
    /// What `signature` declares, `pointer` being the host pointer type.
    pub(crate) fn of(signature: &cranelift_codegen::ir::Signature, pointer: types::Type) -> Self {
        Self {
            parameters: u8::try_from(signature.params.len()).unwrap_or(u8::MAX),
            first_is_pointer: signature
                .params
                .first()
                .is_some_and(|parameter| parameter.value_type == pointer),
            returns_u32: matches!(signature.returns.as_slice(), [r] if r.value_type == types::I32),
        }
    }

    /// A signature with `parameters` parameters returning a `u32` or not.
    #[cfg(feature = "test-support")]
    pub(crate) const fn for_test(parameters: u8, returns_u32: bool) -> Self {
        Self {
            parameters,
            first_is_pointer: true,
            returns_u32,
        }
    }

    /// The pair a test reads: parameter count and `u32` result.
    #[cfg(feature = "test-support")]
    pub(crate) const fn shape(self) -> (u8, bool) {
        (self.parameters, self.returns_u32)
    }

    /// Whether this signature matches `extern "C" fn(*const EntryFrame) -> u32`.
    #[cfg(feature = "test-support")]
    pub(crate) const fn is_entry_signature(self) -> bool {
        self.parameters == ENTRY_SIGNATURE.parameters
            && self.first_is_pointer == ENTRY_SIGNATURE.first_is_pointer
            && self.returns_u32 == ENTRY_SIGNATURE.returns_u32
    }
}

/// How an entry stopped, in the closed status type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Status {
    /// The body ran to its result.
    Completed,
    /// A kernel call recorded a stop in the frame.
    Stopped,
}

/// Why `PreparedJit` refused to enter or accept an entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EntryRefusal {
    /// The recorded signature is not the entry signature; nothing was called.
    Signature,
    /// The function returned a status outside the closed status type.
    Status,
    /// Fewer arguments than the function reads.
    Arity,
}

/// A finalized generated function `(frame) -> status`.
#[derive(Clone, Copy)]
pub(crate) struct Entry {
    address: *const u8,
    arity: usize,
    signature: Signature,
}

#[cfg(feature = "test-support")]
extern "C" fn out_of_range_status(_frame: *const c_void) -> u32 {
    u32::MAX
}

impl Entry {
    /// The same entry with `signature` recorded in place of the real one
    /// (a test hook for FR-568-AC-3).
    #[cfg(feature = "test-support")]
    pub(crate) fn with_recorded_signature(self, signature: Signature) -> Self {
        Self { signature, ..self }
    }

    /// An entry that returns a status outside the closed status type
    /// (a test hook for FR-568-AC-3).
    #[cfg(feature = "test-support")]
    pub(crate) fn returning_out_of_range_status(self) -> Self {
        Self {
            address: out_of_range_status as *const u8,
            ..self
        }
    }

    /// The signature recorded at generation.
    #[cfg(feature = "test-support")]
    pub(crate) const fn recorded(self) -> Signature {
        self.signature
    }

    /// Call the function over `frame` with `arguments`, one 64-bit slot per
    /// parameter.
    #[implements("FR-1056-AC-3")]
    #[implements("FR-568-AC-3")]
    pub(crate) fn call(
        self,
        frame: &mut EntryFrame<'_>,
        arguments: &[i64],
    ) -> Result<Status, EntryRefusal> {
        if self.signature != ENTRY_SIGNATURE {
            return Err(EntryRefusal::Signature);
        }
        if arguments.len() < self.arity {
            return Err(EntryRefusal::Arity);
        }
        frame.arguments = arguments.as_ptr();
        // SAFETY: `address` is the finalized code of a function the
        // translator built with exactly the entry signature (checked above
        // against the signature recorded at generation): one pointer
        // parameter and a `u32` result. It reads at most `arity` slots of
        // `arguments`, checked above; `frame` is valid and unaliased for the
        // call; the module that owns the code is alive (see `Drop for
        // Machine`).
        let function: extern "C" fn(*const c_void) -> u32 =
            unsafe { std::mem::transmute(self.address) };
        let status = function(std::ptr::from_mut(frame).cast_const().cast());
        frame.finish_entry(status)
    }
}

#[cfg(test)]
mod exit_tests {
    use super::*;
    use crate::translate::{OpKind, Repr};
    use filament_eval::{CallFailure, FamilyOutcome, FamilyResult};
    use filament_exact::{Cancel, CancelCause, ScalarLimits};
    use filament_semantic_value::catalog::InternalFault;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::location::ExpressionOwner;
    use filament_semantic_value::value_path::{
        InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath,
        ValuePathStep, ValuePathSubject,
    };
    use fsl_eval::value::S6aRewardEvaluator;
    use fsl_semantics::check::PackageDeclarations;
    use ix_trace_rs::trace;

    #[trace("FR-561-AC-4", "FR-568-AC-5")]
    #[test]
    fn entry_frame_fields_do_not_contain_function_pointers_or_kernel_table() {
        fn assert_field_type<T: ?Sized>(_: &T) {
            let name = std::any::type_name::<T>();
            assert!(
                !name.contains("fn("),
                "unexpected function pointer field: {name}"
            );
            assert!(
                !name.contains("KernelTable"),
                "unexpected table field: {name}"
            );
        }

        // New fields require a corresponding explicit type check here.
        let declaration = include_str!("exec.rs")
            .split("pub(crate) struct EntryFrame")
            .nth(1)
            .expect("the frame declaration exists")
            .split_once("\n}")
            .expect("the frame declaration closes")
            .0;
        let field_count = declaration
            .lines()
            .filter(|line| {
                let line = line.trim();
                !line.is_empty() && !line.starts_with("///") && line.contains(':')
            })
            .count();
        assert_eq!(field_count, 7, "review new EntryFrame fields explicitly");

        let package = package();
        let mut meter = Meter::new(ScalarLimits {
            integer_bits: 1024,
            decimal_digits: 1024,
            scale_expansion: 1024,
            text_input_bytes: 1024,
            text_scalars: 1024,
            normalized_scalars: 1024,
            unit_edges: 1024,
            value_occurrences: 1024,
            work_units: 1024,
            result_units: 1024,
            projection_bytes: 1024,
        });
        let frame = EntryFrame::new(&mut meter, &[], package.checker_record(), None, 0, 16);
        assert_field_type(&frame.failed);
        assert_field_type(&frame.arguments);
        assert_field_type(&frame.result);
        assert_field_type(&frame.state);
        assert_field_type(&frame.ops);
        assert_field_type(&frame.halt);
        assert_field_type(&frame.exit_frame_depth);
    }

    fn package() -> fsl_package::CheckedPackage {
        let context = fsl_cst::ParserContext::new();
        let parsed = fsl_cst::parse(
            &context,
            fsl_foundation::SourceIdentity::new("fixture", "exit"),
            "exit.native",
            b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(): Boolean pure { true }",
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("exit fixture parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("exit fixture forms");
        let declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            Vec::new(),
            Vec::new(),
        )
        .expect("exit fixture assembles");
        fsl_package::CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &S6aRewardEvaluator,
                )
                .expect("exit fixture checks"),
        )
    }

    // Seeded private handoff coverage, not an end-to-end unavailable source evaluation.
    #[trace("FR-1056-AC-3")]
    #[test]
    fn pending_family_incomplete_keeps_actual_unwind_and_exit_precedence() {
        let package = package();
        for (broken_unwind, cancelled) in [(true, true), (false, true), (false, false)] {
            let mut meter = Meter::new(ScalarLimits {
                integer_bits: 1024,
                decimal_digits: 1024,
                scale_expansion: 1024,
                text_input_bytes: 1024,
                text_scalars: 1024,
                normalized_scalars: 1024,
                unit_edges: 1024,
                value_occurrences: 1024,
                work_units: 1024,
                result_units: 1024,
                projection_bytes: 1024,
            });
            let mut frame = EntryFrame::new(&mut meter, &[], package.checker_record(), None, 0, 16);
            let location = ExpressionLocation::at(ExpressionOwner::Expression, &[2, 1]);
            let op = |kind| Op {
                kind,
                operands: [Repr::Register; 2],
                location: location.clone(),
            };
            let index = match kernel::run(&op(OpKind::FrameStart), 0, 0, &mut frame.state) {
                Ok(index) => index,
                Err(_) => panic!("real frame start succeeds"),
            };
            assert!(kernel::run(&op(OpKind::FrameEnter), index, 0, &mut frame.state).is_ok());
            assert_eq!(frame.state.frame_depth, 1);

            let observation = ObservationIdentity {
                authority: "fixture".to_owned(),
                identity: "selected-observation".to_owned(),
            };
            let path = RuntimeValuePath {
                observation: observation.clone(),
                subject: ValuePathSubject::Invocation {
                    invocation: InvocationIdentity::Observation(observation.clone()),
                    binding: InvocationBinding::Parameter("values".to_owned()),
                },
                steps: vec![ValuePathStep::Field("items".to_owned())],
            };
            let cause = UnavailableObservation::new(3)
                .attach_value_path::<std::convert::Infallible>(path, 7, &mut |_| Ok(()))
                .unwrap_or_else(|_| panic!("fixture path is funded"));
            let cause = Box::new(cause);
            let original_pointer = cause.as_ref() as *const UnavailableObservation;
            frame.halt = Some(Halt::FamilyIncomplete(cause, location.clone()));
            frame.failed = 1;
            if broken_unwind {
                // Keep the real live frame, breaking only the depth it must decrement.
                frame.state.frame_depth = 0;
            }
            let cancel = Cancel::new();
            if cancelled {
                cancel.cancel(CancelCause::Requested);
                assert!(cancel.poll());
            }
            let status = frame.finish_entry(1);
            if broken_unwind {
                assert_eq!(status, Err(EntryRefusal::Status));
                assert!(matches!(
                    frame.halt.as_ref(),
                    Some(Halt::Fault("jit-frame-depth-does-not-underflow"))
                ));
            } else {
                assert_eq!(status, Ok(Status::Stopped));
                assert_eq!(
                    frame.state.frame_depth, 0,
                    "actual unwind releases the activation"
                );
            }
            let losses = frame.losses().to_vec();
            let peak = frame.peak_live_occurrences();
            let depth = frame.frame_depth();
            let halt = frame.into_halt();
            let result = crate::prepared::finish_evaluation(
                None,
                losses,
                peak,
                depth,
                (status, halt),
                &cancel,
            );
            match (broken_unwind, cancelled, result) {
                (true, true, Err(CallFailure::Fault(fault))) => assert_eq!(
                    fault,
                    InternalFault::new("FR-568", "jit-entry-status-out-of-range"),
                    "actual unwind fault wins over both pending family and tripped cancellation",
                ),
                (false, true, Err(CallFailure::Cancelled(cause))) => {
                    assert_eq!(cause, CancelCause::Requested);
                }
                (false, false, Ok(evaluation)) => {
                    assert_eq!(evaluation.location, Some(location));
                    assert_eq!(
                        evaluation.frame_depth, 1,
                        "retains depth at the actual exit"
                    );
                    assert_eq!(evaluation.peak_live_occurrences, 1);
                    assert!(evaluation.losses.is_empty());
                    let FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) =
                        evaluation.outcome
                    else {
                        panic!("ordinary handoff retains the typed family incomplete");
                    };
                    assert!(
                        std::ptr::addr_eq(cause.as_ref(), original_pointer),
                        "the same box reaches the result"
                    );
                    assert_eq!(cause.occurrence_index(), Some(3));
                    let path = cause.value_path().expect("original source path retained");
                    assert_eq!(path.observation, observation);
                    assert!(matches!(&path.subject, ValuePathSubject::Invocation {
                        invocation: InvocationIdentity::Observation(found),
                        binding: InvocationBinding::Parameter(name),
                    } if found == &observation && name == "values"));
                    assert!(
                        matches!(&path.steps[..], [ValuePathStep::Field(name), ValuePathStep::Index(7)] if name == "items")
                    );
                }
                _ => {
                    panic!("exit precedence differs for seeded case ({broken_unwind}, {cancelled})")
                }
            }
        }
    }
}
