// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit one Cranelift function per plan function, including its resume entries.

use cranelift_codegen::binemit::Reloc;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    types, AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, Type, Value,
};
use cranelift_codegen::ir::{ExternalName, InstructionData, Opcode};
use cranelift_codegen::isa::CallConv;
#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
use cranelift_codegen::MachSrcLoc;
use cranelift_codegen::{MachReloc, RelocTarget};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_jit::JITModule;
use cranelift_module::{FuncId, Module};
use filament_exact::DivisionProfile;
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use fsl_plan::{
    CallKind, Edge, Function, FunctionId, Instr, Machine, Operation, Plan, Rep, Repr, SlotId,
    Terminator,
};
use ix_trace_rs::implements;

use crate::exec::{Shim, Signature, ARGUMENTS_OFFSET, FAILED_OFFSET, RESULT_OFFSET};
use crate::operand_pool::{OperandMeta, OperandPool, OperandRecord};
use crate::prepared::fault;
use crate::shim::{FrameOp, Op, ShimOp, Translated};

type Failed = PrepareFailure;

/// Emit a lowered plan and its callable wrappers.
#[implements("FR-1056-AC-2")]
pub(crate) fn emit<'g>(
    module: &mut JITModule,
    shim: &Shim,
    plan: Plan<'g>,
    entries: &[FunctionId],
    ops: &mut Vec<Op<'g>>,
    pool: &mut OperandPool<'g>,
    meter: &mut PrepareSteps<'_>,
) -> Result<Vec<Translated>, Failed> {
    let Plan {
        functions,
        identities,
        ops: kernel,
    } = plan;
    let pointer = module.target_config().pointer_type();
    let mut signature = module.make_signature();
    signature.call_conv = CallConv::Tail;
    signature.params.push(AbiParam::new(pointer));
    signature.params.extend([AbiParam::new(types::I64); 4]);
    signature.returns.push(AbiParam::new(types::I64));
    let ids = functions
        .iter()
        .map(|_| {
            module
                .declare_anonymous_function(&signature)
                .map_err(|_| fault("jit-declare-plan-function"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let resume_dispatch = module
        .declare_anonymous_function(&signature)
        .map_err(|_| fault("jit-declare-resume-dispatch"))?;
    let imports = shim.function_ids();
    emit_resume_dispatch(module, &signature, resume_dispatch, &ids, &imports, meter)?;
    let allowed_functions = ids
        .iter()
        .copied()
        .chain(std::iter::once(resume_dispatch))
        .chain(imports.iter().copied())
        .collect::<Vec<_>>();
    let base = ops.len();
    ops.extend(kernel.into_iter().map(|operation| Operation {
        kind: ShimOp::Kernel(operation.kind),
        operands: operation.operands,
        location: operation.location,
        sites: operation.sites,
    }));
    for (index, function) in functions.iter().enumerate() {
        let mut context = module.make_context();
        context.func.signature.clone_from(&signature);
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        let &[ctx, data, resume, parent, record] = builder.block_params(entry) else {
            return Err(fault("jit-plan-function-signature"));
        };
        let exit = builder.create_block();
        let current = ids[index];
        Emit {
            builder,
            module,
            pointer,
            function,
            current,
            functions: &functions,
            identities: &identities,
            ids: &ids,
            function_index: index,
            resume_dispatch,
            literal_shim: shim.literal(),
            check_native_shim: shim.check_native(),
            integer_add_shim: shim.integer_add(),
            integer_subtract_shim: shim.integer_subtract(),
            integer_multiply_shim: shim.integer_multiply(),
            rational_add_shim: shim.rational_add(),
            rational_subtract_shim: shim.rational_subtract(),
            rational_multiply_shim: shim.rational_multiply(),
            rational_divide_shim: shim.rational_divide(),
            rational_negate_shim: shim.rational_negate(),
            decimal_add_shim: shim.decimal_add(),
            decimal_subtract_shim: shim.decimal_subtract(),
            decimal_multiply_shim: shim.decimal_multiply(),
            decimal_divide_shim: shim.decimal_divide(),
            decimal_negate_shim: shim.decimal_negate(),
            negate_shim: shim.negate(),
            divide_quotient_shim: shim.divide_quotient(),
            divide_remainder_shim: shim.divide_remainder(),
            modulo_shim: shim.modulo(),
            exact_divide_shim: shim.exact_divide(),
            order_less_shim: shim.order_less(),
            order_less_equal_shim: shim.order_less_equal(),
            order_greater_shim: shim.order_greater(),
            order_greater_equal_shim: shim.order_greater_equal(),
            equality_shim: shim.equality(),
            not_shim: shim.not(),
            and_shim: shim.and(),
            or_shim: shim.or(),
            implies_shim: shim.implies(),
            materialize_shim: shim.materialize(),
            unbox_shim: shim.unbox(),
            size_shim: shim.size(),
            population_objects_shim: shim.population_objects(),
            named_all_instances_shim: shim.named_all_instances(),
            sequence_bound_shim: shim.sequence_bound(),
            sequence_start_shim: shim.sequence_start(),
            sequence_has_next_shim: shim.sequence_has_next(),
            sequence_advance_shim: shim.sequence_advance(),
            sequence_push_shim: shim.sequence_push(),
            sequence_finish_shim: shim.sequence_finish(),
            build_start_shim: shim.build_start(),
            build_value_shim: shim.build_value(),
            union_is_member_shim: shim.union_is_member(),
            union_payload_shim: shim.union_payload(),
            field_shim: shim.field(),
            present_shim: shim.present(),
            option_value_shim: shim.option_value(),
            option_some_shim: shim.option_some(),
            attribute_shim: shim.attribute(),
            navigate_shim: shim.navigate(),
            contains_shim: shim.contains(),
            tuple_project_shim: shim.tuple_project(),
            build_record_shim: shim.build_record(),
            build_tuple_shim: shim.build_tuple(),
            build_union_shim: shim.build_union(),
            build_collection_shim: shim.build_collection(),
            index_shim: shim.index(),
            drop_first_shim: shim.drop_first(),
            remove_one_shim: shim.remove_one(),
            flatten_shim: shim.flatten(),
            convert_collection_shim: shim.convert_collection(),
            convert_decimal_shim: shim.convert_decimal(),
            convert_text_shim: shim.convert_text(),
            convert_scalar_shim: shim.convert_scalar(),
            reaches_shim: shim.reaches(),
            coerce_shim: shim.coerce(),
            iteration_start_shim: shim.iteration_start(),
            iteration_next_shim: shim.iteration_next(),
            iteration_accumulator_shim: shim.iteration_accumulator(),
            iteration_absorb_shim: shim.iteration_absorb(),
            iteration_finish_shim: shim.iteration_finish(),
            frame_start_shim: shim.frame_start(),
            frame_argument_shim: shim.frame_argument(),
            frame_enter_shim: shim.frame_enter(),
            frame_address_shim: shim.frame_address(),
            continuation_start_shim: shim.continuation_start(),
            continuation_store_shim: shim.continuation_store(),
            continuation_load_shim: shim.continuation_load(),
            continuation_release_shim: shim.continuation_release(),
            frame_leave_shim: shim.frame_leave(),
            pool: &mut *pool,
            ctx,
            data,
            resume,
            parent,
            record,
            exit,
            base,
            ops,
            blocks: Vec::new(),
            slots: Vec::new(),
            return_function: None,
            return_record: None,
        }
        .body()?;
        #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
        mark_direct_call_source_locations(&mut context);
        module
            .define_function(current, &mut context)
            .map_err(|_| fault("jit-define-plan-function"))?;
        visit_code(
            &context,
            &format!("plan-function-{index}"),
            &allowed_functions,
            &imports,
            meter,
        )?;
    }
    entries
        .iter()
        .map(|id| {
            let Some((callee, function)) = ids.get(id.0).zip(functions.get(id.0)) else {
                return Err(fault("jit-plan-entry-function"));
            };
            wrapper(
                module,
                *callee,
                function.result,
                &allowed_functions,
                &imports,
                meter,
            )
        })
        .collect()
}

fn visit_code(
    context: &cranelift_codegen::Context,
    function: &str,
    allowed_functions: &[FuncId],
    allowed_imports: &[FuncId],
    meter: &mut PrepareSteps<'_>,
) -> Result<(), Failed> {
    audit_relocations(context, function, allowed_functions, allowed_imports)
        .map_err(|failure| fault(failure.reason))?;
    let code = context
        .compiled_code()
        .ok_or_else(|| fault("jit-plan-code-present"))?;
    let bytes = u64::try_from(code.code_buffer().len()).map_err(|_| fault("jit-plan-code-size"))?;
    meter.visit_block(bytes)
}

fn audit_relocations(
    context: &cranelift_codegen::Context,
    function: &str,
    allowed_functions: &[FuncId],
    allowed_imports: &[FuncId],
) -> Result<(), AuditFailure> {
    audit_indirect_calls(context, function)?;
    let direct_calls = direct_calls(context, function)?;
    let Some(code) = context.compiled_code() else {
        return Err(AuditFailure::new(
            function,
            None,
            None,
            "jit-relocation-code-is-compiled",
        ));
    };
    let allowed = allowed_functions
        .iter()
        .map(|id| id.as_u32())
        .collect::<std::collections::BTreeSet<_>>();
    let allowed_import_ids = allowed_imports
        .iter()
        .map(|id| id.as_u32())
        .collect::<std::collections::BTreeSet<_>>();
    let call_sites = code
        .buffer
        .call_sites()
        .map(|call_site| call_site.ret_addr)
        .collect::<Vec<_>>();
    audit_relocation_records(
        function,
        code.buffer.relocs(),
        context.func.params.user_named_funcs(),
        &allowed,
        &allowed_import_ids,
        &direct_calls,
        &call_sites,
    )?;
    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    {
        audit_compiled_x86_call_associations(context, function, &direct_calls, allowed_imports)?;
        AUDIT_COUNTS.with(|counts| {
            let (functions, shims) = counts.get();
            counts.set((
                functions + 1,
                shims
                    + direct_calls
                        .iter()
                        .filter(|call| allowed_import_ids.contains(&call.target))
                        .count(),
            ));
        });
    }
    Ok(())
}

#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
thread_local! {
    static AUDIT_COUNTS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
/// Returns and clears compiled-function and imported-shim call audit counts.
pub fn take_call_audit_counts_for_test() -> (usize, usize) {
    AUDIT_COUNTS.with(|counts| counts.replace((0, 0)))
}

#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
fn mark_direct_call_source_locations(context: &mut cranelift_codegen::Context) {
    use cranelift_codegen::ir::SourceLoc;

    let instructions = context
        .func
        .layout
        .blocks()
        .flat_map(|block| context.func.layout.block_insts(block))
        .collect::<Vec<_>>();
    for inst in instructions {
        let Some(marker) = inst.as_u32().checked_add(1) else {
            continue;
        };
        context.func.set_srcloc(inst, SourceLoc::new(marker));
    }
}

#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
fn audit_compiled_x86_call_associations(
    context: &cranelift_codegen::Context,
    function: &str,
    direct_calls: &[DirectCallTarget],
    allowed_imports: &[FuncId],
) -> Result<(), AuditFailure> {
    let Some(code) = context.compiled_code() else {
        return Err(AuditFailure::new(
            function,
            None,
            None,
            "jit-relocation-code-is-compiled",
        ));
    };
    let imported = allowed_imports
        .iter()
        .map(|id| id.as_u32())
        .collect::<std::collections::BTreeSet<_>>();
    let bytes = code.code_buffer();
    let source_ranges = code.buffer.get_srclocs_sorted();
    let call_sites = code
        .buffer
        .call_sites()
        .map(|call_site| call_site.ret_addr)
        .collect::<Vec<_>>();
    for call in direct_calls {
        let marker = call.source_location;
        let matching_sites = call_sites
            .iter()
            .copied()
            .filter(|site| {
                site.checked_sub(1)
                    .is_some_and(|offset| source_marker_at(source_ranges, offset) == Some(marker))
            })
            .collect::<Vec<_>>();
        let matching_relocations = code
            .buffer
            .relocs()
            .iter()
            .filter(|relocation| source_marker_at(source_ranges, relocation.offset) == Some(marker))
            .collect::<Vec<_>>();
        if matching_sites.len() != 1 || matching_relocations.len() != 1 {
            return Err(AuditFailure::new(
                function,
                Some(call.block),
                Some(format!("function-id-{} marker-{marker}", call.target)),
                "jit-source-marker-uniquely-identifies-call-and-relocation",
            ));
        }
        let relocation = matching_relocations[0];
        let site = matching_sites[0];
        let RelocTarget::ExternalName(ExternalName::User(name)) = &relocation.target else {
            return Err(AuditFailure::new(
                function,
                Some(call.block),
                Some(format!("non-user-external:{:?}", relocation.target)),
                "jit-relocation-target-is-prepared-function-or-import",
            ));
        };
        let Some(target) = context.func.params.user_named_funcs().get(*name) else {
            return Err(AuditFailure::new(
                function,
                Some(call.block),
                Some(format!("user-name-{}", name.as_u32())),
                "jit-relocation-user-function-is-declared",
            ));
        };
        if target.index != call.target {
            return Err(AuditFailure::new(
                function,
                Some(call.block),
                Some(format!("function-id-{}", target.index)),
                "jit-relocation-matches-direct-call-target",
            ));
        }
        if matches!(relocation.kind, Reloc::Abs4 | Reloc::Abs8) && !imported.contains(&target.index)
        {
            return Err(AuditFailure::new(
                function,
                Some(call.block),
                Some(format!("function-id-{}", target.index)),
                "jit-relocation-absolute-target-is-shim-import",
            ));
        }
        let valid_encoding = match relocation.kind {
            Reloc::X86CallPCRel4 | Reloc::X86CallPLTRel4 => {
                relocation
                    .offset
                    .checked_sub(1)
                    .and_then(|start| bytes.get(usize::try_from(start).ok()?))
                    .copied()
                    .is_some_and(|opcode| matches!(opcode, 0xe8 | 0xe9))
                    && relocation.offset.checked_add(4) == Some(site)
            }
            Reloc::Abs8 => x86_abs8_call_matches(bytes, relocation.offset, site),
            _ => false,
        };
        if !valid_encoding {
            return Err(AuditFailure::new(
                function,
                Some(call.block),
                Some(format!("function-id-{} marker-{marker}", call.target)),
                "jit-x86-relocation-feeds-matching-direct-call-register",
            ));
        }
    }
    Ok(())
}

#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
fn source_marker_at(source_ranges: &[MachSrcLoc], offset: u32) -> Option<u32> {
    let index = source_ranges.partition_point(|range| range.start <= offset);
    let range = source_ranges.get(index.checked_sub(1)?)?;
    (offset < range.end && range.loc.is_abs()).then(|| range.loc.as_abs().bits())
}

#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
fn x86_abs8_call_matches(bytes: &[u8], relocation: u32, site: u32) -> bool {
    let Some(start) = relocation
        .checked_sub(2)
        .and_then(|value| usize::try_from(value).ok())
    else {
        return false;
    };
    let Some(immediate_end) = relocation
        .checked_add(8)
        .and_then(|value| usize::try_from(value).ok())
    else {
        return false;
    };
    let Some(prefix) = bytes.get(start).copied() else {
        return false;
    };
    let Some(opcode) = bytes.get(start + 1).copied() else {
        return false;
    };
    if !matches!(prefix, 0x48 | 0x49) || !(0xb8..=0xbf).contains(&opcode) {
        return false;
    }
    let loaded_register = (opcode & 0x07) | ((prefix & 0x01) << 3);
    let mut target_registers = [false; 16];
    target_registers[usize::from(loaded_register)] = true;
    let mut cursor = immediate_end;
    while cursor < usize::try_from(site).unwrap_or(usize::MAX) {
        let (rex, opcode_index) = match bytes.get(cursor).copied() {
            Some(rex @ 0x40..=0x4f) => (rex, cursor + 1),
            Some(_) => (0x40, cursor),
            None => return false,
        };
        let Some(opcode) = bytes.get(opcode_index).copied() else {
            return false;
        };
        let Some(modrm) = bytes.get(opcode_index + 1).copied() else {
            return false;
        };
        if opcode == 0xff && modrm >> 6 == 0b11 && ((modrm >> 3) & 0x07) == 0b010 {
            let called_register = (modrm & 0x07) | ((rex & 0x01) << 3);
            return target_registers[usize::from(called_register)]
                && u32::try_from(opcode_index + 2).ok() == Some(site);
        }
        if !matches!(opcode, 0x89 | 0x8b) || rex & 0x08 == 0 {
            return false;
        }
        let mode = modrm >> 6;
        let reg = ((modrm >> 3) & 0x07) | (((rex >> 2) & 0x01) << 3);
        let rm = (modrm & 0x07) | ((rex & 0x01) << 3);
        if mode == 0b11 {
            let (source, destination) = if opcode == 0x89 { (reg, rm) } else { (rm, reg) };
            target_registers[usize::from(destination)] = target_registers[usize::from(source)];
            cursor = opcode_index + 2;
        } else {
            if opcode == 0x8b {
                target_registers[usize::from(reg)] = false;
            }
            cursor = opcode_index + 2;
            if modrm & 0x07 == 0b100 {
                let Some(sib) = bytes.get(cursor).copied() else {
                    return false;
                };
                cursor += 1;
                if mode == 0 && sib & 0x07 == 0b101 {
                    cursor += 4;
                }
            } else if mode == 0 && modrm & 0x07 == 0b101 {
                cursor += 4;
            }
            cursor += match mode {
                0 => 0,
                1 => 1,
                2 => 4,
                _ => return false,
            };
            if cursor > bytes.len() {
                return false;
            }
        }
    }
    false
}

#[derive(Debug)]
struct AuditFailure {
    function: String,
    block: Option<u32>,
    target: Option<String>,
    reason: &'static str,
}

impl AuditFailure {
    fn new(
        function: &str,
        block: Option<u32>,
        target: Option<String>,
        reason: &'static str,
    ) -> Self {
        Self {
            function: function.to_owned(),
            block,
            target,
            reason,
        }
    }
}

impl std::fmt::Display for AuditFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}", self.function)?;
        if let Some(block) = self.block {
            write!(formatter, " block {block}")?;
        }
        if let Some(target) = &self.target {
            write!(formatter, " target {target}")?;
        }
        write!(formatter, ": {}", self.reason)
    }
}

#[derive(Clone, Copy, Debug)]
struct DirectCallTarget {
    block: u32,
    target: u32,
    source_location: u32,
}

fn audit_indirect_calls(
    context: &cranelift_codegen::Context,
    function: &str,
) -> Result<(), AuditFailure> {
    for block in context.func.layout.blocks() {
        for inst in context.func.layout.block_insts(block) {
            let opcode = context.func.dfg.insts[inst].opcode();
            let target = match opcode {
                Opcode::CallIndirect | Opcode::ReturnCallIndirect | Opcode::TryCallIndirect => {
                    Some("frame-loaded".to_owned())
                }
                Opcode::FuncAddr => Some("function-address".to_owned()),
                _ => None,
            };
            if target.is_some() {
                return Err(AuditFailure::new(
                    function,
                    Some(block.as_u32()),
                    target,
                    "jit-plan-call-is-direct",
                ));
            }
        }
    }
    Ok(())
}

fn direct_calls(
    context: &cranelift_codegen::Context,
    function: &str,
) -> Result<Vec<DirectCallTarget>, AuditFailure> {
    let mut targets = Vec::new();
    for block in context.func.layout.blocks() {
        for inst in context.func.layout.block_insts(block) {
            let func_ref = match &context.func.dfg.insts[inst] {
                InstructionData::Call { func_ref, .. }
                | InstructionData::TryCall { func_ref, .. } => *func_ref,
                _ => continue,
            };
            let ExternalName::User(name) = &context.func.dfg.ext_funcs[func_ref].name else {
                return Err(AuditFailure::new(
                    function,
                    Some(block.as_u32()),
                    Some("non-module-function".to_owned()),
                    "jit-direct-call-target-is-module-function",
                ));
            };
            let Some(target) = context.func.params.user_named_funcs().get(*name) else {
                return Err(AuditFailure::new(
                    function,
                    Some(block.as_u32()),
                    Some(format!("user-name-{}", name.as_u32())),
                    "jit-direct-call-target-is-declared",
                ));
            };
            targets.push(DirectCallTarget {
                block: block.as_u32(),
                target: target.index,
                source_location: context.func.srcloc(inst).bits(),
            });
        }
    }
    Ok(targets)
}

fn audit_relocation_records(
    function: &str,
    relocations: &[MachReloc],
    user_functions: &cranelift_codegen::entity::PrimaryMap<
        cranelift_codegen::ir::UserExternalNameRef,
        cranelift_codegen::ir::UserExternalName,
    >,
    allowed: &std::collections::BTreeSet<u32>,
    allowed_imports: &std::collections::BTreeSet<u32>,
    direct_calls: &[DirectCallTarget],
    call_sites: &[u32],
) -> Result<(), AuditFailure> {
    if call_sites.len() != direct_calls.len() || relocations.len() != direct_calls.len() {
        return Err(AuditFailure::new(
            function,
            direct_calls.first().map(|call| call.block),
            direct_calls.first().map_or_else(
                || Some("machine-call-site-without-direct-target".to_owned()),
                |call| Some(format!("function-id-{}", call.target)),
            ),
            "jit-call-site-has-direct-relocation",
        ));
    }
    // Cranelift can schedule cold blocks differently from CLIF layout order,
    // so relocation offsets cannot be paired positionally with IR calls. The
    // audit instead rejects every IR function address and indirect call,
    // requires one machine call-site and one relocation per direct IR call,
    // and compares the target-ID multisets. Thus every machine call is
    // accounted for by a direct IR call, and absolute relocations are limited
    // to exact imported shim IDs.
    let mut relocation_targets = std::collections::BTreeMap::<u32, usize>::new();
    for relocation in relocations {
        let RelocTarget::ExternalName(ExternalName::User(name)) = &relocation.target else {
            return Err(AuditFailure::new(
                function,
                direct_calls.first().map(|call| call.block),
                Some(format!("non-user-external:{:?}", relocation.target)),
                "jit-relocation-target-is-prepared-function-or-import",
            ));
        };
        let Some(target) = user_functions.get(*name) else {
            return Err(AuditFailure::new(
                function,
                direct_calls.first().map(|call| call.block),
                Some(format!("user-name-{}", name.as_u32())),
                "jit-relocation-user-function-is-declared",
            ));
        };
        let target_label = format!("function-id-{}", target.index);
        if matches!(relocation.kind, Reloc::Abs4 | Reloc::Abs8) {
            if !allowed_imports.contains(&target.index) {
                return Err(AuditFailure::new(
                    function,
                    direct_calls.first().map(|call| call.block),
                    Some(target_label),
                    "jit-relocation-absolute-target-is-shim-import",
                ));
            }
        } else if matches!(
            relocation.kind,
            Reloc::X86CallPCRel4
                | Reloc::X86CallPLTRel4
                | Reloc::Arm32Call
                | Reloc::Arm64Call
                | Reloc::RiscvCallPlt
                | Reloc::S390xPCRel32Dbl
                | Reloc::S390xPLTRel32Dbl
        ) {
            if !allowed.contains(&target.index) {
                return Err(AuditFailure::new(
                    function,
                    direct_calls.first().map(|call| call.block),
                    Some(target_label),
                    "jit-relocation-target-is-prepared-function-or-import",
                ));
            }
        } else {
            return Err(AuditFailure::new(
                function,
                direct_calls.first().map(|call| call.block),
                Some(target_label),
                "jit-relocation-is-direct-call-only",
            ));
        }
        *relocation_targets.entry(target.index).or_default() += 1;
    }

    let mut direct_targets = std::collections::BTreeMap::<u32, usize>::new();
    for call in direct_calls {
        *direct_targets.entry(call.target).or_default() += 1;
    }
    if relocation_targets != direct_targets {
        let unmatched_call = direct_calls.iter().find(|call| {
            relocation_targets.get(&call.target).copied().unwrap_or(0)
                < direct_targets.get(&call.target).copied().unwrap_or(0)
        });
        let unmatched_relocation = relocation_targets
            .iter()
            .find(|(target, count)| **count > direct_targets.get(target).copied().unwrap_or(0))
            .map(|(target, _)| *target);
        return Err(AuditFailure::new(
            function,
            unmatched_call.map(|call| call.block),
            unmatched_relocation
                .or_else(|| unmatched_call.map(|call| call.target))
                .map(|target| format!("function-id-{target}")),
            "jit-relocation-target-multiset-matches-direct-calls",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod relocation_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    fn non_pic_module() -> cranelift_jit::JITModule {
        use cranelift_codegen::settings::Configurable;

        let mut flags = cranelift_codegen::settings::builder();
        flags
            .set("opt_level", "speed")
            .expect("speed optimization setting exists");
        flags
            .set("is_pic", "false")
            .expect("non-PIC setting exists");
        flags
            .set("preserve_frame_pointers", "true")
            .expect("frame pointer setting exists");
        let isa = cranelift_native::builder()
            .expect("host ISA is available")
            .finish(cranelift_codegen::settings::Flags::new(flags))
            .expect("non-PIC host ISA is available");
        cranelift_jit::JITModule::new(cranelift_jit::JITBuilder::with_isa(
            isa,
            cranelift_module::default_libcall_names(),
        ))
    }

    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    #[trace("TC-1383", "FR-561-AC-3")]
    #[test]
    fn compiled_import_call_has_a_marker_matched_relocation_and_register_target() {
        let mut module = non_pic_module();
        let mut signature = module.make_signature();
        signature.returns.push(AbiParam::new(types::I64));
        let shim = module
            .declare_function(
                "qsl1939_test_shim",
                cranelift_module::Linkage::Import,
                &signature,
            )
            .expect("test shim import is declared");
        let caller = module
            .declare_anonymous_function(&signature)
            .expect("caller is declared");
        let mut context = module.make_context();
        context.func.signature.clone_from(&signature);
        let shim_ref = module.declare_func_in_func(shim, &mut context.func);
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
        let entry = builder.create_block();
        builder.switch_to_block(entry);
        let call = builder.ins().call(shim_ref, &[]);
        let result = builder.inst_results(call)[0];
        builder.ins().return_(&[result]);
        builder.seal_all_blocks();
        builder.finalize(module.target_config());
        mark_direct_call_source_locations(&mut context);
        module
            .define_function(caller, &mut context)
            .expect("caller with direct imported shim call compiles");
        let code = context
            .compiled_code()
            .expect("compiled shim caller has machine code");
        assert_eq!(code.buffer.relocs().len(), 1);
        assert_eq!(code.buffer.relocs()[0].kind, Reloc::Abs8);
        assert_eq!(code.buffer.call_sites().count(), 1);
        audit_relocations(&context, "compiled-imported-shim", &[caller], &[shim])
            .expect("relocation and call instruction share their direct-call marker");
    }

    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    #[trace("TC-1383", "FR-561-AC-3")]
    #[test]
    fn abs8_relocation_survives_stack_argument_loads_before_the_call() {
        let bytes = [
            0x48, 0xb8, // movabs rax, target
            0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x8b, 0x0c, 0x24, // mov rcx, [rsp]
            0x4c, 0x89, 0xfa, // mov rdx, r15
            0x48, 0x89, 0xdf, // mov rdi, rbx
            0xff, 0xd0, // call rax
        ];
        assert!(x86_abs8_call_matches(&bytes, 2, 22));
    }

    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    #[trace("TC-1383", "FR-561-AC-3")]
    #[test]
    fn compiled_repeated_shim_operand_preserves_the_abs8_target_register() {
        let mut module = non_pic_module();
        let mut shim_signature = module.make_signature();
        shim_signature.params.push(AbiParam::new(types::I64));
        shim_signature.params.push(AbiParam::new(types::I64));
        shim_signature.returns.push(AbiParam::new(types::I64));
        let shim = module
            .declare_function(
                "qsl1939_repeated_operand_shim",
                cranelift_module::Linkage::Import,
                &shim_signature,
            )
            .expect("two-operand shim import is declared");
        let mut caller_signature = module.make_signature();
        caller_signature.params.push(AbiParam::new(types::I64));
        caller_signature.returns.push(AbiParam::new(types::I64));
        let caller = module
            .declare_anonymous_function(&caller_signature)
            .expect("repeated-operand caller is declared");
        let mut context = module.make_context();
        context.func.signature.clone_from(&caller_signature);
        let shim_ref = module.declare_func_in_func(shim, &mut context.func);
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        let operand = builder.block_params(entry)[0];
        let call = builder.ins().call(shim_ref, &[operand, operand]);
        let result = builder.inst_results(call)[0];
        builder.ins().return_(&[result]);
        builder.seal_all_blocks();
        builder.finalize(module.target_config());
        mark_direct_call_source_locations(&mut context);
        module
            .define_function(caller, &mut context)
            .expect("repeated-operand caller compiles");
        let code = context
            .compiled_code()
            .expect("compiled repeated-operand caller has machine code");
        assert_eq!(code.buffer.relocs().len(), 1);
        assert_eq!(code.buffer.relocs()[0].kind, Reloc::Abs8);
        assert_eq!(code.buffer.call_sites().count(), 1);
        audit_relocations(
            &context,
            "compiled-repeated-shim-operand",
            &[caller],
            &[shim],
        )
        .expect("regalloc copies preserve the imported call target");
    }

    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    #[trace("TC-1383", "FR-561-AC-3")]
    #[test]
    fn abs8_relocation_must_feed_the_register_used_by_the_adjacent_call() {
        let call_rax = [
            0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, // movabs rax, imm64
            0xff, 0xd0, // call rax
        ];
        assert!(x86_abs8_call_matches(&call_rax, 2, 12));

        let call_rcx = [
            0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, // movabs rax, imm64
            0xff, 0xd1, // call rcx
        ];
        assert!(!x86_abs8_call_matches(&call_rcx, 2, 12));

        let copied_target = [
            0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, // movabs rax, imm64
            0x48, 0x89, 0xc1, // mov rcx, rax
            0xff, 0xd1, // call rcx
        ];
        assert!(x86_abs8_call_matches(&copied_target, 2, 15));

        let overwritten_target = [
            0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, // movabs rax, imm64
            0x48, 0x8b, 0xc1, // mov rax, rcx
            0xff, 0xd0, // call rax
        ];
        assert!(!x86_abs8_call_matches(&overwritten_target, 2, 15));
    }

    #[trace("TC-1383", "FR-561-AC-3")]
    #[test]
    fn relocation_audit_matches_each_import_relocation_to_its_call_site() {
        let mut context = cranelift_codegen::Context::new();
        let imported = context
            .func
            .params
            .ensure_user_func_name(cranelift_codegen::ir::UserExternalName::new(0, 7));
        let allowed = [7].into_iter().collect();
        let imported_ids = [7].into_iter().collect();
        let call = MachReloc {
            offset: 0,
            kind: Reloc::X86CallPCRel4,
            target: RelocTarget::ExternalName(ExternalName::user(imported)),
            addend: 0,
        };
        assert!(audit_relocation_records(
            "import-call",
            std::slice::from_ref(&call),
            context.func.params.user_named_funcs(),
            &allowed,
            &imported_ids,
            &[DirectCallTarget {
                block: 3,
                target: 7,
                source_location: 0,
            }],
            &[4],
        )
        .is_ok());

        let imported_second = context
            .func
            .params
            .ensure_user_func_name(cranelift_codegen::ir::UserExternalName::new(0, 8));
        let two_imports_reversed = [
            MachReloc {
                offset: 0,
                target: RelocTarget::ExternalName(ExternalName::user(imported_second)),
                ..call.clone()
            },
            MachReloc {
                offset: 16,
                ..call.clone()
            },
        ];
        let two_import_ids = [7, 8].into_iter().collect();
        assert!(audit_relocation_records(
            "cold-block-reordered-calls",
            &two_imports_reversed,
            context.func.params.user_named_funcs(),
            &two_import_ids,
            &two_import_ids,
            &[
                DirectCallTarget {
                    block: 2,
                    target: 7,
                    source_location: 0,
                },
                DirectCallTarget {
                    block: 5,
                    target: 8,
                    source_location: 0,
                },
            ],
            &[4, 20],
        )
        .is_ok());

        // Non-PIC x86 imports use an absolute symbol relocation for the call
        // target. It is accepted only when that exact target is an allowed
        // imported shim.
        let imported_far_call = MachReloc {
            kind: Reloc::Abs8,
            ..call.clone()
        };
        assert!(audit_relocation_records(
            "far-import-call",
            &[imported_far_call.clone()],
            context.func.params.user_named_funcs(),
            &allowed,
            &imported_ids,
            &[DirectCallTarget {
                block: 4,
                target: 7,
                source_location: 0,
            }],
            &[12],
        )
        .is_ok());

        let mismatch = audit_relocation_records(
            "relocation-target-mismatch",
            &[imported_far_call],
            context.func.params.user_named_funcs(),
            &allowed,
            &imported_ids,
            &[DirectCallTarget {
                block: 9,
                target: 8,
                source_location: 0,
            }],
            &[12],
        )
        .expect_err("an Abs8 relocation must match a direct-call target");
        let diagnostic = mismatch.to_string();
        assert!(diagnostic.contains("relocation-target-mismatch"));
        assert!(diagnostic.contains("block 9"));
        assert!(diagnostic.contains("target function-id-7"));

        let missing_callsite = audit_relocation_records(
            "unpaired-relocation",
            std::slice::from_ref(&call),
            context.func.params.user_named_funcs(),
            &allowed,
            &imported_ids,
            &[],
            &[],
        )
        .expect_err("an absolute address without a consuming call is rejected");
        assert!(missing_callsite.to_string().contains("unpaired-relocation"));
    }

    #[trace("TC-1383", "FR-561-AC-3")]
    #[test]
    fn indirect_instruction_audit_rejects_a_frame_loaded_target() {
        let builder = cranelift_jit::JITBuilder::new(cranelift_module::default_libcall_names())
            .expect("host JIT is available for this IR contract test");
        let mut module = cranelift_jit::JITModule::new(builder);
        let pointer = module.target_config().pointer_type();
        let mut context = module.make_context();
        let mut signature = module.make_signature();
        signature.params.push(AbiParam::new(pointer));
        signature.returns.push(AbiParam::new(types::I64));
        context.func.signature = signature.clone();
        let mut target_signature = module.make_signature();
        target_signature.returns.push(AbiParam::new(types::I64));
        let target_signature = context.func.dfg.signatures.push(target_signature);
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        let frame = builder.block_params(entry)[0];
        let target = builder.ins().load(pointer, MemFlagsData::new(), frame, 0);
        let call = builder.ins().call_indirect(target_signature, target, &[]);
        let result = builder.inst_results(call)[0];
        builder.ins().return_(&[result]);
        builder.seal_all_blocks();
        builder.finalize(module.target_config());
        let indirect_failure = audit_indirect_calls(&context, "frame-loaded-target")
            .expect_err("a frame-loaded indirect target is rejected");
        let diagnostic = indirect_failure.to_string();
        assert!(diagnostic.contains("frame-loaded-target"));
        assert!(diagnostic.contains("block 0"));
        assert!(diagnostic.contains("target frame-loaded"));
        let function = module
            .declare_anonymous_function(&context.func.signature)
            .expect("indirect-call negative control function is declared");
        module
            .define_function(function, &mut context)
            .expect("indirect-call negative control compiles");
        let code = context
            .compiled_code()
            .expect("indirect-call negative control has machine code");
        let call_sites = code.buffer.call_sites().count();
        assert_eq!(call_sites, 1);
        let missing_target_relocation = audit_relocation_records(
            "frame-loaded-target",
            code.buffer.relocs(),
            context.func.params.user_named_funcs(),
            &[function.as_u32()].into_iter().collect(),
            &std::collections::BTreeSet::new(),
            &[],
            &code
                .buffer
                .call_sites()
                .map(|call_site| call_site.ret_addr)
                .collect::<Vec<_>>(),
        )
        .expect_err("an indirect machine call has no direct target relocation");
        let diagnostic = missing_target_relocation.to_string();
        assert!(diagnostic.contains("frame-loaded-target"));
        assert!(diagnostic.contains("machine-call-site-without-direct-target"));
    }

    #[trace("TC-1383", "FR-561-AC-3")]
    #[test]
    fn relocation_audit_rejects_a_compiled_direct_call_outside_the_prepared_set() {
        let builder = cranelift_jit::JITBuilder::new(cranelift_module::default_libcall_names())
            .expect("host JIT is available for this relocation control");
        let mut module = cranelift_jit::JITModule::new(builder);
        let mut signature = module.make_signature();
        signature.returns.push(AbiParam::new(types::I64));
        let outside = module
            .declare_anonymous_function(&signature)
            .expect("outside local function is declared");
        let local = module
            .declare_anonymous_function(&signature)
            .expect("caller function is declared");
        let mut outside_context = module.make_context();
        outside_context.func.signature.clone_from(&signature);
        let mut outside_builder_context = FunctionBuilderContext::new();
        let mut outside_builder =
            FunctionBuilder::new(&mut outside_context.func, &mut outside_builder_context);
        let outside_entry = outside_builder.create_block();
        outside_builder.switch_to_block(outside_entry);
        let outside_result = outside_builder.ins().iconst(types::I64, 4);
        outside_builder.ins().return_(&[outside_result]);
        outside_builder.seal_all_blocks();
        outside_builder.finalize(module.target_config());
        module
            .define_function(outside, &mut outside_context)
            .expect("outside local target compiles");

        let mut context = module.make_context();
        context.func.signature.clone_from(&signature);
        let outside_ref = module.declare_func_in_func(outside, &mut context.func);
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
        let entry = builder.create_block();
        builder.switch_to_block(entry);
        let call = builder.ins().call(outside_ref, &[]);
        let result = builder.inst_results(call)[0];
        builder.ins().return_(&[result]);
        builder.seal_all_blocks();
        builder.finalize(module.target_config());
        #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
        mark_direct_call_source_locations(&mut context);
        module
            .define_function(local, &mut context)
            .expect("control direct call compiles");
        let failure = audit_relocations(&context, "outside-local-caller", &[local], &[])
            .expect_err("a direct call to an excluded local function is rejected");
        let diagnostic = failure.to_string();
        assert!(diagnostic.contains("outside-local-caller"));
        assert!(diagnostic.contains("block 0"));
        assert!(diagnostic.contains(&format!("target function-id-{}", outside.as_u32())));
    }
}

fn emit_resume_dispatch(
    module: &mut JITModule,
    signature: &cranelift_codegen::ir::Signature,
    dispatch: FuncId,
    functions: &[FuncId],
    imports: &[FuncId],
    meter: &mut PrepareSteps<'_>,
) -> Result<(), Failed> {
    let mut context = module.make_context();
    context.func.signature.clone_from(signature);
    let mut builder_context = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let &[ctx, value, tag, parent, record] = builder.block_params(entry) else {
        return Err(fault("jit-resume-dispatch-signature"));
    };

    // Continuations carry a one-based function ID, never a code address. Each
    // arm is a direct call to a prepared function; the default arm rejects an
    // invalid ID without indexing the function table.
    let invalid = builder.create_block();
    let arms = functions
        .iter()
        .enumerate()
        .map(|(index, _)| (index, builder.create_block()))
        .collect::<Vec<_>>();
    let mut test = entry;
    for (index, arm) in &arms {
        builder.switch_to_block(test);
        let token = i64::try_from(index + 1).map_err(|_| fault("jit-resume-function-id"))?;
        let expected = builder.ins().iconst(types::I64, token);
        let matches = builder.ins().icmp(
            cranelift_codegen::ir::condcodes::IntCC::Equal,
            parent,
            expected,
        );
        let next = builder.create_block();
        builder.ins().brif(matches, *arm, &[], next, &[]);
        builder.seal_block(test);
        test = next;
    }
    builder.switch_to_block(test);
    builder.ins().jump(invalid, &[]);
    builder.seal_block(test);

    builder.switch_to_block(invalid);
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().return_(&[zero]);
    builder.seal_block(invalid);

    for ((_, arm), function) in arms.into_iter().zip(functions.iter().copied()) {
        builder.switch_to_block(arm);
        let zero = builder.ins().iconst(types::I64, 0);
        let target = module.declare_func_in_func(function, builder.func);
        builder
            .ins()
            .return_call(target, &[ctx, value, tag, zero, record]);
        builder.seal_block(arm);
    }
    builder.seal_all_blocks();
    builder.finalize(module.target_config());
    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    mark_direct_call_source_locations(&mut context);
    module
        .define_function(dispatch, &mut context)
        .map_err(|_| fault("jit-define-resume-dispatch"))?;
    // The resume dispatcher is allowed to call only these prepared functions.
    let allowed = functions
        .iter()
        .copied()
        .chain(std::iter::once(dispatch))
        .chain(imports.iter().copied())
        .collect::<Vec<_>>();
    visit_code(&context, "resume-dispatch", &allowed, imports, meter)
}

fn wrapper(
    module: &mut JITModule,
    callee: FuncId,
    rep: Rep,
    allowed_functions: &[FuncId],
    allowed_imports: &[FuncId],
    meter: &mut PrepareSteps<'_>,
) -> Result<Translated, Failed> {
    let target = module.target_config();
    let pointer = target.pointer_type();
    let mut signature = module.make_signature();
    signature.params.push(AbiParam::new(pointer));
    signature.returns.push(AbiParam::new(types::I32));
    let recorded = Signature::of(&signature, pointer);
    let id = module
        .declare_anonymous_function(&signature)
        .map_err(|_| fault("jit-declare-entry"))?;
    let mut context = module.make_context();
    context.func.signature = signature;
    let mut builder_context = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let frame = builder.block_params(entry)[0];
    let flags = MemFlagsData::trusted();
    let arguments = builder.ins().load(pointer, flags, frame, ARGUMENTS_OFFSET);
    let arguments = wide(&mut builder, pointer, arguments);
    let function = module.declare_func_in_func(callee, builder.func);
    let zero = builder.ins().iconst(types::I64, 0);
    let call = builder
        .ins()
        .call(function, &[frame, arguments, zero, zero, zero]);
    let result = builder.inst_results(call)[0];
    builder.ins().store(flags, result, frame, RESULT_OFFSET);
    let failed = builder.ins().load(types::I64, flags, frame, FAILED_OFFSET);
    let status = builder.ins().ireduce(types::I32, failed);
    builder.ins().return_(&[status]);
    builder.seal_all_blocks();
    builder.finalize(target);
    #[cfg(all(feature = "test-support", target_arch = "x86_64"))]
    mark_direct_call_source_locations(&mut context);
    module
        .define_function(id, &mut context)
        .map_err(|_| fault("jit-define-entry"))?;
    visit_code(
        &context,
        "entry-wrapper",
        allowed_functions,
        allowed_imports,
        meter,
    )?;
    Ok(Translated {
        id,
        result_is_boolean: rep == Rep::Boolean,
        result_is_integer: matches!(rep, Rep::Int { .. }),
        signature: recorded,
    })
}

struct Emit<'b, 'm, 'g> {
    builder: FunctionBuilder<'b>,
    module: &'m mut JITModule,
    function: &'m Function,
    functions: &'m [Function],
    identities: &'m [Option<filament_exact::NodeKey>],
    ids: &'m [FuncId],
    function_index: usize,
    resume_dispatch: FuncId,
    current: FuncId,
    literal_shim: FuncId,
    check_native_shim: FuncId,
    integer_add_shim: FuncId,
    integer_subtract_shim: FuncId,
    integer_multiply_shim: FuncId,
    rational_add_shim: FuncId,
    rational_subtract_shim: FuncId,
    rational_multiply_shim: FuncId,
    rational_divide_shim: FuncId,
    rational_negate_shim: FuncId,
    decimal_add_shim: FuncId,
    decimal_subtract_shim: FuncId,
    decimal_multiply_shim: FuncId,
    decimal_divide_shim: FuncId,
    decimal_negate_shim: FuncId,
    negate_shim: FuncId,
    divide_quotient_shim: FuncId,
    divide_remainder_shim: FuncId,
    modulo_shim: FuncId,
    exact_divide_shim: FuncId,
    order_less_shim: FuncId,
    order_less_equal_shim: FuncId,
    order_greater_shim: FuncId,
    order_greater_equal_shim: FuncId,
    equality_shim: FuncId,
    not_shim: FuncId,
    and_shim: FuncId,
    or_shim: FuncId,
    implies_shim: FuncId,
    materialize_shim: FuncId,
    unbox_shim: FuncId,
    size_shim: FuncId,
    population_objects_shim: FuncId,
    named_all_instances_shim: FuncId,
    sequence_bound_shim: FuncId,
    sequence_start_shim: FuncId,
    sequence_has_next_shim: FuncId,
    sequence_advance_shim: FuncId,
    sequence_push_shim: FuncId,
    sequence_finish_shim: FuncId,
    build_start_shim: FuncId,
    build_value_shim: FuncId,
    union_is_member_shim: FuncId,
    union_payload_shim: FuncId,
    field_shim: FuncId,
    present_shim: FuncId,
    option_value_shim: FuncId,
    option_some_shim: FuncId,
    attribute_shim: FuncId,
    navigate_shim: FuncId,
    contains_shim: FuncId,
    tuple_project_shim: FuncId,
    build_record_shim: FuncId,
    build_tuple_shim: FuncId,
    build_union_shim: FuncId,
    build_collection_shim: FuncId,
    index_shim: FuncId,
    drop_first_shim: FuncId,
    remove_one_shim: FuncId,
    flatten_shim: FuncId,
    convert_collection_shim: FuncId,
    convert_decimal_shim: FuncId,
    convert_text_shim: FuncId,
    convert_scalar_shim: FuncId,
    reaches_shim: FuncId,
    coerce_shim: FuncId,
    iteration_start_shim: FuncId,
    iteration_next_shim: FuncId,
    iteration_accumulator_shim: FuncId,
    iteration_absorb_shim: FuncId,
    iteration_finish_shim: FuncId,
    frame_start_shim: FuncId,
    frame_argument_shim: FuncId,
    frame_enter_shim: FuncId,
    frame_address_shim: FuncId,
    continuation_start_shim: FuncId,
    continuation_store_shim: FuncId,
    continuation_load_shim: FuncId,
    continuation_release_shim: FuncId,
    frame_leave_shim: FuncId,
    pool: &'m mut OperandPool<'g>,
    pointer: Type,
    ctx: Value,
    data: Value,
    resume: Value,
    parent: Value,
    record: Value,
    exit: Block,
    base: usize,
    ops: &'m mut Vec<Op<'g>>,
    slots: Vec<Variable>,
    blocks: Vec<Block>,
    return_function: Option<Variable>,
    return_record: Option<Variable>,
}

impl<'b, 'm, 'g> Emit<'b, 'm, 'g> {
    fn body(mut self) -> Result<(), Failed> {
        let function = self.function;
        self.return_function = Some(self.builder.declare_var(types::I64));
        self.return_record = Some(self.builder.declare_var(types::I64));
        self.slots.extend(
            function
                .slots
                .iter()
                .map(|_| self.builder.declare_var(types::I64)),
        );
        for block in &function.blocks {
            let label = self.builder.create_block();
            self.blocks.push(label);
            for _ in &block.params {
                self.builder.append_block_param(label, types::I64);
            }
        }
        let mut dispatch = Switch::new();
        let start = self.builder.create_block();
        dispatch.set_entry(0, start);
        let live = function.live_in();
        let mut resumes = Vec::new();
        for block in &function.blocks {
            if let Terminator::Call {
                resume,
                kind: CallKind::Activation,
                ..
            }
            | Terminator::TailCall { resume, .. } = block.end
            {
                let label = self.builder.create_block();
                dispatch.set_entry(resume.0 as u128 + 1, label);
                resumes.push((resume, label));
            }
        }
        dispatch.emit(&mut self.builder, self.resume, self.exit);
        self.builder.switch_to_block(start);
        self.set_return(self.parent, self.record)?;
        let address = narrow(&mut self.builder, self.pointer, self.data);
        for (index, slot) in function.params.iter().enumerate() {
            if let Some(slot) = slot {
                let offset = index
                    .checked_mul(8)
                    .and_then(|n| i32::try_from(n).ok())
                    .ok_or_else(|| fault("jit-plan-argument-offset"))?;
                let value =
                    self.builder
                        .ins()
                        .load(types::I64, MemFlagsData::trusted(), address, offset);
                self.define(*slot, value)?;
            }
        }
        let entry = *self
            .blocks
            .first()
            .ok_or_else(|| fault("jit-plan-entry-block"))?;
        self.builder.ins().jump(entry, &[]);
        for (resume, label) in resumes {
            self.builder.switch_to_block(label);
            let parent = self.load(self.record, 1)?;
            let parent_record = self.load(self.record, 2)?;
            self.set_return(parent, parent_record)?;
            for (index, slot) in live[resume.0].iter().copied().enumerate() {
                let value = self.load(self.record, index + 3)?;
                self.define(slot, value)?;
            }
            let zero = self.zero();
            self.frame(
                &function.location,
                FrameOp::ContinuationRelease,
                self.record,
                zero,
                Repr::Handle,
            )?;
            self.builder
                .ins()
                .jump(self.blocks[resume.0], &[self.data.into()]);
        }
        for (index, block) in function.blocks.iter().enumerate() {
            let label = self.blocks[index];
            self.builder.switch_to_block(label);
            for (index, slot) in block.params.iter().copied().enumerate() {
                self.define(slot, self.builder.block_params(label)[index])?;
            }
            for instruction in &block.instrs {
                self.instruction(instruction)?;
            }
            self.terminate(&block.end, &live)?;
        }
        self.builder.switch_to_block(self.exit);
        let zero = self.zero();
        self.builder.ins().return_(&[zero]);
        self.builder.seal_all_blocks();
        self.builder.finalize(self.module.target_config());
        Ok(())
    }

    fn instruction(&mut self, instruction: &Instr) -> Result<(), Failed> {
        let (dst, value) = match instruction {
            Instr::Const { dst, word } => (*dst, self.builder.ins().iconst(types::I64, *word)),
            Instr::HasItem { dst, item } => {
                let item = self.value(*item)?;
                let available = self.builder.ins().icmp_imm_s(
                    cranelift_codegen::ir::condcodes::IntCC::SignedGreaterThanOrEqual,
                    item,
                    0,
                );
                (*dst, self.builder.ins().uextend(types::I64, available))
            }
            Instr::Kernel { dst, op, args } => {
                let [a, b] = self.args(*args)?;
                (*dst, self.shim(self.base + op.0, a, b)?)
            }
            Instr::Native {
                dst,
                check,
                machine,
                args,
            } => {
                let [a, b] = self.args(*args)?;
                self.shim(self.base + check.0, a, b)?;
                let value = match machine {
                    Machine::Add => self.builder.ins().iadd(a, b),
                    Machine::Subtract => self.builder.ins().isub(a, b),
                    Machine::Multiply => self.builder.ins().imul(a, b),
                    Machine::Negate => self.builder.ins().ineg(a),
                    Machine::Remainder(law) => self.remainder(*law, a, b),
                    Machine::Modulo => self.remainder(DivisionProfile::Euclidean, a, b),
                };
                (*dst, value)
            }
        };
        self.define(dst, value)
    }

    #[implements("FR-562-AC-8")]
    fn remainder(&mut self, law: DivisionProfile, dividend: Value, divisor: Value) -> Value {
        // The checked interval excludes zero. Cranelift's srem also handles
        // MIN % -1, whose remainder fits even though the quotient does not.
        let remainder = self.builder.ins().srem(dividend, divisor);
        match law {
            DivisionProfile::Truncating => remainder,
            DivisionProfile::Floor => {
                let signs = self.builder.ins().bxor(remainder, divisor);
                let opposite_sign = self
                    .builder
                    .ins()
                    .icmp_imm_s(IntCC::SignedLessThan, signs, 0);
                let nonzero = self.builder.ins().icmp_imm_s(IntCC::NotEqual, remainder, 0);
                let correct_sign = self.builder.ins().band(opposite_sign, nonzero);
                let adjusted = self.builder.ins().iadd(remainder, divisor);
                self.builder.ins().select(correct_sign, adjusted, remainder)
            }
            DivisionProfile::Euclidean => {
                let negative = self
                    .builder
                    .ins()
                    .icmp_imm_s(IntCC::SignedLessThan, remainder, 0);
                let negative_divisor =
                    self.builder
                        .ins()
                        .icmp_imm_s(IntCC::SignedLessThan, divisor, 0);
                let added = self.builder.ins().iadd(remainder, divisor);
                let subtracted = self.builder.ins().isub(remainder, divisor);
                let adjusted = self
                    .builder
                    .ins()
                    .select(negative_divisor, subtracted, added);
                self.builder.ins().select(negative, adjusted, remainder)
            }
        }
    }

    fn terminate(
        &mut self,
        end: &Terminator,
        live: &[std::collections::BTreeSet<SlotId>],
    ) -> Result<(), Failed> {
        match end {
            Terminator::Return(slot) => self.return_value(*slot)?,
            Terminator::Jump(edge) => {
                let (label, arguments) = self.edge(edge)?;
                self.builder.ins().jump(label, &arguments);
            }
            Terminator::Branch {
                on,
                then,
                otherwise,
            } => {
                let condition = self.value(*on)?;
                let (then, yes) = self.edge(then)?;
                let (otherwise, no) = self.edge(otherwise)?;
                self.builder
                    .ins()
                    .brif(condition, then, &yes, otherwise, &no);
            }
            Terminator::Call {
                callee,
                args,
                resume,
                kind,
                location,
            } => {
                let (frame, arguments) = self.call_arguments(*callee, args, location)?;
                let zero = self.zero();
                let native = self
                    .module
                    .declare_func_in_func(self.ids[callee.0], self.builder.func);
                if *kind == CallKind::Activation {
                    self.activate(
                        native,
                        (frame, arguments),
                        *resume,
                        &live[resume.0],
                        location,
                    )?;
                } else {
                    self.frame(location, FrameOp::FrameEnter, frame, zero, Repr::Handle)?;
                    let call = self
                        .builder
                        .ins()
                        .call(native, &[self.ctx, arguments, zero, zero, zero]);
                    let result = self.builder.inst_results(call)[0];
                    self.leave_on_failure();
                    self.frame(location, FrameOp::FrameLeave, frame, zero, Repr::Handle)?;
                    self.builder
                        .ins()
                        .jump(self.blocks[resume.0], &[result.into()]);
                }
            }
            Terminator::TailCall {
                callee,
                args,
                resume,
                location,
            } => {
                let (frame, arguments) = self.call_arguments(*callee, args, location)?;
                let zero = self.zero();
                let [parent, record] = self.get_return()?;
                let callee = self
                    .module
                    .declare_func_in_func(self.ids[callee.0], self.builder.func);
                let forward = self.builder.create_block();
                let save = self.builder.create_block();
                self.builder.ins().brif(parent, forward, &[], save, &[]);
                self.builder.switch_to_block(forward);
                self.frame(location, FrameOp::FrameEnter, frame, zero, Repr::Handle)?;
                self.builder
                    .ins()
                    .return_call(callee, &[self.ctx, arguments, zero, parent, record]);
                self.builder.switch_to_block(save);
                self.activate(
                    callee,
                    (frame, arguments),
                    *resume,
                    &live[resume.0],
                    location,
                )?;
            }
        }
        Ok(())
    }

    fn activate(
        &mut self,
        callee: cranelift_codegen::ir::FuncRef,
        (frame, arguments): (Value, Value),
        resume: fsl_plan::BlockId,
        live: &std::collections::BTreeSet<SlotId>,
        location: &ExpressionLocation,
    ) -> Result<(), Failed> {
        let zero = self.zero();
        let slots = live
            .len()
            .checked_add(3)
            .and_then(|n| i64::try_from(n).ok())
            .ok_or_else(|| fault("jit-plan-continuation-size"))?;
        let slots = self.builder.ins().iconst(types::I64, slots);
        let record = self.frame(
            location,
            FrameOp::ContinuationStart,
            slots,
            zero,
            Repr::Handle,
        )?;
        let tag = self.builder.ins().iconst(
            types::I64,
            i64::try_from(resume.0 + 1).map_err(|_| fault("jit-plan-resume-index"))?,
        );
        let [parent, parent_record] = self.get_return()?;
        for (slot, value) in [tag, parent, parent_record].into_iter().enumerate() {
            self.frame(
                location,
                FrameOp::ContinuationStore { slot },
                record,
                value,
                Repr::Handle,
            )?;
        }
        for (index, slot) in live.iter().copied().enumerate() {
            let value = self.value(slot)?;
            self.frame(
                location,
                FrameOp::ContinuationStore { slot: index + 3 },
                record,
                value,
                Repr::Handle,
            )?;
        }
        self.frame(location, FrameOp::FrameEnter, frame, zero, Repr::Handle)?;
        let own =
            i64::try_from(self.function_index + 1).map_err(|_| fault("jit-resume-function-id"))?;
        let own = self.builder.ins().iconst(types::I64, own);
        self.builder
            .ins()
            .return_call(callee, &[self.ctx, arguments, zero, own, record]);
        Ok(())
    }

    fn call_arguments(
        &mut self,
        callee: FunctionId,
        arguments: &[SlotId],
        location: &ExpressionLocation,
    ) -> Result<(Value, Value), Failed> {
        let identity = self.identities[callee.0]
            .as_ref()
            .ok_or_else(|| fault("jit-plan-callee-identity"))?;
        let function = &self.functions[callee.0];
        let zero = self.zero();
        let frame = self.frame(
            location,
            FrameOp::FrameStart {
                callee: identity.clone(),
            },
            zero,
            zero,
            Repr::Handle,
        )?;
        for (&argument, target) in arguments.iter().zip(&function.params) {
            let rep = self.function.slots[argument.0];
            let target = target.map_or(Rep::Handle, |slot| function.slots[slot.0]);
            let value = self.value(argument)?;
            self.frame(
                location,
                FrameOp::FrameArgument {
                    boolean: rep == Rep::Boolean,
                    integer: matches!(rep, Rep::Int { .. }),
                    target_boolean: target == Rep::Boolean,
                    target_integer: matches!(target, Rep::Int { .. }),
                    count_occurrence: true,
                },
                frame,
                value,
                if rep == Rep::Handle {
                    Repr::Handle
                } else {
                    Repr::Register
                },
            )?;
        }
        let arguments = self.frame(location, FrameOp::FrameAddress, frame, zero, Repr::Handle)?;
        Ok((frame, arguments))
    }

    fn return_value(&mut self, slot: SlotId) -> Result<(), Failed> {
        let value = self.value(slot)?;
        let [parent, record] = self.get_return()?;
        let native = self.builder.create_block();
        let resume = self.builder.create_block();
        self.builder.ins().brif(parent, resume, &[], native, &[]);
        self.builder.switch_to_block(native);
        self.builder.ins().return_(&[value]);
        self.builder.switch_to_block(resume);
        let tag = self.load(record, 0)?;
        let zero = self.zero();
        let dispatch = self
            .module
            .declare_func_in_func(self.resume_dispatch, self.builder.func);
        self.builder
            .ins()
            .return_call(dispatch, &[self.ctx, value, tag, parent, record]);
        Ok(())
    }

    fn edge(&mut self, edge: &Edge) -> Result<(Block, Vec<BlockArg>), Failed> {
        let args = edge
            .args
            .iter()
            .map(|slot| self.value(*slot).map(Into::into))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((self.blocks[edge.to.0], args))
    }

    fn define(&mut self, slot: SlotId, value: Value) -> Result<(), Failed> {
        let slot = self
            .slots
            .get(slot.0)
            .ok_or_else(|| fault("jit-plan-slot-index"))?;
        self.builder.def_var(*slot, value);
        Ok(())
    }

    fn args(&mut self, args: [Option<SlotId>; 2]) -> Result<[Value; 2], Failed> {
        let a = if let Some(slot) = args[0] {
            self.value(slot)?
        } else {
            self.zero()
        };
        let b = if let Some(slot) = args[1] {
            self.value(slot)?
        } else {
            self.zero()
        };
        Ok([a, b])
    }

    fn value(&mut self, slot: SlotId) -> Result<Value, Failed> {
        let slot = self
            .slots
            .get(slot.0)
            .ok_or_else(|| fault("jit-plan-slot-index"))?;
        Ok(self.builder.use_var(*slot))
    }

    fn zero(&mut self) -> Value {
        self.builder.ins().iconst(types::I64, 0)
    }

    fn return_vars(&self) -> Result<[Variable; 2], Failed> {
        let (Some(function), Some(record)) = (self.return_function, self.return_record) else {
            return Err(fault("jit-plan-return-variables"));
        };
        Ok([function, record])
    }

    fn set_return(&mut self, function: Value, record: Value) -> Result<(), Failed> {
        let [func_var, record_var] = self.return_vars()?;
        self.builder.def_var(func_var, function);
        self.builder.def_var(record_var, record);
        Ok(())
    }

    fn get_return(&mut self) -> Result<[Value; 2], Failed> {
        let vars = self.return_vars()?;
        Ok(vars.map(|var| self.builder.use_var(var)))
    }

    fn load(&mut self, data: Value, slot: usize) -> Result<Value, Failed> {
        let zero = self.zero();
        self.frame(
            &self.function.location,
            FrameOp::ContinuationLoad { slot },
            data,
            zero,
            Repr::Handle,
        )
    }

    fn frame(
        &mut self,
        location: &ExpressionLocation,
        kind: FrameOp,
        a: Value,
        b: Value,
        second: Repr,
    ) -> Result<Value, Failed> {
        let id = self.ops.len();
        self.ops.push(Operation {
            kind: ShimOp::Frame(kind),
            operands: [Repr::Handle, second],
            location: location.clone(),
            sites: [None, None],
        });
        self.shim(id, a, b)
    }

    #[implements("FR-561-AC-1")]
    fn shim(&mut self, id: usize, a: Value, b: Value) -> Result<Value, Failed> {
        let Some(operation) = self.ops.get(id) else {
            return Err(fault("jit-plan-op-index"));
        };
        let operands = operation.operands;
        let location = operation.location.clone();
        let sites = operation.sites.clone();
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Literal(value)),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(self.literal_shim, *value, operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::CheckNative(operation)),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.check_native_shim,
                *operation,
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Arithmetic(operator)),
            ..
        }) = self.ops.get(id)
        {
            let shim = match operator {
                filament_checked::node::Arithmetic::Add => self.integer_add_shim,
                filament_checked::node::Arithmetic::Subtract => self.integer_subtract_shim,
                filament_checked::node::Arithmetic::Multiply => self.integer_multiply_shim,
            };
            return self.typed_call(shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Rational { operator, domain }),
            ..
        }) = self.ops.get(id)
        {
            let shim = match operator {
                filament_exact::ArithmeticOperator::Add => self.rational_add_shim,
                filament_exact::ArithmeticOperator::Subtract => self.rational_subtract_shim,
                filament_exact::ArithmeticOperator::Multiply => self.rational_multiply_shim,
                filament_exact::ArithmeticOperator::Divide => self.rational_divide_shim,
            };
            return self.typed_call(shim, *domain, operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::RationalNegate(domain)),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.rational_negate_shim,
                *domain,
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Decimal { operator, target }),
            ..
        }) = self.ops.get(id)
        {
            let shim = match operator {
                filament_exact::ArithmeticOperator::Add => self.decimal_add_shim,
                filament_exact::ArithmeticOperator::Subtract => self.decimal_subtract_shim,
                filament_exact::ArithmeticOperator::Multiply => self.decimal_multiply_shim,
                filament_exact::ArithmeticOperator::Divide => self.decimal_divide_shim,
            };
            return self.typed_call(shim, *target, operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::DecimalNegate(target)),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.decimal_negate_shim,
                *target,
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::Negate))
        ) {
            return self.typed_call(self.negate_shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::Divide {
                    operator,
                    selection,
                }),
            ..
        }) = self.ops.get(id)
        {
            let (shim, data) = match operator {
                filament_checked::node::IntegerDivisionOperator::Div => (
                    self.divide_quotient_shim,
                    crate::shim::DivideOperationData {
                        selection: selection.clone(),
                    },
                ),
                filament_checked::node::IntegerDivisionOperator::Rem => (
                    self.divide_remainder_shim,
                    crate::shim::DivideOperationData {
                        selection: selection.clone(),
                    },
                ),
                filament_checked::node::IntegerDivisionOperator::Mod => {
                    return self.typed_call(self.modulo_shim, (), operands, location, sites, a, b);
                }
            };
            return self.typed_call(shim, data, operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::ExactDivide(domain)),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.exact_divide_shim,
                *domain,
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Order { operator, kind }),
            ..
        }) = self.ops.get(id)
        {
            let shim = match operator {
                filament_exact::OrderingOperator::Less => self.order_less_shim,
                filament_exact::OrderingOperator::LessOrEqual => self.order_less_equal_shim,
                filament_exact::OrderingOperator::Greater => self.order_greater_shim,
                filament_exact::OrderingOperator::GreaterOrEqual => self.order_greater_equal_shim,
            };
            return self.typed_call(
                shim,
                crate::shim::OrderOperationData { kind: *kind },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::Equality {
                    checked,
                    left_boolean,
                    left_integer,
                    right_boolean,
                    right_integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.equality_shim,
                crate::shim::EqualityOperationData {
                    checked: *checked,
                    left_boolean: *left_boolean,
                    left_integer: *left_integer,
                    right_boolean: *right_boolean,
                    right_integer: *right_integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::Not))
        ) {
            return self.typed_call(self.not_shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Connective(connective)),
            ..
        }) = self.ops.get(id)
        {
            let shim = match connective {
                filament_checked::node::Connective::And => self.and_shim,
                filament_checked::node::Connective::Or => self.or_shim,
                filament_checked::node::Connective::Implies => self.implies_shim,
            };
            return self.typed_call(shim, (), operands, location, sites, a, b);
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::MaterializeInteger))
        ) {
            return self.typed_call(self.materialize_shim, (), operands, location, sites, a, b);
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::UnboxInteger))
        ) {
            return self.typed_call(self.unbox_shim, (), operands, location, sites, a, b);
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::Size))
        ) {
            return self.typed_call(self.size_shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::PopulationObjects {
                    population,
                    value_type,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.population_objects_shim,
                crate::shim::PopulationObjectsData {
                    population: population.clone(),
                    value_type: *value_type,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::NamedAllInstances {
                    population,
                    members,
                    kind,
                    target,
                    bound,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.named_all_instances_shim,
                crate::shim::NamedAllInstancesData {
                    population: population.clone(),
                    members: *members,
                    kind: *kind,
                    target: *target,
                    bound: *bound,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::SequenceBound),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.sequence_bound_shim,
                (),
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::SequenceStart),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.sequence_start_shim,
                (),
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::SequenceHasNext),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.sequence_has_next_shim,
                (),
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::SequenceAdvance),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.sequence_advance_shim,
                (),
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::SequencePush { boolean, integer }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.sequence_push_shim,
                crate::shim::SequencePushData {
                    boolean: *boolean,
                    integer: *integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::SequenceFinish { collection_type }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.sequence_finish_shim,
                *collection_type,
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::BuildStart))
        ) {
            return self.typed_call(self.build_start_shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::BuildValue { boolean, integer }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.build_value_shim,
                crate::shim::BuildValueData {
                    boolean: *boolean,
                    integer: *integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::UnionIsMember {
                    declaration,
                    member,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.union_is_member_shim,
                crate::shim::UnionMemberData {
                    declaration,
                    member: *member,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::UnionPayload {
                    declaration,
                    member,
                    position,
                    boolean,
                    integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.union_payload_shim,
                crate::shim::UnionPayloadData {
                    declaration,
                    member: *member,
                    position: *position,
                    boolean: *boolean,
                    integer: *integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::Field {
                    field,
                    optional,
                    value_type,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.field_shim,
                crate::shim::FieldData {
                    field: field.clone(),
                    optional: *optional,
                    value_type,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Present),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(self.present_shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::OptionValue),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(self.option_value_shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::OptionSome {
                    value_type,
                    boolean,
                    integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.option_some_shim,
                crate::shim::OptionSomeData {
                    value_type,
                    boolean: *boolean,
                    integer: *integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::Attribute {
                    field,
                    optional,
                    value_type,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.attribute_shim,
                crate::shim::AttributeData {
                    field: *field,
                    optional: *optional,
                    value_type: *value_type,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::Navigate {
                    relationship,
                    near,
                    unique,
                    value_type,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.navigate_shim,
                crate::shim::NavigateData {
                    relationship: *relationship,
                    near: *near,
                    unique: *unique,
                    value_type: *value_type,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::Contains {
                    item_boolean,
                    item_integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.contains_shim,
                crate::shim::ContainsData {
                    item_boolean: *item_boolean,
                    item_integer: *item_integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::TupleProject {
                    declaration,
                    position,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.tuple_project_shim,
                crate::shim::TupleProjectData {
                    declaration: declaration.clone(),
                    position: *position,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::BuildRecord { declaration, slots }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.build_record_shim,
                crate::shim::BuildRecordData {
                    declaration: declaration.clone(),
                    slots: slots.clone(),
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::BuildTuple { declaration }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.build_tuple_shim,
                crate::shim::BuildTupleData {
                    declaration: declaration.clone(),
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::BuildUnion {
                    declaration,
                    member,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.build_union_shim,
                crate::shim::BuildUnionData {
                    declaration: declaration.clone(),
                    member: *member,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::BuildCollection { collection_type }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.build_collection_shim,
                crate::shim::BuildCollectionData { collection_type },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::Index))
        ) {
            return self.typed_call(self.index_shim, (), operands, location, sites, a, b);
        }
        if matches!(
            self.ops.get(id).map(|op| &op.kind),
            Some(ShimOp::Kernel(fsl_plan::KernelOp::DropFirst))
        ) {
            return self.typed_call(self.drop_first_shim, (), operands, location, sites, a, b);
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::RemoveOne {
                    item_boolean,
                    item_integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.remove_one_shim,
                crate::shim::RemoveOneData {
                    item_boolean: *item_boolean,
                    item_integer: *item_integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Flatten { result_type }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.flatten_shim,
                crate::shim::FlattenData { result_type },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::ConvertCollection { target }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.convert_collection_shim,
                crate::shim::ConvertCollectionData { target },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::ConvertDecimal { target }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.convert_decimal_shim,
                crate::shim::ConvertDecimalData { target },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::ConvertText { target, operation }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.convert_text_shim,
                crate::shim::ConvertTextData { target, operation },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::ConvertScalar {
                    operand,
                    source_type,
                    target_type,
                    source_boolean,
                    source_integer,
                    integer_result,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.convert_scalar_shim,
                crate::shim::ConvertScalarData {
                    operand,
                    source_type,
                    target_type,
                    source_boolean: *source_boolean,
                    source_integer: *source_integer,
                    integer_result: *integer_result,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Reaches(edge)),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.reaches_shim,
                crate::shim::ReachesData { edge },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::Coerce(target)),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.coerce_shim,
                crate::shim::CoerceData { target },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::IterationStart {
                    shape,
                    value_type,
                    direct_integer_sum: _,
                    reduce,
                    has_identity,
                    identity_boolean,
                    identity_integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.iteration_start_shim,
                crate::shim::IterationStartData {
                    shape: *shape,
                    value_type,
                    reduce: *reduce,
                    has_identity: *has_identity,
                    identity_boolean: *identity_boolean,
                    identity_integer: *identity_integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::IterationNext {
                    element_boolean,
                    element_integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.iteration_next_shim,
                crate::shim::IterationNextData {
                    element_boolean: *element_boolean,
                    element_integer: *element_integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Kernel(fsl_plan::KernelOp::IterationAccumulator { boolean, integer }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.iteration_accumulator_shim,
                crate::shim::IterationAccumulatorData {
                    boolean: *boolean,
                    integer: *integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::IterationAbsorb {
                    shape,
                    value_type,
                    summand,
                    result_boolean,
                    result_integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.iteration_absorb_shim,
                crate::shim::IterationAbsorbData {
                    shape: *shape,
                    value_type,
                    summand: summand.clone(),
                    result_boolean: *result_boolean,
                    result_integer: *result_integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind:
                ShimOp::Kernel(fsl_plan::KernelOp::IterationFinish {
                    shape,
                    value_type,
                    result_boolean,
                    result_integer,
                }),
            ..
        }) = self.ops.get(id)
        {
            return self.typed_call(
                self.iteration_finish_shim,
                crate::shim::IterationFinishData {
                    shape: *shape,
                    value_type,
                    result_boolean: *result_boolean,
                    result_integer: *result_integer,
                },
                operands,
                location,
                sites,
                a,
                b,
            );
        }
        if let Some(Operation {
            kind: ShimOp::Frame(kind),
            ..
        }) = self.ops.get(id)
        {
            return match kind {
                FrameOp::FrameStart { callee } => self.typed_call(
                    self.frame_start_shim,
                    callee.clone(),
                    operands,
                    location,
                    sites,
                    a,
                    b,
                ),
                FrameOp::FrameArgument {
                    boolean,
                    integer,
                    target_boolean,
                    target_integer,
                    count_occurrence,
                } => self.typed_call(
                    self.frame_argument_shim,
                    crate::shim::FrameArgumentData {
                        boolean: *boolean,
                        integer: *integer,
                        target_boolean: *target_boolean,
                        target_integer: *target_integer,
                        count_occurrence: *count_occurrence,
                    },
                    operands,
                    location,
                    sites,
                    a,
                    b,
                ),
                FrameOp::FrameEnter => {
                    self.typed_call(self.frame_enter_shim, (), operands, location, sites, a, b)
                }
                FrameOp::FrameAddress => {
                    self.typed_call(self.frame_address_shim, (), operands, location, sites, a, b)
                }
                FrameOp::ContinuationStart => self.typed_call(
                    self.continuation_start_shim,
                    (),
                    operands,
                    location,
                    sites,
                    a,
                    b,
                ),
                FrameOp::ContinuationStore { slot } => self.typed_call(
                    self.continuation_store_shim,
                    *slot,
                    operands,
                    location,
                    sites,
                    a,
                    b,
                ),
                FrameOp::ContinuationLoad { slot } => self.typed_call(
                    self.continuation_load_shim,
                    *slot,
                    operands,
                    location,
                    sites,
                    a,
                    b,
                ),
                FrameOp::ContinuationRelease => self.typed_call(
                    self.continuation_release_shim,
                    (),
                    operands,
                    location,
                    sites,
                    a,
                    b,
                ),
                FrameOp::FrameLeave => {
                    self.typed_call(self.frame_leave_shim, (), operands, location, sites, a, b)
                }
            };
        }
        Err(fault("jit-plan-operation-has-typed-shim"))
    }

    fn typed_call<T: Send + Sync + 'g>(
        &mut self,
        shim: FuncId,
        data: T,
        operands: [Repr; 2],
        location: ExpressionLocation,
        sites: [Option<ExpressionLocation>; 2],
        a: Value,
        b: Value,
    ) -> Result<Value, Failed> {
        let record = self.pool.retain(OperandRecord {
            data,
            meta: OperandMeta {
                operands,
                location,
                sites,
            },
        });
        let address =
            i64::try_from(record as usize).map_err(|_| fault("jit-operand-record-address"))?;
        let record = self.builder.ins().iconst(self.pointer, address);
        let function = self.module.declare_func_in_func(shim, self.builder.func);
        let call = self.builder.ins().call(function, &[self.ctx, record, a, b]);
        let value = self.builder.inst_results(call)[0];
        self.leave_on_failure();
        Ok(value)
    }

    fn leave_on_failure(&mut self) {
        let failed =
            self.builder
                .ins()
                .load(types::I64, MemFlagsData::trusted(), self.ctx, FAILED_OFFSET);
        let next = self.builder.create_block();
        self.builder.ins().brif(failed, self.exit, &[], next, &[]);
        self.builder.switch_to_block(next);
    }
}

fn narrow(builder: &mut FunctionBuilder<'_>, pointer: Type, value: Value) -> Value {
    if pointer == types::I64 {
        value
    } else {
        builder.ins().ireduce(pointer, value)
    }
}

fn wide(builder: &mut FunctionBuilder<'_>, pointer: Type, value: Value) -> Value {
    if pointer == types::I64 {
        value
    } else {
        builder.ins().uextend(types::I64, value)
    }
}
