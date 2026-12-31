// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct Cranelift ABI and recursive lowering for FR-1070 scalar clauses.
//!
//! Clause entries use the immutable packed state as their only state input.
//! The operation/frame emitter builds on the same value and packed-bit ABI.

use super::{frame_candidates::reference_codes, relation::RelationClause, CompileError};
use crate::exec::{PackedCode, PackedModule};
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::{
    condcodes::{FloatCC, IntCC},
    types, AbiParam, InstBuilder, MemFlagsData, Value,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{default_libcall_names, FuncId, Linkage, Module, ModuleReloc};
use fsl_eval::simulation::{
    NativeClause, NativeExpression, NativeFrameAction, NativeFrameObject,
    NativeKernelPreparationMeter, NativeKernelPreparationStopped, NativeModelIr, NativeObservation,
    NativeValueDomain,
};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

type ClauseEntry = usize;
type FrameEntry = usize;

struct ClauseJob<'a> {
    clause: &'a NativeClause,
    roots: Vec<usize>,
    pre_only: bool,
}

fn packed_module() -> Result<PackedCode, CompileError> {
    use cranelift_codegen::settings::{self, Configurable};

    let mut flags = settings::builder();
    flags
        .set("opt_level", "speed")
        .map_err(|_| CompileError::Target)?;
    flags
        .set("use_colocated_libcalls", "false")
        .map_err(|_| CompileError::Target)?;
    let pic = if cfg!(target_arch = "x86_64") {
        "true"
    } else {
        "false"
    };
    flags.set("is_pic", pic).map_err(|_| CompileError::Target)?;
    let isa = cranelift_native::builder()
        .map_err(|_| CompileError::Target)?
        .finish(settings::Flags::new(flags))
        .map_err(|_| CompileError::Target)?;
    Ok(PackedCode::new(JITModule::new(JITBuilder::with_isa(
        isa,
        default_libcall_names(),
    ))))
}

impl<'a> ClauseJob<'a> {
    fn predicate(clause: &'a NativeClause) -> Self {
        Self {
            clause,
            roots: vec![clause.root],
            pre_only: false,
        }
    }
}

pub(super) struct CompiledClauses {
    code: PackedModule,
    invariants: Vec<usize>,
    preconditions: Vec<Vec<usize>>,
    postconditions: Vec<Vec<usize>>,
    relations: Vec<Vec<RelationClause>>,
}

impl CompiledClauses {
    pub(super) fn compile(
        ir: &NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        let mut clauses = Vec::new();
        let invariants = (0..ir.invariants.len()).collect::<Vec<_>>();
        clauses.extend(ir.invariants.iter().map(ClauseJob::predicate));
        let mut preconditions = Vec::with_capacity(ir.operations.len());
        let mut postconditions = Vec::with_capacity(ir.operations.len());
        for operation in &ir.operations {
            let pre_start = clauses.len();
            clauses.extend(operation.preconditions.iter().map(ClauseJob::predicate));
            preconditions.push((pre_start..clauses.len()).collect());
            let post_start = clauses.len();
            clauses.extend(operation.postconditions.iter().map(ClauseJob::predicate));
            postconditions.push((post_start..clauses.len()).collect());
        }
        let relations = ir
            .operations
            .iter()
            .map(|operation| {
                if operation
                    .frame
                    .iter()
                    .any(|action| !matches!(action, NativeFrameAction::WriteField { .. }))
                {
                    return Ok(Vec::new());
                }
                operation
                    .postconditions
                    .iter()
                    .map(|clause| {
                        let (plan, roots) = RelationClause::compile(clause, clauses.len(), meter)?;
                        if !roots.is_empty() {
                            clauses.push(ClauseJob {
                                clause,
                                roots,
                                pre_only: true,
                            });
                        }
                        Ok(plan)
                    })
                    .collect::<Result<Vec<_>, CompileError>>()
            })
            .collect::<Result<Vec<_>, CompileError>>()?;
        meter_table::<usize>(meter, invariants.capacity())?;
        meter_nested(meter, &preconditions)?;
        meter_nested(meter, &postconditions)?;
        meter_nested(meter, &relations)?;
        Ok(Self {
            code: Self::emit(ir, meter, clauses)?,
            invariants,
            preconditions,
            postconditions,
            relations,
        })
    }

    pub(super) fn predicates(
        ir: &NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
        selected: Vec<&NativeClause>,
    ) -> Result<Self, CompileError> {
        let jobs = selected.into_iter().map(ClauseJob::predicate).collect();
        Ok(Self {
            code: Self::emit(ir, meter, jobs)?,
            invariants: Vec::new(),
            preconditions: Vec::new(),
            postconditions: Vec::new(),
            relations: Vec::new(),
        })
    }

    fn emit(
        ir: &NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
        clauses: Vec<ClauseJob<'_>>,
    ) -> Result<PackedModule, CompileError> {
        let mut module = packed_module()?;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.params.extend([
            AbiParam::new(pointer),    // pre-state packed bytes
            AbiParam::new(pointer),    // post/current-state packed bytes
            AbiParam::new(pointer),    // local packed ordinals
            AbiParam::new(types::I64), // receiver identity ordinal
            AbiParam::new(pointer),    // full-width result rank
        ]);
        let ids = clauses
            .iter()
            .enumerate()
            .map(|(index, _)| {
                module
                    .declare_function(
                        &format!("native_clause_{index}"),
                        Linkage::Local,
                        &signature,
                    )
                    .map_err(|_| CompileError::Declare)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let state_bytes = packed_state_bytes(ir)?;
        let local_slots = clauses
            .iter()
            .map(|job| clause_local_slots(job.clause))
            .collect::<Result<Vec<_>, _>>()?;
        let result_slots = clauses
            .iter()
            .map(|job| job.roots.len())
            .collect::<Vec<_>>();
        meter_table::<FuncId>(meter, ids.capacity())?;
        meter_table::<usize>(meter, local_slots.capacity())?;
        meter_table::<usize>(meter, result_slots.capacity())?;
        for (id, job) in ids.iter().zip(&clauses) {
            emit_clause(&mut module, *id, &signature, job, ir, meter)?;
        }
        module
            .finalize_definitions()
            .map_err(|_| CompileError::Finalize)?;
        Ok(PackedModule::new(
            module,
            ids,
            state_bytes,
            local_slots,
            Some(result_slots),
        ))
    }

    pub(super) fn entry(&self, index: usize) -> Option<ClauseEntry> {
        self.code.contains(index).then_some(index)
    }

    pub(super) fn invariant_indices(&self) -> &[usize] {
        &self.invariants
    }

    pub(super) fn precondition_indices(&self, operation: usize) -> Option<&[usize]> {
        self.preconditions.get(operation).map(Vec::as_slice)
    }

    pub(super) fn postcondition_indices(&self, operation: usize) -> Option<&[usize]> {
        self.postconditions.get(operation).map(Vec::as_slice)
    }

    pub(super) fn evaluate(
        &self,
        index: usize,
        pre: &[u8],
        post: &[u8],
        locals: &[u128],
        receiver: u64,
    ) -> Result<bool, CompileError> {
        let entry = self.entry(index).ok_or(CompileError::MalformedIr)?;
        let mut result = [0];
        self.code
            .call_clause(entry, pre, post, locals, receiver, &mut result)
            .ok_or(CompileError::MalformedIr)?;
        Ok(result[0] != 0)
    }

    pub(super) fn relation(&self, operation: usize) -> &[RelationClause] {
        &self.relations[operation]
    }

    pub(super) fn ranks(
        &self,
        entry: usize,
        pre: &[u8],
        locals: &[u128],
        receiver: u64,
        output: &mut [u128],
    ) -> Result<(), CompileError> {
        self.code
            .call_clause(entry, pre, pre, locals, receiver, output)
            .ok_or(CompileError::MalformedIr)
    }
}

/// Direct successor-frame lowering. One generated entry copies the predecessor
/// and applies every ordered membership/field action for one operation.
pub(super) struct CompiledFrames {
    code: PackedModule,
}

impl CompiledFrames {
    pub(super) fn compile(
        ir: &NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        let mut module = packed_module()?;
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.params.extend([
            AbiParam::new(pointer),
            AbiParam::new(pointer),
            AbiParam::new(pointer),
            AbiParam::new(types::I64),
        ]);
        signature.returns.push(AbiParam::new(types::I64));
        let ids = ir
            .operations
            .iter()
            .enumerate()
            .map(|(index, _)| {
                module
                    .declare_function(&format!("native_frame_{index}"), Linkage::Local, &signature)
                    .map_err(|_| CompileError::Declare)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let state_bytes = packed_state_bytes(ir)?;
        let local_slots = ir
            .operations
            .iter()
            .map(operation_local_slots)
            .collect::<Result<Vec<_>, _>>()?;
        meter_table::<FuncId>(meter, ids.capacity())?;
        meter_table::<usize>(meter, local_slots.capacity())?;
        for (id, operation) in ids.iter().zip(&ir.operations) {
            emit_frame(&mut module, *id, &signature, operation, ir, meter)?;
        }
        module
            .finalize_definitions()
            .map_err(|_| CompileError::Finalize)?;
        Ok(Self {
            code: PackedModule::new(module, ids, state_bytes, local_slots, None),
        })
    }

    pub(super) fn entry(&self, index: usize) -> Option<FrameEntry> {
        self.code.contains(index).then_some(index)
    }

    pub(super) fn apply(
        &self,
        operation: usize,
        predecessor: &[u8],
        locals: &[u128],
        receiver: u64,
    ) -> Result<Option<Vec<u8>>, CompileError> {
        let Some(entry) = self.entry(operation) else {
            return Err(CompileError::MalformedIr);
        };
        let mut output = Vec::new();
        output
            .try_reserve_exact(predecessor.len())
            .map_err(|_| CompileError::Allocation)?;
        output.resize(predecessor.len(), 0);
        let accepted = self
            .code
            .call_frame(entry, predecessor, &mut output, locals, receiver)
            .ok_or(CompileError::MalformedIr)?;
        Ok((accepted != 0).then_some(output))
    }
}

#[implements("FR-1070-AC-7")]
pub(super) fn meter_table<T>(
    meter: &mut dyn NativeKernelPreparationMeter,
    capacity: usize,
) -> Result<(), CompileError> {
    let bytes = capacity
        .checked_mul(std::mem::size_of::<T>())
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(CompileError::Allocation)?;
    if bytes != 0 {
        meter
            .retain_code(bytes)
            .map_err(|_| CompileError::PreparationStopped)?;
    }
    Ok(())
}

pub(super) fn meter_nested<T>(
    meter: &mut dyn NativeKernelPreparationMeter,
    tables: &Vec<Vec<T>>,
) -> Result<(), CompileError> {
    meter_table::<Vec<T>>(meter, tables.capacity())?;
    for table in tables {
        meter_table::<T>(meter, table.capacity())?;
    }
    Ok(())
}

fn packed_state_bytes(ir: &NativeModelIr) -> Result<usize, CompileError> {
    let valid_span = |start: usize, width: usize| {
        start
            .checked_add(width)
            .is_some_and(|end| end <= ir.layout.bit_len)
    };
    for object in &ir.layout.objects {
        if !valid_span(object.presence_bit, 1)
            || !valid_span(object.variant_bit, usize::from(object.variant_width))
            || object.variants.iter().any(|variant| {
                variant
                    .fields
                    .iter()
                    .any(|field| !valid_span(field.bit_offset, usize::from(field.bit_width)))
            })
        {
            return Err(CompileError::MalformedIr);
        }
    }
    ir.layout
        .bit_len
        .checked_add(7)
        .map(|bits| bits / 8)
        .ok_or(CompileError::MalformedIr)
}

fn slot_count(maximum: Option<u32>) -> Result<usize, CompileError> {
    maximum
        .map_or(Some(0), |slot| {
            slot.checked_add(1).map(|count| count as usize)
        })
        .ok_or(CompileError::MalformedIr)
}

fn clause_local_slots(clause: &NativeClause) -> Result<usize, CompileError> {
    let maximum = clause
        .parameters
        .iter()
        .map(|parameter| parameter.slot)
        .chain(
            clause
                .nodes
                .iter()
                .filter_map(|node| match &node.expression {
                    NativeExpression::Local(slot) => Some(*slot),
                    _ => None,
                }),
        )
        .max();
    slot_count(maximum)
}

fn operation_local_slots(
    operation: &fsl_eval::simulation::NativeOperation,
) -> Result<usize, CompileError> {
    let mut maximum = operation
        .parameters
        .iter()
        .map(|parameter| parameter.slot)
        .max();
    let slot_of = |object: &NativeFrameObject| match *object {
        NativeFrameObject::Parameter(slot) => Some(slot),
        _ => None,
    };
    for action in &operation.frame {
        let action_max = match action {
            NativeFrameAction::WriteField {
                object, value_slot, ..
            } => Some(*value_slot).max(slot_of(object)),
            NativeFrameAction::DeleteMatchingType {
                object,
                selection_slot,
                arguments,
                ..
            } => Some(*selection_slot)
                .max(slot_of(object))
                .max(arguments.iter().copied().max()),
            NativeFrameAction::Create {
                choice_slot,
                variants,
                ..
            } => variants
                .iter()
                .flat_map(|variant| variant.fields.iter().map(|field| field.value_slot))
                .chain(std::iter::once(*choice_slot))
                .max(),
            NativeFrameAction::SetPresence { object, .. }
            | NativeFrameAction::SetVariant { object, .. } => slot_of(object),
        };
        maximum = maximum.max(action_max);
    }
    slot_count(maximum)
}

fn emit_frame(
    module: &mut JITModule,
    id: FuncId,
    signature: &cranelift_codegen::ir::Signature,
    operation: &fsl_eval::simulation::NativeOperation,
    ir: &NativeModelIr,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<(), CompileError> {
    meter
        .visit()
        .map_err(|NativeKernelPreparationStopped| CompileError::PreparationStopped)?;
    let mut context = module.make_context();
    context.func.signature.clone_from(signature);
    let mut builder_context = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
    builder
        .func
        .dfg
        .mem_flags
        .insert_unchecked(MemFlagsData::new());
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let params = builder.block_params(entry).to_vec();
    let [pre, out, locals, receiver] = params.as_slice() else {
        return Err(CompileError::Abi);
    };
    let byte_len = ir
        .layout
        .bit_len
        .checked_add(7)
        .ok_or(CompileError::MalformedIr)?
        / 8;
    for byte in 0..byte_len {
        let offset = i32::try_from(byte).map_err(|_| CompileError::MalformedIr)?;
        let source = builder
            .ins()
            .load(types::I8, MemFlagsData::new(), *pre, offset);
        builder
            .ins()
            .store(MemFlagsData::new(), source, *out, offset);
    }
    for action in &operation.frame {
        match action {
            NativeFrameAction::DeleteMatchingType {
                object,
                types: delete_types,
                receiver: can_delete_receiver,
                arguments,
                selection_slot,
            } => {
                for (object_index, layout) in ir.layout.objects.iter().enumerate() {
                    let selected_identity =
                        frame_object_value(&mut builder, object, locals, receiver)?;
                    if !matches!(object, NativeFrameObject::Fixed(_)) {
                        return Err(CompileError::MalformedIr);
                    }
                    let fixed = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::Equal,
                        selected_identity,
                        i64::try_from(object_index).map_err(|_| CompileError::MalformedIr)?,
                    );
                    let selected = load_word_local(&mut builder, *locals, *selection_slot)?;
                    let selected = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::NotEqual,
                        selected,
                        0,
                    );
                    let present = read_bits(&mut builder, *pre, layout.presence_bit, 1)?;
                    let present = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::NotEqual,
                        present,
                        0,
                    );
                    let mut receiver_match = None;
                    if *can_delete_receiver {
                        let same = builder.ins().icmp_imm(
                            cranelift_codegen::ir::condcodes::IntCC::Equal,
                            *receiver,
                            i64::try_from(object_index).map_err(|_| CompileError::MalformedIr)?,
                        );
                        receiver_match = Some(same);
                    }
                    for (variant_index, variant) in layout.variants.iter().enumerate() {
                        let tag = read_bits(
                            &mut builder,
                            *pre,
                            layout.variant_bit,
                            usize::from(layout.variant_width),
                        )?;
                        let is_variant = builder.ins().icmp_imm(
                            cranelift_codegen::ir::condcodes::IntCC::Equal,
                            tag,
                            i64::try_from(variant_index).map_err(|_| CompileError::MalformedIr)?,
                        );
                        let can_delete_by_type = delete_types
                            .iter()
                            .any(|target| variant.conforms_to.contains(target));
                        let can_delete = if can_delete_by_type {
                            is_variant
                        } else {
                            let mut bound_match = receiver_match;
                            for parameter in arguments {
                                let rank =
                                    reference_codes(operation, *parameter).and_then(|codes| {
                                        codes.iter().position(|reference| {
                                            layout.contains_reference(reference)
                                                && variant.effective.as_ref()
                                                    == Some(reference.reference.object_type())
                                        })
                                    });
                                let Some(rank) = rank else { continue };
                                let argument = load_word_local(&mut builder, *locals, *parameter)?;
                                let matches = builder.ins().icmp_imm(
                                    cranelift_codegen::ir::condcodes::IntCC::Equal,
                                    argument,
                                    i64::try_from(rank).map_err(|_| CompileError::MalformedIr)?,
                                );
                                bound_match = Some(match bound_match {
                                    Some(current) => builder.ins().bor(current, matches),
                                    None => matches,
                                });
                            }
                            let Some(bound) = bound_match else { continue };
                            bound
                        };
                        let active = builder.ins().band(can_delete, is_variant);
                        let active = builder.ins().band(active, present);
                        let active = builder.ins().band(active, selected);
                        let active = builder.ins().band(active, fixed);
                        let cleared = builder.ins().iconst(types::I64, 0);
                        write_bits_if(&mut builder, *out, layout.presence_bit, 1, cleared, active)?;
                    }
                }
            }
            NativeFrameAction::SetPresence { object, present } => {
                let selected = frame_object_value(&mut builder, object, locals, receiver)?;
                for (object_index, layout) in ir.layout.objects.iter().enumerate() {
                    let same = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::Equal,
                        selected,
                        i64::try_from(object_index).map_err(|_| CompileError::MalformedIr)?,
                    );
                    let value = builder.ins().iconst(types::I64, i64::from(*present));
                    write_bits_if(&mut builder, *out, layout.presence_bit, 1, value, same)?;
                }
            }
            NativeFrameAction::Create {
                object,
                choice_slot,
                variants,
                ..
            } => {
                let object_index =
                    usize::try_from(*object).map_err(|_| CompileError::MalformedIr)?;
                let layout = ir
                    .layout
                    .objects
                    .get(object_index)
                    .ok_or(CompileError::MalformedIr)?;
                let choice = load_word_local(&mut builder, *locals, *choice_slot)?;
                let pre_present = read_bits(&mut builder, *pre, layout.presence_bit, 1)?;
                let absent = builder.ins().icmp_imm(
                    cranelift_codegen::ir::condcodes::IntCC::Equal,
                    pre_present,
                    0,
                );
                for (variant_choice, variant) in variants.iter().enumerate() {
                    let variant_index = layout
                        .variants
                        .iter()
                        .position(|candidate| candidate.declaration == variant.declaration)
                        .ok_or(CompileError::MalformedIr)?;
                    let selected = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::Equal,
                        choice,
                        i64::try_from(variant_choice + 1).map_err(|_| CompileError::MalformedIr)?,
                    );
                    let selected = builder.ins().band(selected, absent);
                    let present = builder.ins().iconst(types::I64, 1);
                    write_bits_if(
                        &mut builder,
                        *out,
                        layout.presence_bit,
                        1,
                        present,
                        selected,
                    )?;
                    let variant_value = builder.ins().iconst(
                        types::I64,
                        i64::try_from(variant_index).map_err(|_| CompileError::MalformedIr)?,
                    );
                    write_bits_if(
                        &mut builder,
                        *out,
                        layout.variant_bit,
                        usize::from(layout.variant_width),
                        variant_value,
                        selected,
                    )?;
                    for field in &variant.fields {
                        let value = load_local(&mut builder, *locals, field.value_slot)?;
                        lower_field_write(
                            &mut builder,
                            *out,
                            layout,
                            variant_index,
                            field.field,
                            value,
                            selected,
                        )?;
                    }
                }
            }
            NativeFrameAction::WriteField {
                object,
                field,
                value_slot,
            } => {
                let selected = frame_object_value(&mut builder, object, locals, receiver)?;
                let value = load_local(&mut builder, *locals, *value_slot)?;
                for (object_index, layout) in ir.layout.objects.iter().enumerate() {
                    let fixed = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::Equal,
                        selected,
                        i64::try_from(object_index).map_err(|_| CompileError::MalformedIr)?,
                    );
                    let presence = read_bits(&mut builder, *pre, layout.presence_bit, 1)?;
                    let present = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::NotEqual,
                        presence,
                        0,
                    );
                    let fixed = builder.ins().band(fixed, present);
                    for (variant_index, variant) in layout.variants.iter().enumerate() {
                        let tag = read_bits(
                            &mut builder,
                            *pre,
                            layout.variant_bit,
                            usize::from(layout.variant_width),
                        )?;
                        let active = builder.ins().icmp_imm(
                            cranelift_codegen::ir::condcodes::IntCC::Equal,
                            tag,
                            i64::try_from(variant_index).map_err(|_| CompileError::MalformedIr)?,
                        );
                        let active = builder.ins().band(active, fixed);
                        lower_field_write(
                            &mut builder,
                            *out,
                            layout,
                            variant_index,
                            *field,
                            value,
                            active,
                        )?;
                    }
                }
            }
            NativeFrameAction::SetVariant { object, variant } => {
                let selected = frame_object_value(&mut builder, object, locals, receiver)?;
                for (object_index, layout) in ir.layout.objects.iter().enumerate() {
                    if usize::try_from(*variant)
                        .ok()
                        .is_none_or(|index| index >= layout.variants.len())
                    {
                        return Err(CompileError::MalformedIr);
                    }
                    let same = builder.ins().icmp_imm(
                        cranelift_codegen::ir::condcodes::IntCC::Equal,
                        selected,
                        i64::try_from(object_index).map_err(|_| CompileError::MalformedIr)?,
                    );
                    let variant_value = builder.ins().iconst(types::I64, i64::from(*variant));
                    write_bits_if(
                        &mut builder,
                        *out,
                        layout.variant_bit,
                        usize::from(layout.variant_width),
                        variant_value,
                        same,
                    )?;
                }
            }
        }
    }
    let accepted = builder.ins().iconst(types::I64, 1);
    builder.ins().return_(&[accepted]);
    builder.seal_all_blocks();
    builder.finalize(module.target_config());
    define_metered(module, id, &mut context, meter)
}

fn load_local(
    builder: &mut FunctionBuilder<'_>,
    locals: Value,
    slot: u32,
) -> Result<Value, CompileError> {
    let offset = i32::try_from(u64::from(slot) * 16).map_err(|_| CompileError::MalformedIr)?;
    Ok(builder
        .ins()
        .load(types::I128, MemFlagsData::new(), locals, offset))
}

fn load_word_local(
    builder: &mut FunctionBuilder<'_>,
    locals: Value,
    slot: u32,
) -> Result<Value, CompileError> {
    let value = load_local(builder, locals, slot)?;
    Ok(builder.ins().ireduce(types::I64, value))
}

fn frame_object_value(
    builder: &mut FunctionBuilder<'_>,
    object: &NativeFrameObject,
    locals: &Value,
    receiver: &Value,
) -> Result<Value, CompileError> {
    Ok(match object {
        NativeFrameObject::Fixed(index) => builder.ins().iconst(types::I64, i64::from(*index)),
        NativeFrameObject::Receiver(0) => *receiver,
        NativeFrameObject::Receiver(_) => return Err(CompileError::MalformedIr),
        NativeFrameObject::Parameter(index) => load_word_local(builder, *locals, *index)?,
    })
}

fn lower_field_write(
    builder: &mut FunctionBuilder<'_>,
    output: Value,
    object: &fsl_eval::simulation::NativeObjectLayout,
    variant_index: usize,
    field_index: u32,
    value: Value,
    guard: Value,
) -> Result<(), CompileError> {
    let variant = object
        .variants
        .get(variant_index)
        .ok_or(CompileError::MalformedIr)?;
    let Some(field) = variant
        .fields
        .iter()
        .find(|field| field.index == field_index)
    else {
        return Ok(());
    };
    let options = field_option_depth(field);
    let outer_optional = usize::from(field.optional);
    let mut rank = value;
    let zero = wide_constant(builder, 0);
    let mut ancestor_present = builder.ins().iconst(types::I8, 1);
    let mut nested_offset = field.bit_offset;
    if field.optional {
        let present = builder.ins().icmp(IntCC::NotEqual, rank, zero);
        let tag = builder.ins().uextend(types::I64, present);
        write_bits_if(builder, output, nested_offset, 1, tag, guard)?;
        let one = wide_constant(builder, 1);
        let present_rank = builder.ins().isub(rank, one);
        rank = builder.ins().select(present, present_rank, zero);
        ancestor_present = present;
        nested_offset = nested_offset
            .checked_add(1)
            .ok_or(CompileError::MalformedIr)?;
    }
    for layer in 0..options {
        let is_none = builder
            .ins()
            .icmp_imm_u(IntCC::Equal, rank, OPTION_NONE_TAG as i64);
        let is_some = builder.ins().icmp_imm_u(
            IntCC::UnsignedGreaterThanOrEqual,
            rank,
            OPTION_SOME_TAG as i64,
        );
        let active = is_some;
        let ancestor_is_active = builder.ins().icmp_imm(IntCC::NotEqual, ancestor_present, 0);
        let none = builder.ins().iconst(types::I64, OPTION_NONE_TAG as i64);
        let some = builder.ins().iconst(types::I64, OPTION_SOME_TAG as i64);
        let null = builder.ins().iconst(types::I64, OPTION_NULL_TAG as i64);
        let selected = builder.ins().select(is_none, none, null);
        let selected = builder.ins().select(is_some, some, selected);
        let tag = builder.ins().select(ancestor_is_active, selected, null);
        let tag_offset = nested_offset
            .checked_add(layer.checked_mul(2).ok_or(CompileError::MalformedIr)?)
            .ok_or(CompileError::MalformedIr)?;
        write_bits_if(builder, output, tag_offset, 2, tag, guard)?;
        let two = wide_constant(builder, u128::from(OPTION_SOME_TAG));
        let payload = builder.ins().isub(rank, two);
        rank = builder.ins().select(active, payload, zero);
        ancestor_present = builder.ins().band(ancestor_present, active);
    }
    let payload = builder.ins().ireduce(types::I64, rank);
    write_bits_if(
        builder,
        output,
        nested_offset
            .checked_add(options.checked_mul(2).ok_or(CompileError::MalformedIr)?)
            .ok_or(CompileError::MalformedIr)?,
        usize::from(field.bit_width)
            .checked_sub(outer_optional + options * 2)
            .ok_or(CompileError::MalformedIr)?,
        payload,
        guard,
    )
}

fn field_option_depth(field: &fsl_eval::simulation::NativeFieldLayout) -> usize {
    // The field-presence bit is encoded separately from the Option value.
    // This depth counts only Option tags inside the declared value domain.
    let mut depth = 0;
    let mut domain = &field.domain;
    while let NativeValueDomain::Optional { inner, .. } = domain {
        depth += 1;
        domain = inner;
    }
    depth
}

fn write_bits_if(
    builder: &mut FunctionBuilder<'_>,
    output: Value,
    bit_offset: usize,
    width: usize,
    value: Value,
    guard: Value,
) -> Result<(), CompileError> {
    if width > 64 {
        return Err(CompileError::MalformedIr);
    }
    for bit in 0..width {
        let absolute = bit_offset
            .checked_add(bit)
            .ok_or(CompileError::MalformedIr)?;
        let byte_offset = i32::try_from(absolute / 8).map_err(|_| CompileError::MalformedIr)?;
        let bit_shift = (absolute % 8) as i64;
        let address = builder.ins().iadd_imm(output, i64::from(byte_offset));
        let old = builder
            .ins()
            .load(types::I8, MemFlagsData::new(), address, 0);
        let old_wide = builder.ins().uextend(types::I64, old);
        let mask = 1_u64 << (absolute % 8);
        let keep = builder.ins().band_imm(old_wide, !(mask as i64));
        let source = builder.ins().ushr_imm(value, bit as i64);
        let source = builder.ins().band_imm(source, 1);
        let source = builder.ins().ishl_imm(source, bit_shift);
        let changed = builder.ins().bor(keep, source);
        let result = builder.ins().select(guard, changed, old_wide);
        let result = builder.ins().ireduce(types::I8, result);
        builder.ins().store(MemFlagsData::new(), result, address, 0);
    }
    Ok(())
}

fn emit_clause(
    module: &mut JITModule,
    id: FuncId,
    signature: &cranelift_codegen::ir::Signature,
    job: &ClauseJob<'_>,
    ir: &NativeModelIr,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<(), CompileError> {
    meter
        .visit()
        .map_err(|NativeKernelPreparationStopped| CompileError::PreparationStopped)?;
    let mut context = module.make_context();
    context.func.signature.clone_from(signature);
    let mut builder_context = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
    builder
        .func
        .dfg
        .mem_flags
        .insert_unchecked(MemFlagsData::new());
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    let params = builder.block_params(entry).to_vec();
    let [pre, post, locals, receiver, result] = params.as_slice() else {
        return Err(CompileError::Abi);
    };
    let clause = job.clause;
    let mut pre_values = Vec::with_capacity(clause.nodes.len());
    let mut lowered = Vec::new();
    for node in &clause.nodes {
        meter
            .visit()
            .map_err(|_| CompileError::PreparationStopped)?;
        let pre_value = lower_expression(
            &mut builder,
            &node.expression,
            &node.domain,
            &pre_values,
            &pre_values,
            pre,
            post,
            locals,
            receiver,
            clause,
            ir,
            true,
        )?;
        pre_values.push(pre_value);
        if job.pre_only {
            continue;
        }
        let value = lower_expression(
            &mut builder,
            &node.expression,
            &node.domain,
            &lowered,
            &pre_values,
            pre,
            post,
            locals,
            receiver,
            clause,
            ir,
            false,
        )?;
        lowered.push(value);
    }
    let values = if job.pre_only { &pre_values } else { &lowered };
    for (index, root) in job.roots.iter().copied().enumerate() {
        let value = *values.get(root).ok_or(CompileError::MalformedIr)?;
        let offset = index
            .checked_mul(16)
            .and_then(|bytes| i32::try_from(bytes).ok())
            .ok_or(CompileError::MalformedIr)?;
        builder
            .ins()
            .store(MemFlagsData::new(), value, *result, offset);
    }
    builder.ins().return_(&[]);
    builder.seal_all_blocks();
    builder.finalize(module.target_config());
    define_metered(module, id, &mut context, meter)
}

fn define_metered(
    module: &mut JITModule,
    id: FuncId,
    context: &mut cranelift_codegen::Context,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<(), CompileError> {
    context
        .compile(module.isa(), &mut ControlPlane::default())
        .map_err(|_| CompileError::Define)?;
    let compiled = context.compiled_code().ok_or(CompileError::Define)?;
    let code = compiled.code_buffer();
    let bytes = u64::try_from(code.len()).map_err(|_| CompileError::MalformedIr)?;
    meter
        .retain_code(bytes)
        .map_err(|NativeKernelPreparationStopped| CompileError::PreparationStopped)?;
    let relocations = compiled
        .buffer
        .relocs()
        .iter()
        .map(|relocation| ModuleReloc::from_mach_reloc(relocation, &context.func, id))
        .collect::<Vec<_>>();
    module
        .define_function_bytes(
            id,
            u64::from(compiled.buffer.min_alignment),
            code,
            &relocations,
        )
        .map_err(|_| CompileError::Define)
}

#[allow(clippy::too_many_arguments)]
fn lower_expression(
    builder: &mut FunctionBuilder<'_>,
    expression: &NativeExpression,
    domain: &NativeValueDomain,
    prior: &[Value],
    pre_prior: &[Value],
    pre: &Value,
    post: &Value,
    locals: &Value,
    receiver: &Value,
    clause: &NativeClause,
    ir: &NativeModelIr,
    force_pre: bool,
) -> Result<Value, CompileError> {
    let prior_value = |index: usize| prior.get(index).copied().ok_or(CompileError::MalformedIr);
    Ok(match expression {
        NativeExpression::Literal(literal) => literal_value(builder, literal, domain, ir)?,
        NativeExpression::Present(value) => {
            let value = prior_value(*value)?;
            let some = wide_constant(builder, u128::from(OPTION_SOME_TAG));
            let present = builder.ins().icmp(
                cranelift_codegen::ir::condcodes::IntCC::UnsignedGreaterThanOrEqual,
                value,
                some,
            );
            builder.ins().uextend(types::I128, present)
        }
        NativeExpression::Unwrap(_) => return Err(CompileError::MalformedIr),
        NativeExpression::Pre(value) => pre_prior
            .get(*value)
            .copied()
            .ok_or(CompileError::MalformedIr)?,
        NativeExpression::IntegerIdentity(value) => prior_value(*value)?,
        NativeExpression::IntegerAdd(a, b) => {
            builder.ins().iadd(prior_value(*a)?, prior_value(*b)?)
        }
        NativeExpression::IntegerSubtract(a, b, span) => {
            let span = wide_constant(builder, u128::from(*span));
            let reversed = builder.ins().isub(span, prior_value(*b)?);
            builder.ins().iadd(prior_value(*a)?, reversed)
        }
        NativeExpression::IntegerMultiply(a, b) => {
            // The checked image proves all four endpoint products fit i64.
            // Recover each signed operand, then rebase the product into its
            // unsigned rank. The rank itself can use all 64 bits.
            let lower = |domain: &NativeValueDomain| -> Result<i64, CompileError> {
                let NativeValueDomain::Integer { lower, .. } = domain else {
                    return Err(CompileError::MalformedIr);
                };
                lower.parse().map_err(|_| CompileError::MalformedIr)
            };
            let mut operand = |index: usize| -> Result<Value, CompileError> {
                let node = clause.nodes.get(index).ok_or(CompileError::MalformedIr)?;
                let rank = builder.ins().ireduce(types::I64, prior_value(index)?);
                Ok(builder.ins().iadd_imm(rank, lower(&node.domain)?))
            };
            let left = operand(*a)?;
            let right = operand(*b)?;
            let product = builder.ins().imul(left, right);
            let base = builder.ins().iconst(types::I64, lower(domain)?);
            let rank = builder.ins().isub(product, base);
            builder.ins().uextend(types::I128, rank)
        }
        NativeExpression::IntegerQuotient(a, divisor, origin) => {
            if *divisor == 0 {
                return Err(CompileError::MalformedIr);
            }
            let rank = builder.ins().ireduce(types::I64, prior_value(*a)?);
            let value = builder.ins().iadd_imm(rank, *origin as i64);
            let modulus = builder.ins().iconst(types::I64, *divisor as i64);
            let quotient = builder.ins().udiv(value, modulus);
            let base = builder
                .ins()
                .iconst(types::I64, (*origin / *divisor) as i64);
            let result = builder.ins().isub(quotient, base);
            builder.ins().uextend(types::I128, result)
        }
        NativeExpression::IntegerModulo(a, divisor, origin) => {
            if *divisor == 0 {
                return Err(CompileError::MalformedIr);
            }
            let rank = builder.ins().ireduce(types::I64, prior_value(*a)?);
            let value = builder.ins().iadd_imm(rank, *origin as i64);
            let modulus = builder.ins().iconst(types::I64, *divisor as i64);
            let result = builder.ins().urem(value, modulus);
            builder.ins().uextend(types::I128, result)
        }
        NativeExpression::Some(value) => {
            let value = prior_value(*value)?;
            let some = wide_constant(builder, u128::from(OPTION_SOME_TAG));
            builder.ins().iadd(value, some)
        }
        NativeExpression::Local(slot) => load_local(builder, *locals, *slot)?,
        NativeExpression::Coerce {
            value,
            lower,
            upper,
        } => {
            let NativeValueDomain::Integer {
                lower: source_lower,
                upper: source_upper,
                ..
            } = &clause
                .nodes
                .get(*value)
                .ok_or(CompileError::MalformedIr)?
                .domain
            else {
                return Err(CompileError::MalformedIr);
            };
            let NativeValueDomain::Integer {
                lower: target_lower,
                upper: target_upper,
                ..
            } = domain
            else {
                return Err(CompileError::MalformedIr);
            };
            if decimal_cmp(lower, upper)
                .ok_or(CompileError::MalformedIr)?
                .is_gt()
                || decimal_cmp(source_lower, lower)
                    .ok_or(CompileError::MalformedIr)?
                    .is_lt()
                || decimal_cmp(source_upper, upper)
                    .ok_or(CompileError::MalformedIr)?
                    .is_gt()
                || decimal_cmp(lower, target_lower)
                    .ok_or(CompileError::MalformedIr)?
                    .is_lt()
                || decimal_cmp(upper, target_upper)
                    .ok_or(CompileError::MalformedIr)?
                    .is_gt()
            {
                return Err(CompileError::MalformedIr);
            }
            let value = prior_value(*value)?;
            if decimal_cmp(source_lower, target_lower)
                .ok_or(CompileError::MalformedIr)?
                .is_ge()
            {
                let offset = decimal_distance(source_lower, target_lower)
                    .ok_or(CompileError::MalformedIr)?;
                let offset = wide_constant(builder, u128::from(offset));
                builder.ins().iadd(value, offset)
            } else {
                let offset = decimal_distance(target_lower, source_lower)
                    .ok_or(CompileError::MalformedIr)?;
                let offset = wide_constant(builder, u128::from(offset));
                builder.ins().isub(value, offset)
            }
        }
        NativeExpression::Field {
            object,
            field,
            observation,
        } => {
            let state = if force_pre {
                *pre
            } else {
                match observation {
                    NativeObservation::Current | NativeObservation::Post => *post,
                    NativeObservation::Pre => *pre,
                }
            };
            let reference = object.filter(|index| {
                let Some(NativeExpression::Local(slot)) =
                    clause.nodes.get(*index).map(|node| &node.expression)
                else {
                    return true;
                };
                !clause.parameters.iter().any(|parameter| {
                    parameter.slot == *slot && parameter.name.as_deref() == Some("self")
                })
            });
            let (selected, selected_domain) = match reference {
                Some(index) => {
                    let value = prior_value(index)?;
                    let node = clause.nodes.get(index).ok_or(CompileError::MalformedIr)?;
                    (builder.ins().ireduce(types::I64, value), Some(&node.domain))
                }
                None => (*receiver, None),
            };
            lower_field(builder, state, selected, selected_domain, *field, ir)?
        }
        NativeExpression::Not(value) => {
            let value = prior_value(*value)?;
            let truth =
                builder
                    .ins()
                    .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::Equal, value, 0);
            builder.ins().uextend(types::I128, truth)
        }
        NativeExpression::And(left, right) => {
            let left = prior_value(*left)?;
            let right = prior_value(*right)?;
            let left =
                builder
                    .ins()
                    .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::NotEqual, left, 0);
            let right =
                builder
                    .ins()
                    .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::NotEqual, right, 0);
            let both = builder.ins().band(left, right);
            builder.ins().uextend(types::I128, both)
        }
        NativeExpression::Or(left, right) | NativeExpression::Implies(left, right) => {
            let left = prior_value(*left)?;
            let right = prior_value(*right)?;
            let left_condition = if matches!(expression, NativeExpression::Implies(..)) {
                IntCC::Equal
            } else {
                IntCC::NotEqual
            };
            let left = builder.ins().icmp_imm(left_condition, left, 0);
            let right =
                builder
                    .ins()
                    .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::NotEqual, right, 0);
            let either = builder.ins().bor(left, right);
            builder.ins().uextend(types::I128, either)
        }
        NativeExpression::IeeeEqual(left, right) => {
            let left = prior_value(*left)?;
            let right = prior_value(*right)?;
            let equal = lower_ieee_equal(builder, left, right);
            builder.ins().uextend(types::I128, equal)
        }
        NativeExpression::Equal(left, right)
        | NativeExpression::NotEqual(left, right)
        | NativeExpression::Less(left, right)
        | NativeExpression::LessEqual(left, right)
        | NativeExpression::Greater(left, right)
        | NativeExpression::GreaterEqual(left, right) => {
            let condition = match expression {
                NativeExpression::Equal(..) => IntCC::Equal,
                NativeExpression::NotEqual(..) => IntCC::NotEqual,
                NativeExpression::Less(..) => IntCC::UnsignedLessThan,
                NativeExpression::LessEqual(..) => IntCC::UnsignedLessThanOrEqual,
                NativeExpression::Greater(..) => IntCC::UnsignedGreaterThan,
                NativeExpression::GreaterEqual(..) => IntCC::UnsignedGreaterThanOrEqual,
                _ => return Err(CompileError::MalformedIr),
            };
            let left_domain = &clause
                .nodes
                .get(*left)
                .ok_or(CompileError::MalformedIr)?
                .domain;
            let right_domain = &clause
                .nodes
                .get(*right)
                .ok_or(CompileError::MalformedIr)?
                .domain;
            compare_domains(
                builder,
                prior_value(*left)?,
                prior_value(*right)?,
                left_domain,
                right_domain,
                condition,
            )?
        }
    })
}

fn compare_domains(
    builder: &mut FunctionBuilder<'_>,
    mut left: Value,
    mut right: Value,
    left_domain: &NativeValueDomain,
    right_domain: &NativeValueDomain,
    condition: IntCC,
) -> Result<Value, CompileError> {
    use std::cmp::Ordering;
    if let (
        NativeValueDomain::Integer {
            lower: left_lower, ..
        },
        NativeValueDomain::Integer {
            lower: right_lower, ..
        },
    ) = (left_domain, right_domain)
    {
        let order = decimal_cmp(left_lower, right_lower).ok_or(CompileError::MalformedIr)?;
        if order != Ordering::Equal {
            let distance = if order.is_lt() {
                decimal_distance(right_lower, left_lower)
            } else {
                decimal_distance(left_lower, right_lower)
            };
            let Some(distance) = distance else {
                let truth = match condition {
                    IntCC::NotEqual => true,
                    IntCC::UnsignedLessThan | IntCC::UnsignedLessThanOrEqual => order.is_lt(),
                    IntCC::UnsignedGreaterThan | IntCC::UnsignedGreaterThanOrEqual => order.is_gt(),
                    _ => false,
                };
                return Ok(wide_constant(builder, u128::from(truth)));
            };
            let offset = wide_constant(builder, u128::from(distance));
            if order.is_lt() {
                right = builder.ins().iadd(right, offset);
            } else {
                left = builder.ins().iadd(left, offset);
            }
        }
    }
    let comparison = builder.ins().icmp(condition, left, right);
    Ok(builder.ins().uextend(types::I128, comparison))
}

fn lower_ieee_equal(builder: &mut FunctionBuilder<'_>, left: Value, right: Value) -> Value {
    let left = builder.ins().ireduce(types::I64, left);
    let right = builder.ins().ireduce(types::I64, right);
    let left = builder.ins().bitcast(types::F64, MemFlagsData::new(), left);
    let right = builder
        .ins()
        .bitcast(types::F64, MemFlagsData::new(), right);
    builder.ins().fcmp(FloatCC::Equal, left, right)
}

fn wide_constant(builder: &mut FunctionBuilder<'_>, value: u128) -> Value {
    let low = builder.ins().iconst(types::I64, value as i64);
    let high = builder.ins().iconst(types::I64, (value >> 64) as i64);
    builder.ins().iconcat(low, high)
}

const OPTION_NULL_TAG: u64 = 0;
const OPTION_NONE_TAG: u64 = 1;
const OPTION_SOME_TAG: u64 = 2;

fn option_payload_rank(payload: Option<u128>) -> Result<u128, CompileError> {
    match payload {
        None => Ok(OPTION_NONE_TAG as u128),
        Some(rank) => rank
            .checked_add(OPTION_SOME_TAG as u128)
            .ok_or(CompileError::MalformedIr),
    }
}

fn literal_value(
    builder: &mut FunctionBuilder<'_>,
    literal: &fsl_eval::simulation::NativeLiteral,
    domain: &NativeValueDomain,
    ir: &NativeModelIr,
) -> Result<Value, CompileError> {
    let value = literal_ordinal(literal, domain, ir)?;
    Ok(wide_constant(builder, value))
}

fn literal_ordinal(
    literal: &fsl_eval::simulation::NativeLiteral,
    domain: &NativeValueDomain,
    ir: &NativeModelIr,
) -> Result<u128, CompileError> {
    use fsl_eval::simulation::NativeLiteral as L;
    Ok(match (literal, domain) {
        (L::Boolean(value), NativeValueDomain::Boolean) => u128::from(*value),
        (L::Binary64(bits), NativeValueDomain::Binary64) => u128::from(*bits),
        (L::Integer(value), NativeValueDomain::Integer { .. }) => u128::from(*value),
        (L::EnumMember(value), NativeValueDomain::Enumeration { variants, .. })
            if (*value as usize) < variants.len() =>
        {
            u128::from(*value)
        }
        (L::ObjectIdentity(value), NativeValueDomain::Reference { identities, .. }) => {
            let reference = ir
                .layout
                .references
                .get(*value as usize)
                .ok_or(CompileError::MalformedIr)?;
            let rank = identities
                .iter()
                .position(|candidate| candidate == reference)
                .ok_or(CompileError::MalformedIr)?;
            rank as u128
        }
        (L::Null, NativeValueDomain::Optional { .. }) => OPTION_NULL_TAG as u128,
        (L::None, NativeValueDomain::Optional { .. }) => option_payload_rank(None)?,
        (L::Some(value), NativeValueDomain::Optional { inner, .. }) => {
            option_payload_rank(Some(literal_ordinal(value, inner, ir)?))?
        }
        _ => return Err(CompileError::MalformedIr),
    })
}

/// Compare two canonical decimal integer strings without materializing a
/// host-sized integer; accepted intervals may be much wider than `i128`.
pub(super) fn decimal_cmp(left: &str, right: &str) -> Option<std::cmp::Ordering> {
    let (left_negative, left_digits) = decimal_parts(left)?;
    let (right_negative, right_digits) = decimal_parts(right)?;
    Some(match (left_negative, right_negative) {
        (true, false) => std::cmp::Ordering::Less,
        (false, true) => std::cmp::Ordering::Greater,
        (false, false) => compare_magnitude(&left_digits, &right_digits),
        (true, true) => compare_magnitude(&right_digits, &left_digits),
    })
}

/// Return `high - low` when the result is nonnegative and fits the packed
/// scalar ordinal ABI.
pub(super) fn decimal_distance(high: &str, low: &str) -> Option<u64> {
    let (high_negative, high_digits) = decimal_parts(high)?;
    let (low_negative, low_digits) = decimal_parts(low)?;
    let high_parts = (high_negative, high_digits);
    let low_parts = (low_negative, low_digits);
    if decimal_cmp(high, low)?.is_lt() {
        return None;
    }
    let magnitude = match (high_parts.0, low_parts.0) {
        (false, false) => subtract_magnitude(&high_parts.1, &low_parts.1),
        (true, true) => subtract_magnitude(&low_parts.1, &high_parts.1),
        (false, true) => add_magnitude(&high_parts.1, &low_parts.1),
        (true, false) => return None,
    }?;
    magnitude.into_iter().try_fold(0_u64, |value, digit| {
        value.checked_mul(10)?.checked_add(u64::from(digit))
    })
}

pub(super) fn decimal_at_offset(lower: &str, offset: u64) -> Option<String> {
    let (negative, lower) = decimal_parts(lower)?;
    let (_, offset) = decimal_parts(&offset.to_string())?;
    let (negative, digits) = if negative {
        if compare_magnitude(&lower, &offset).is_gt() {
            (true, subtract_magnitude(&lower, &offset)?)
        } else {
            (false, subtract_magnitude(&offset, &lower)?)
        }
    } else {
        (false, add_magnitude(&lower, &offset)?)
    };
    let mut exact = String::with_capacity(digits.len() + usize::from(negative));
    if negative {
        exact.push('-');
    }
    let first = digits
        .iter()
        .position(|digit| *digit != 0)
        .unwrap_or(digits.len() - 1);
    exact.extend(
        digits[first..]
            .iter()
            .map(|digit| char::from(b'0' + *digit)),
    );
    Some(exact)
}

fn decimal_parts(value: &str) -> Option<(bool, Vec<u8>)> {
    let (negative, digits) = value
        .strip_prefix('-')
        .map_or((false, value), |digits| (true, digits));
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() {
        return Some((false, vec![0]));
    }
    Some((negative, digits.bytes().map(|byte| byte - b'0').collect()))
}

fn compare_magnitude(left: &[u8], right: &[u8]) -> std::cmp::Ordering {
    left.len().cmp(&right.len()).then_with(|| left.cmp(right))
}

fn subtract_magnitude(high: &[u8], low: &[u8]) -> Option<Vec<u8>> {
    if compare_magnitude(high, low).is_lt() {
        return None;
    }
    let mut output = vec![0; high.len()];
    let mut borrow = 0_i16;
    for offset in 0..high.len() {
        let hi = i16::from(*high.get(high.len() - 1 - offset)?);
        let lo = low
            .get(low.len().wrapping_sub(offset + 1))
            .copied()
            .map_or(0, i16::from);
        let mut digit = hi - lo - borrow;
        borrow = i16::from(digit < 0);
        if digit < 0 {
            digit += 10;
        }
        output[high.len() - 1 - offset] = u8::try_from(digit).ok()?;
    }
    (borrow == 0).then_some(output)
}

fn add_magnitude(left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
    let mut output = Vec::with_capacity(left.len().max(right.len()).checked_add(1)?);
    let mut carry = 0_u16;
    let width = left.len().max(right.len());
    for offset in 0..width {
        let a = left
            .get(left.len().wrapping_sub(offset + 1))
            .copied()
            .map_or(0, u16::from);
        let b = right
            .get(right.len().wrapping_sub(offset + 1))
            .copied()
            .map_or(0, u16::from);
        let sum = a + b + carry;
        output.push(u8::try_from(sum % 10).ok()?);
        carry = sum / 10;
    }
    if carry != 0 {
        output.push(u8::try_from(carry).ok()?);
    }
    output.reverse();
    Some(output)
}

fn lower_field(
    builder: &mut FunctionBuilder<'_>,
    state: Value,
    selected: Value,
    selected_domain: Option<&NativeValueDomain>,
    field_index: u32,
    ir: &NativeModelIr,
) -> Result<Value, CompileError> {
    let ranks = match selected_domain {
        Some(NativeValueDomain::Reference { identities, .. }) => Some(
            identities
                .iter()
                .enumerate()
                .map(|(rank, reference)| {
                    let reference = &reference.reference;
                    (
                        (
                            reference.universe(),
                            reference.object_type(),
                            reference.object().as_str().as_bytes(),
                        ),
                        rank,
                    )
                })
                .collect::<BTreeMap<_, _>>(),
        ),
        None => None,
        _ => return Err(CompileError::MalformedIr),
    };
    let mut slots = ir.layout.objects.iter().enumerate().collect::<Vec<_>>();
    // Each matching live slot overrides the later slots in canonical order.
    // An absent earlier slot never suppresses a live reference in another
    // population. For self, the receiver is already the exact physical slot.
    slots.sort_by(|(_, left), (_, right)| right.identity.cmp(&left.identity));
    let mut output = wide_constant(builder, 0);
    for (slot, object) in slots {
        let presence = read_bits(builder, state, object.presence_bit, 1)?;
        let present = builder.ins().icmp_imm_u(IntCC::NotEqual, presence, 0);
        let tag = read_bits(
            builder,
            state,
            object.variant_bit,
            usize::from(object.variant_width),
        )?;
        for (variant_index, variant) in object.variants.iter().enumerate() {
            let Some(field) = variant
                .fields
                .iter()
                .find(|field| field.index == field_index)
            else {
                continue;
            };
            let rank = if let Some(ranks) = &ranks {
                let (Some(universe), Some(effective)) =
                    (&object.identity.universe, &variant.effective)
                else {
                    continue;
                };
                let Some(rank) = ranks.get(&(universe, effective, object.identity.key.as_slice()))
                else {
                    continue;
                };
                *rank
            } else {
                slot
            };
            let same = builder.ins().icmp_imm_u(
                IntCC::Equal,
                selected,
                i64::try_from(rank).map_err(|_| CompileError::MalformedIr)?,
            );
            let active_variant = builder.ins().icmp_imm_u(
                IntCC::Equal,
                tag,
                i64::try_from(variant_index).map_err(|_| CompileError::MalformedIr)?,
            );
            let active = builder.ins().band(present, active_variant);
            let active = builder.ins().band(active, same);
            let options = field_option_depth(field);
            let outer_optional = usize::from(field.optional);
            let nested_bits = options.checked_mul(2).ok_or(CompileError::MalformedIr)?;
            let start = field
                .bit_offset
                .checked_add(outer_optional)
                .and_then(|offset| offset.checked_add(nested_bits))
                .ok_or(CompileError::MalformedIr)?;
            let width = usize::from(field.bit_width)
                .checked_sub(outer_optional + nested_bits)
                .ok_or(CompileError::MalformedIr)?;
            let raw = read_bits(builder, state, start, width)?;
            let mut encoded = builder.ins().uextend(types::I128, raw);
            let zero = wide_constant(builder, 0);
            let one = wide_constant(builder, 1);
            let invalid = wide_constant(builder, i128::MAX as u128);
            for layer in (0..options).rev() {
                let tag_offset = field
                    .bit_offset
                    .checked_add(outer_optional)
                    .and_then(|offset| offset.checked_add(layer.checked_mul(2)?))
                    .ok_or(CompileError::MalformedIr)?;
                let tag = read_bits(builder, state, tag_offset, 2)?;
                let is_null = builder
                    .ins()
                    .icmp_imm_u(IntCC::Equal, tag, OPTION_NULL_TAG as i64);
                let is_none = builder
                    .ins()
                    .icmp_imm_u(IntCC::Equal, tag, OPTION_NONE_TAG as i64);
                let is_some = builder
                    .ins()
                    .icmp_imm_u(IntCC::Equal, tag, OPTION_SOME_TAG as i64);
                let two = wide_constant(builder, u128::from(OPTION_SOME_TAG));
                let payload = builder.ins().iadd(encoded, two);
                let some_or_invalid = builder.ins().select(is_some, payload, invalid);
                let none_or_more = builder.ins().select(is_none, one, some_or_invalid);
                encoded = builder.ins().select(is_null, zero, none_or_more);
            }
            if field.optional {
                let tag = read_bits(builder, state, field.bit_offset, 1)?;
                let present = builder.ins().icmp_imm_u(IntCC::NotEqual, tag, 0);
                let payload = builder.ins().iadd(encoded, one);
                encoded = builder.ins().select(present, payload, zero);
            }
            output = builder.ins().select(active, encoded, output);
        }
    }
    Ok(output)
}

fn read_bits(
    builder: &mut FunctionBuilder<'_>,
    state: Value,
    bit_offset: usize,
    width: usize,
) -> Result<Value, CompileError> {
    if width > 64 {
        return Err(CompileError::MalformedIr);
    }
    let mut result = builder.ins().iconst(types::I64, 0);
    for bit in 0..width {
        let absolute = bit_offset
            .checked_add(bit)
            .ok_or(CompileError::MalformedIr)?;
        let byte = i32::try_from(absolute / 8).map_err(|_| CompileError::MalformedIr)?;
        let shift = absolute % 8;
        let address = builder.ins().iadd_imm(state, i64::from(byte));
        let byte_value = builder
            .ins()
            .load(types::I8, MemFlagsData::new(), address, 0);
        let shifted = builder.ins().ushr_imm(byte_value, shift as i64);
        let mask = builder.ins().band_imm(shifted, 1);
        let widened = builder.ins().uextend(types::I64, mask);
        let positioned = builder.ins().ishl_imm(widened, bit as i64);
        result = builder.ins().bor(result, positioned);
    }
    Ok(result)
}

#[cfg(test)]
mod option_tag_tests {
    use super::{CompiledFrames, OPTION_NONE_TAG, OPTION_NULL_TAG, OPTION_SOME_TAG};
    use filament_exact::{Bounds, Cancel, NodeKey, PathSegment, StorageBudget, StorageClass};
    use fsl_eval::simulation::{
        NativeClause, NativeExpression, NativeExpressionNode, NativeFieldLayout, NativeFrameAction,
        NativeFrameObject, NativeInitialStates, NativeKernelPreparationMeter,
        NativeKernelPreparationStopped, NativeLiteral, NativeModelIr, NativeObjectIdentity,
        NativeObjectLayout, NativeObservation, NativeOperation, NativeSourceLocus,
        NativeStateLayout, NativeValueDomain, NativeVariantLayout,
    };
    use fsl_foundation::setting::default_value_limits;

    #[derive(Default)]
    struct Meter;

    impl NativeKernelPreparationMeter for Meter {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            Ok(())
        }

        fn retain_code(&mut self, _bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            Ok(())
        }
    }

    fn declaration(node: &str) -> filament_checked::key::DeclarationKey {
        filament_checked::key::DeclarationKey {
            package: "test/native-option-tags".to_owned(),
            node: format!("ix://test/native-option-tags/{node}"),
        }
    }

    fn node_key(node: &str) -> NodeKey {
        let bounds = Bounds::new(default_value_limits(), Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 16);
        NodeKey::construct(
            "test/native-option-tags".to_owned(),
            vec![PathSegment::Text(node.to_owned())],
            0,
            &bounds,
            &storage,
        )
        .expect("test node key is admitted")
    }

    fn option_frame(field_optional: bool) -> (NativeModelIr, CompiledFrames) {
        let object = declaration("Object");
        let operation = declaration("Object/write");
        let field = NativeFieldLayout {
            index: 0,
            owner: None,
            declaration: declaration("Object/value"),
            name: "value".to_owned(),
            domain: NativeValueDomain::Optional {
                inner: Box::new(NativeValueDomain::Boolean),
                depth: 1,
            },
            optional: field_optional,
            bit_offset: 2,
            bit_width: if field_optional { 4 } else { 3 },
        };
        let ir = NativeModelIr {
            layout: NativeStateLayout {
                objects: vec![NativeObjectLayout {
                    identity: NativeObjectIdentity {
                        population: declaration("Population"),
                        key: b"member".to_vec(),
                        universe: None,
                    },
                    variants: vec![NativeVariantLayout {
                        declaration: object.clone(),
                        effective: None,
                        conforms_to: vec![object.clone()],
                        fields: vec![field],
                    }],
                    presence_bit: 0,
                    variant_bit: 1,
                    variant_width: 1,
                }],
                references: Vec::new(),
                bit_len: if field_optional { 6 } else { 5 },
            },
            initial: NativeInitialStates::ReferenceGenerator,
            operations: vec![NativeOperation {
                declaration: operation.clone(),
                operation_text: "Object::write".to_owned(),
                receiver_variant: object,
                parameters: Vec::new(),
                preconditions: Vec::new(),
                postconditions: Vec::new(),
                frame: vec![NativeFrameAction::WriteField {
                    object: NativeFrameObject::Fixed(0),
                    field: 0,
                    value_slot: 0,
                }],
                candidate_order: Vec::new(),
                locus: NativeSourceLocus {
                    declaration: operation.clone(),
                    node: fsl_eval::simulation::NativeIrNodeIdentity::Declaration(operation),
                    artifact_id: None,
                    coordinates: None,
                },
            }],
            invariants: Vec::new(),
        };
        let frames = CompiledFrames::compile(&ir, &mut Meter).expect("native frame compiles");
        (ir, frames)
    }

    fn write_rank(frames: &CompiledFrames, rank: u128) -> Vec<u8> {
        let predecessor = [1_u8];
        frames
            .apply(0, &predecessor, &[rank], 0)
            .expect("compiled write executes")
            .expect("active object accepts the write")
    }

    fn read_rank(ir: &NativeModelIr, row: &[u8]) -> u128 {
        let operation = &ir.operations[0];
        let clause = NativeClause {
            name: "read option field".to_owned(),
            identity: node_key("read"),
            locus: operation.locus.clone(),
            parameters: Vec::new(),
            nodes: vec![NativeExpressionNode {
                expression: NativeExpression::Field {
                    object: None,
                    field: 0,
                    observation: NativeObservation::Pre,
                },
                domain: ir.layout.objects[0].variants[0].fields[0].domain.clone(),
                locus: operation.locus.clone(),
            }],
            root: 0,
        };
        let mut meter = Meter;
        let compiled = super::CompiledClauses::predicates(ir, &mut meter, vec![&clause])
            .expect("native field reader compiles");
        let mut output = [0_u128];
        compiled
            .ranks(0, row, &[], 0, &mut output)
            .expect("compiled field read executes");
        output[0]
    }

    #[test]
    fn compiled_option_field_keeps_null_none_some_and_outer_absence_distinct() {
        let (ir, frames) = option_frame(true);
        let absent = write_rank(&frames, 0);
        let null = write_rank(&frames, 1);
        let none = write_rank(&frames, 2);
        let some = write_rank(&frames, 3);
        let some_true = write_rank(&frames, 4);

        let value_domain = &ir.layout.objects[0].variants[0].fields[0].domain;
        assert_eq!(
            super::literal_ordinal(&NativeLiteral::Null, value_domain, &ir).unwrap(),
            OPTION_NULL_TAG as u128,
        );
        assert_eq!(
            super::literal_ordinal(&NativeLiteral::None, value_domain, &ir).unwrap(),
            OPTION_NONE_TAG as u128,
        );
        assert_eq!(
            super::literal_ordinal(
                &NativeLiteral::Some(Box::new(NativeLiteral::Boolean(false))),
                value_domain,
                &ir,
            )
            .unwrap(),
            OPTION_SOME_TAG as u128,
        );

        let field_tag = |row: &[u8]| (row[0] >> 2) & 1;
        let option_tag = |row: &[u8]| (row[0] >> 3) & 0b11;
        assert_eq!(field_tag(&absent), 0, "outer field absence stays separate");
        assert_eq!(field_tag(&null), 1);
        assert_eq!(field_tag(&none), 1);
        assert_eq!(field_tag(&some), 1);
        assert_eq!(field_tag(&some_true), 1);
        assert_eq!(option_tag(&null), OPTION_NULL_TAG as u8);
        assert_eq!(option_tag(&none), OPTION_NONE_TAG as u8);
        assert_eq!(option_tag(&some), OPTION_SOME_TAG as u8);
        assert_eq!(option_tag(&some_true), OPTION_SOME_TAG as u8);
        assert_ne!(null, none, "Null differs from Present(None)");
        assert_eq!(read_rank(&ir, &absent), 0, "outer absence is distinct");
        assert_eq!(read_rank(&ir, &null), 1, "compiled read returns Null");
        assert_eq!(read_rank(&ir, &none), 2, "compiled read returns None");
        assert_eq!(
            read_rank(&ir, &some),
            3,
            "compiled read returns Some(false)"
        );
        assert_eq!(
            read_rank(&ir, &some_true),
            4,
            "compiled read returns Some(true)"
        );
    }

    #[test]
    fn native_some_and_present_use_null_none_some_rank_order() {
        let (ir, _) = option_frame(false);
        let locus = ir.operations[0].locus.clone();
        let bool_domain = NativeValueDomain::Boolean;
        let option_domain = NativeValueDomain::Optional {
            inner: Box::new(bool_domain.clone()),
            depth: 1,
        };
        let clause = |source_domain: NativeValueDomain, expression, result_domain| NativeClause {
            name: "option rank operation".to_owned(),
            identity: node_key("option-rank-operation"),
            locus: locus.clone(),
            parameters: vec![fsl_eval::simulation::NativeParameter {
                name: Some("value".to_owned()),
                declaration: None,
                slot: 0,
                domain: source_domain.clone(),
            }],
            nodes: vec![
                NativeExpressionNode {
                    expression: NativeExpression::Local(0),
                    domain: source_domain,
                    locus: locus.clone(),
                },
                NativeExpressionNode {
                    expression,
                    domain: result_domain,
                    locus: locus.clone(),
                },
            ],
            root: 1,
        };
        let some_clause = clause(
            bool_domain,
            NativeExpression::Some(0),
            option_domain.clone(),
        );
        let present_clause = clause(
            option_domain,
            NativeExpression::Present(0),
            NativeValueDomain::Boolean,
        );
        let mut meter = Meter;
        let compiled = super::CompiledClauses::predicates(
            &ir,
            &mut meter,
            vec![&some_clause, &present_clause],
        )
        .expect("option rank expressions compile");
        let mut output = [0_u128];
        compiled
            .ranks(0, &[1], &[0], 0, &mut output)
            .expect("Some(false) evaluates");
        assert_eq!(output[0], OPTION_SOME_TAG as u128);
        compiled
            .ranks(0, &[1], &[1], 0, &mut output)
            .expect("Some(true) evaluates");
        assert_eq!(output[0], OPTION_SOME_TAG as u128 + 1);

        for (rank, expected) in [(0, 0), (1, 0), (2, 1), (3, 1)] {
            compiled
                .ranks(1, &[1], &[rank], 0, &mut output)
                .expect("Present evaluates");
            assert_eq!(output[0], expected, "Present rank {rank}");
        }
    }
}
