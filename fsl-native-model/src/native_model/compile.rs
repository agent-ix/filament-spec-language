// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct Cranelift ABI and recursive lowering for FR-1070 scalar clauses.
//!
//! Clause entries use the immutable packed state as their only state input.
//! The operation/frame emitter builds on the same value and packed-bit ABI.

use super::{frame_candidates::reference_codes, CompileError};
use crate::exec::PackedModule;
use cranelift_codegen::ir::{types, AbiParam, InstBuilder, MemFlagsData, Value};
use cranelift_control::ControlPlane;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{default_libcall_names, FuncId, Linkage, Module};
use fsl_eval::simulation::{
    NativeClause, NativeExpression, NativeExpressionNode, NativeFrameAction, NativeFrameObject,
    NativeKernelPreparationMeter, NativeKernelPreparationStopped, NativeModelIr, NativeObservation,
    NativeValueDomain,
};
use std::collections::BTreeMap;

type ClauseEntry = usize;
type FrameEntry = usize;

pub(super) struct CompiledClauses {
    code: PackedModule,
    invariants: Vec<usize>,
    preconditions: Vec<Vec<usize>>,
    postconditions: Vec<Vec<usize>>,
    assignments: BTreeMap<(usize, u32), usize>,
}

impl CompiledClauses {
    pub(super) fn compile(
        ir: &NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        let jit = JITBuilder::new(default_libcall_names()).map_err(|_| CompileError::Target)?;
        let mut module = JITModule::new(jit);
        let pointer = module.target_config().pointer_type();
        let mut signature = module.make_signature();
        signature.params.extend([
            AbiParam::new(pointer),    // pre-state packed bytes
            AbiParam::new(pointer),    // post/current-state packed bytes
            AbiParam::new(pointer),    // local packed ordinals
            AbiParam::new(types::I64), // receiver identity ordinal
        ]);
        signature.returns.push(AbiParam::new(types::I64));

        let mut clauses = Vec::new();
        let invariants = (0..ir.invariants.len()).collect::<Vec<_>>();
        clauses.extend(ir.invariants.iter().cloned());
        let mut preconditions = Vec::with_capacity(ir.operations.len());
        let mut postconditions = Vec::with_capacity(ir.operations.len());
        for operation in &ir.operations {
            let pre_start = clauses.len();
            clauses.extend(operation.preconditions.iter().cloned());
            preconditions.push((pre_start..clauses.len()).collect());
            let post_start = clauses.len();
            clauses.extend(operation.postconditions.iter().cloned());
            postconditions.push((post_start..clauses.len()).collect());
        }
        let mut assignment_clauses = BTreeMap::new();
        for (operation_index, operation) in ir.operations.iter().enumerate() {
            let mut found = BTreeMap::<u32, NativeClause>::new();
            let mut ambiguous = std::collections::BTreeSet::new();
            for clause in &operation.postconditions {
                for (field, value_node) in direct_post_assignments(clause) {
                    if found.contains_key(&field) {
                        ambiguous.insert(field);
                    } else {
                        let mut value = clause.clone();
                        value.root = value_node;
                        found.insert(field, value);
                    }
                }
            }
            for field in ambiguous {
                found.remove(&field);
            }
            for (field, clause) in found {
                let index = clauses.len();
                clauses.push(clause);
                assignment_clauses.insert((operation_index, field), index);
            }
        }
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
        for (id, clause) in ids.iter().zip(&clauses) {
            emit_clause(&mut module, *id, &signature, clause, ir, meter)?;
        }
        module
            .finalize_definitions()
            .map_err(|_| CompileError::Finalize)?;
        let state_bytes = packed_state_bytes(ir)?;
        let local_slots = clauses
            .iter()
            .map(|clause| clause_local_slots(clause))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            code: PackedModule::new(module, ids, state_bytes, local_slots),
            invariants,
            preconditions,
            postconditions,
            assignments: assignment_clauses
                .into_iter()
                .map(|(key, index)| (key, index))
                .collect(),
        })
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
        locals: &[u64],
        receiver: u64,
    ) -> Result<bool, CompileError> {
        let entry = self.entry(index).ok_or(CompileError::MalformedIr)?;
        self.code
            .call_clause(entry, pre, post, locals, receiver)
            .map(|result| result != 0)
            .ok_or(CompileError::MalformedIr)
    }

    pub(super) fn solved_assignments(
        &self,
        operation: usize,
        pre: &[u8],
        locals: &[u64],
        receiver: u64,
    ) -> Result<BTreeMap<u32, u64>, CompileError> {
        let mut solved = BTreeMap::new();
        for (&(owner, field), &entry) in &self.assignments {
            if owner != operation {
                continue;
            }
            let value = self
                .code
                .call_clause(entry, pre, pre, locals, receiver)
                .ok_or(CompileError::MalformedIr)?;
            solved.insert(field, value);
        }
        Ok(solved)
    }
}

fn direct_post_assignments(clause: &NativeClause) -> Vec<(u32, usize)> {
    let mut conjuncts = Vec::new();
    collect_conjuncts(clause, clause.root, &mut conjuncts);
    let direct = |field_node: usize, value_node: usize| {
        let field_expression = clause.nodes.get(field_node)?;
        let NativeExpression::Field {
            object: None,
            field,
            observation: NativeObservation::Post,
        } = &field_expression.expression
        else {
            return None;
        };
        let value = clause.nodes.get(value_node)?;
        (field_expression.domain == value.domain
            && !reads_post_state(clause, value_node, &mut vec![false; clause.nodes.len()]))
        .then_some((*field, value_node))
    };
    conjuncts
        .into_iter()
        .filter_map(|node| {
            let NativeExpression::Equal(left, right) = &clause.nodes.get(node)?.expression else {
                return None;
            };
            direct(*left, *right).or_else(|| direct(*right, *left))
        })
        .collect()
}

/// Only conjunctions preserve an independently solved assignment. Disjunctions,
/// negations, and post-state dependencies stay on the full enumerating path.
fn collect_conjuncts(clause: &NativeClause, node: usize, result: &mut Vec<usize>) {
    match clause.nodes.get(node).map(|entry| &entry.expression) {
        Some(NativeExpression::And(left, right)) => {
            collect_conjuncts(clause, *left, result);
            collect_conjuncts(clause, *right, result);
        }
        Some(_) => result.push(node),
        None => {}
    }
}

fn reads_post_state(clause: &NativeClause, node: usize, visited: &mut [bool]) -> bool {
    let Some(seen) = visited.get_mut(node) else {
        return true;
    };
    if *seen {
        return false;
    }
    *seen = true;
    let Some(entry) = clause.nodes.get(node) else {
        return true;
    };
    match &entry.expression {
        NativeExpression::Field {
            observation,
            object,
            ..
        } => {
            *observation != NativeObservation::Pre
                || object.is_some_and(|child| reads_post_state(clause, child, visited))
        }
        NativeExpression::Present(value)
        | NativeExpression::Unwrap(value)
        | NativeExpression::Some(value)
        | NativeExpression::Not(value)
        | NativeExpression::Coerce { value, .. } => reads_post_state(clause, *value, visited),
        NativeExpression::Pre(_) => false,
        NativeExpression::And(left, right)
        | NativeExpression::Or(left, right)
        | NativeExpression::Equal(left, right)
        | NativeExpression::NotEqual(left, right)
        | NativeExpression::Less(left, right)
        | NativeExpression::LessEqual(left, right)
        | NativeExpression::Greater(left, right)
        | NativeExpression::GreaterEqual(left, right) => {
            reads_post_state(clause, *left, visited) || reads_post_state(clause, *right, visited)
        }
        NativeExpression::Literal(_) | NativeExpression::Local(_) => false,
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
        let jit = JITBuilder::new(default_libcall_names()).map_err(|_| CompileError::Target)?;
        let mut module = JITModule::new(jit);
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
        for (id, operation) in ids.iter().zip(&ir.operations) {
            emit_frame(&mut module, *id, &signature, operation, ir, meter)?;
        }
        module
            .finalize_definitions()
            .map_err(|_| CompileError::Finalize)?;
        let state_bytes = packed_state_bytes(ir)?;
        let local_slots = ir
            .operations
            .iter()
            .map(operation_local_slots)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            code: PackedModule::new(module, ids, state_bytes, local_slots),
        })
    }

    pub(super) fn entry(&self, index: usize) -> Option<FrameEntry> {
        self.code.contains(index).then_some(index)
    }

    pub(super) fn apply(
        &self,
        operation: usize,
        predecessor: &[u8],
        locals: &[u64],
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

fn packed_state_bytes(ir: &NativeModelIr) -> Result<usize, CompileError> {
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
    let parameters = operation.parameters.iter().map(|parameter| parameter.slot);
    let frame_max = operation
        .frame
        .iter()
        .filter_map(|action| match action {
            NativeFrameAction::WriteField { value_slot, .. } => Some(*value_slot),
            NativeFrameAction::DeleteMatchingType { selection_slot, .. } => Some(*selection_slot),
            NativeFrameAction::Create {
                choice_slot,
                variants,
                ..
            } => variants
                .iter()
                .flat_map(|variant| variant.fields.iter().map(|field| field.value_slot))
                .chain(std::iter::once(*choice_slot))
                .max(),
            NativeFrameAction::SetPresence { .. } | NativeFrameAction::SetVariant { .. } => None,
        })
        .max();
    slot_count(parameters.chain(frame_max).max())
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
                    let selected = load_local(&mut builder, *locals, *selection_slot)?;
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
                                let argument = load_local(&mut builder, *locals, *parameter)?;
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
                let choice = load_local(&mut builder, *locals, *choice_slot)?;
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
    context
        .compile(module.isa(), &mut ControlPlane::default())
        .map_err(|_| CompileError::Define)?;
    let bytes = u64::try_from(
        context
            .compiled_code()
            .ok_or(CompileError::Define)?
            .code_buffer()
            .len(),
    )
    .map_err(|_| CompileError::MalformedIr)?;
    meter
        .retain_code(bytes)
        .map_err(|NativeKernelPreparationStopped| CompileError::PreparationStopped)?;
    module
        .define_function(id, &mut context)
        .map_err(|_| CompileError::Define)
}

fn load_local(
    builder: &mut FunctionBuilder<'_>,
    locals: Value,
    slot: u32,
) -> Result<Value, CompileError> {
    let offset = i32::try_from(
        u64::from(slot)
            .checked_mul(8)
            .ok_or(CompileError::MalformedIr)?,
    )
    .map_err(|_| CompileError::MalformedIr)?;
    Ok(builder
        .ins()
        .load(types::I64, MemFlagsData::new(), locals, offset))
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
        NativeFrameObject::Parameter(index) => load_local(builder, *locals, *index)?,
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
    if field.optional {
        let present =
            builder
                .ins()
                .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::NotEqual, value, 0);
        let present = builder.ins().band(present, guard);
        let present_value = builder.ins().iconst(types::I64, 1);
        write_bits_if(builder, output, field.bit_offset, 1, present_value, present)?;
        let absent =
            builder
                .ins()
                .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::Equal, value, 0);
        let absent = builder.ins().band(absent, guard);
        let absent_value = builder.ins().iconst(types::I64, 0);
        write_bits_if(builder, output, field.bit_offset, 1, absent_value, absent)?;
        let payload = builder.ins().iadd_imm(value, -1);
        write_bits_if(
            builder,
            output,
            field.bit_offset + 1,
            usize::from(field.bit_width) - 1,
            payload,
            present,
        )?;
    } else {
        write_bits_if(
            builder,
            output,
            field.bit_offset,
            usize::from(field.bit_width),
            value,
            guard,
        )?;
    }
    Ok(())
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
    clause: &NativeClause,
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
    let [pre, post, locals, receiver] = params.as_slice() else {
        return Err(CompileError::Abi);
    };
    let mut pre_values = Vec::with_capacity(clause.nodes.len());
    let mut lowered = Vec::with_capacity(clause.nodes.len());
    for node in &clause.nodes {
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
    let root = *lowered.get(clause.root).ok_or(CompileError::MalformedIr)?;
    builder.ins().return_(&[root]);
    builder.seal_all_blocks();
    builder.finalize(module.target_config());
    // Compile into the temporary Cranelift context first. Its code buffer is
    // not executable or retained by the JIT module yet, so the exact emitted
    // code and constant-pool byte count can be charged before `define_function`
    // copies it into executable storage.
    context
        .compile(module.isa(), &mut ControlPlane::default())
        .map_err(|_| CompileError::Define)?;
    let bytes = u64::try_from(
        context
            .compiled_code()
            .ok_or(CompileError::Define)?
            .code_buffer()
            .len(),
    )
    .map_err(|_| CompileError::MalformedIr)?;
    meter
        .retain_code(bytes)
        .map_err(|NativeKernelPreparationStopped| CompileError::PreparationStopped)?;
    module
        .define_function(id, &mut context)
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
            let present =
                builder
                    .ins()
                    .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::NotEqual, value, 0);
            builder.ins().uextend(types::I64, present)
        }
        NativeExpression::Unwrap(value) => {
            let value = prior_value(*value)?;
            builder.ins().iadd_imm(value, -1)
        }
        NativeExpression::Pre(value) => pre_prior
            .get(*value)
            .copied()
            .ok_or(CompileError::MalformedIr)?,
        NativeExpression::Some(value) => {
            let value = prior_value(*value)?;
            builder.ins().iadd_imm(value, 1)
        }
        NativeExpression::Local(slot) => {
            let offset = i32::try_from(
                u64::from(*slot)
                    .checked_mul(8)
                    .ok_or(CompileError::MalformedIr)?,
            )
            .map_err(|_| CompileError::MalformedIr)?;
            builder
                .ins()
                .load(types::I64, MemFlagsData::new(), *locals, offset)
        }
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
                || decimal_cmp(lower, source_lower)
                    .ok_or(CompileError::MalformedIr)?
                    .is_lt()
                || decimal_cmp(upper, source_upper)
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
                let offset = builder.ins().iconst(types::I64, offset as i64);
                builder.ins().iadd(value, offset)
            } else {
                let offset = decimal_distance(target_lower, source_lower)
                    .ok_or(CompileError::MalformedIr)?;
                let offset = builder.ins().iconst(types::I64, offset as i64);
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
                    fsl_eval::simulation::NativeObservation::Current
                    | fsl_eval::simulation::NativeObservation::Post => *post,
                    fsl_eval::simulation::NativeObservation::Pre => *pre,
                }
            };
            let selected = if let Some(object) = object {
                prior_value(*object)?
            } else {
                *receiver
            };
            let selected_domain =
                object.and_then(|index| clause.nodes.get(index).map(|node| &node.domain));
            lower_field(
                builder,
                state,
                selected,
                selected_domain,
                *field,
                clause,
                ir,
            )?
        }
        NativeExpression::Not(value) => {
            let value = prior_value(*value)?;
            let truth =
                builder
                    .ins()
                    .icmp_imm(cranelift_codegen::ir::condcodes::IntCC::Equal, value, 0);
            builder.ins().uextend(types::I64, truth)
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
            builder.ins().uextend(types::I64, both)
        }
        NativeExpression::Or(left, right) => {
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
            let either = builder.ins().bor(left, right);
            builder.ins().uextend(types::I64, either)
        }
        NativeExpression::Equal(left, right) => compare(
            builder,
            prior_value(*left)?,
            prior_value(*right)?,
            cranelift_codegen::ir::condcodes::IntCC::Equal,
        ),
        NativeExpression::NotEqual(left, right) => compare(
            builder,
            prior_value(*left)?,
            prior_value(*right)?,
            cranelift_codegen::ir::condcodes::IntCC::NotEqual,
        ),
        NativeExpression::Less(left, right) => compare(
            builder,
            prior_value(*left)?,
            prior_value(*right)?,
            cranelift_codegen::ir::condcodes::IntCC::UnsignedLessThan,
        ),
        NativeExpression::LessEqual(left, right) => compare(
            builder,
            prior_value(*left)?,
            prior_value(*right)?,
            cranelift_codegen::ir::condcodes::IntCC::UnsignedLessThanOrEqual,
        ),
        NativeExpression::Greater(left, right) => compare(
            builder,
            prior_value(*left)?,
            prior_value(*right)?,
            cranelift_codegen::ir::condcodes::IntCC::UnsignedGreaterThan,
        ),
        NativeExpression::GreaterEqual(left, right) => compare(
            builder,
            prior_value(*left)?,
            prior_value(*right)?,
            cranelift_codegen::ir::condcodes::IntCC::UnsignedGreaterThanOrEqual,
        ),
    })
}

fn compare(
    builder: &mut FunctionBuilder<'_>,
    left: Value,
    right: Value,
    condition: cranelift_codegen::ir::condcodes::IntCC,
) -> Value {
    let comparison = builder.ins().icmp(condition, left, right);
    builder.ins().uextend(types::I64, comparison)
}

fn literal_value(
    builder: &mut FunctionBuilder<'_>,
    literal: &fsl_eval::simulation::NativeLiteral,
    domain: &NativeValueDomain,
    ir: &NativeModelIr,
) -> Result<Value, CompileError> {
    let value = literal_ordinal(literal, domain, ir)?;
    Ok(builder.ins().iconst(types::I64, value as i64))
}

fn literal_ordinal(
    literal: &fsl_eval::simulation::NativeLiteral,
    domain: &NativeValueDomain,
    ir: &NativeModelIr,
) -> Result<u64, CompileError> {
    use fsl_eval::simulation::NativeLiteral as L;
    Ok(match (literal, domain) {
        (L::Boolean(value), NativeValueDomain::Boolean) => u64::from(*value),
        (L::Binary64(bits), NativeValueDomain::Binary64) => *bits,
        (L::Integer(value), NativeValueDomain::Integer { .. }) => *value,
        (L::EnumMember(value), NativeValueDomain::Enumeration { variants, .. })
            if (*value as usize) < variants.len() =>
        {
            u64::from(*value)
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
            u64::try_from(rank).map_err(|_| CompileError::MalformedIr)?
        }
        (L::None, NativeValueDomain::Optional { .. }) => 0,
        (L::Some(value), NativeValueDomain::Optional { inner, .. }) => {
            literal_ordinal(value, inner, ir)?
                .checked_add(1)
                .ok_or(CompileError::MalformedIr)?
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
    selected_reference: Value,
    selected_domain: Option<&NativeValueDomain>,
    field_index: u32,
    clause: &NativeClause,
    ir: &NativeModelIr,
) -> Result<Value, CompileError> {
    let mut output = builder.ins().iconst(types::I64, 0);
    for reference in &ir.layout.references {
        let Some(object_index) = ir
            .layout
            .objects
            .iter()
            .position(|object| object.contains_reference(reference))
        else {
            continue;
        };
        let ref_index = match selected_domain {
            Some(NativeValueDomain::Reference { identities, .. }) => identities
                .iter()
                .position(|candidate| candidate == reference),
            None => Some(object_index),
            _ => None,
        };
        let Some(ref_index) = ref_index else { continue };
        let condition = builder.ins().icmp_imm(
            cranelift_codegen::ir::condcodes::IntCC::Equal,
            selected_reference,
            i64::try_from(ref_index).map_err(|_| CompileError::MalformedIr)?,
        );
        let object = &ir.layout.objects[object_index];
        let presence = read_bits(builder, state, object.presence_bit, 1)?;
        let mut value = builder.ins().iconst(types::I64, 0);
        for (variant_index, variant) in object.variants.iter().enumerate() {
            let Some(field) = variant
                .fields
                .iter()
                .find(|field| field.index == field_index)
            else {
                continue;
            };
            let variant_tag = read_bits(
                builder,
                state,
                object.variant_bit,
                usize::from(object.variant_width),
            )?;
            let active = builder.ins().icmp_imm(
                cranelift_codegen::ir::condcodes::IntCC::Equal,
                variant_tag,
                i64::try_from(variant_index).map_err(|_| CompileError::MalformedIr)?,
            );
            let present = builder.ins().icmp_imm(
                cranelift_codegen::ir::condcodes::IntCC::NotEqual,
                presence,
                0,
            );
            let mut active = builder.ins().band(present, active);
            if field.optional {
                let field_present = read_bits(builder, state, field.bit_offset, 1)?;
                let field_present = builder.ins().icmp_imm(
                    cranelift_codegen::ir::condcodes::IntCC::NotEqual,
                    field_present,
                    0,
                );
                active = builder.ins().band(active, field_present);
            }
            let start = field.bit_offset + usize::from(field.optional);
            let width = usize::from(field.bit_width) - usize::from(field.optional);
            let raw = read_bits(builder, state, start, width)?;
            let encoded = if field.optional {
                builder.ins().iadd_imm(raw, 1)
            } else {
                raw
            };
            value = builder.ins().select(active, encoded, value);
        }
        output = builder.ins().select(condition, value, output);
    }
    let _ = clause;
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
