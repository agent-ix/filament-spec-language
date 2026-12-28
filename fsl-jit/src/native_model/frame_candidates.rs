// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered candidate enumeration over the compiled native frame ABI.

use super::odometer::{cardinality, Odometer};
use super::relation::{application_ranges, FieldRanges};
use super::{
    compile::{CompiledClauses, CompiledFrames},
    CompileError,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{
    NativeCandidateMeter, NativeCandidateWrite, NativeExpansionOrdinal, NativeFrameAction,
    NativeFrameObject, NativeModelIr, NativeOperation, NativeReferenceIdentity, NativeValueDomain,
};

#[derive(Clone)]
struct Dimension {
    slot: u32,
    radix: u128,
    first: u128,
    stride: u128,
}

struct FieldDimension<'a> {
    position: Dimension,
    write: NativeCandidateWrite,
    domain: &'a NativeValueDomain,
    optional: bool,
}

pub(super) struct FrameTrial<'a> {
    pub(super) locals: &'a [u128],
    pub(super) post: Vec<u8>,
    pub(super) charge: u64,
    fields: &'a [FieldDimension<'a>],
}

impl FrameTrial<'_> {
    pub(super) fn writes(&self) -> Vec<NativeCandidateWrite> {
        self.fields
            .iter()
            .map(|field| field.write.clone())
            .collect()
    }

    pub(super) fn field_ranks(&self) -> impl Iterator<Item = (&NativeValueDomain, bool, u128)> {
        self.fields.iter().map(|field| {
            (
                field.domain,
                field.optional,
                self.locals[field.position.slot as usize],
            )
        })
    }
}

/// Enumerate one operation's membership choices followed by its dynamically
/// ordered final-state field dimensions. The frame itself is emitted by JIT.
/// Every caller charges the trial before constructing the prospective state.
pub(super) fn for_each_candidate(
    ir: &NativeModelIr,
    operation_index: usize,
    operation: &NativeOperation,
    clauses: &CompiledClauses,
    frames: &CompiledFrames,
    predecessor: &[u8],
    receiver: u64,
    parameter_values: &[u128],
    meter: &mut NativeCandidateMeter,
    next_charge: &mut NativeExpansionOrdinal,
    ctx: &mut EvalContext<'_>,
    mut visit: impl FnMut(
        FrameTrial<'_>,
        &mut EvalContext<'_>,
    ) -> Result<(), fsl_eval::simulation::ExpansionFailure>,
) -> Result<(), fsl_eval::simulation::ExpansionFailure> {
    let local_count = operation
        .frame
        .iter()
        .map(action_last_slot)
        .max()
        .unwrap_or(0)
        .max(u32::try_from(parameter_values.len().saturating_sub(1)).unwrap_or(0));
    let local_len = usize::try_from(local_count)
        .ok()
        .and_then(|slot| slot.checked_add(1))
        .ok_or_else(|| fsl_eval::simulation::ExpansionFailure::allocation(usize::MAX))?;
    let mut locals = Vec::new();
    locals.try_reserve_exact(local_len).map_err(|_| {
        fsl_eval::simulation::ExpansionFailure::allocation(local_len.saturating_mul(16))
    })?;
    locals.resize(local_len, 0);
    for (slot, value) in parameter_values.iter().copied().enumerate() {
        let target = locals.get_mut(slot).ok_or_else(|| broken())?;
        *target = value;
    }

    let ranges = application_ranges(
        clauses,
        clauses.relation(operation_index),
        ir,
        operation,
        predecessor,
        parameter_values,
        receiver,
        ctx,
    )?;
    let selection_dimensions = selection_dimensions(ir, operation, predecessor, receiver, &locals)?;
    let selection_radices = selection_dimensions.iter().map(|item| item.radix).collect();
    let Some(mut selections) = Odometer::new(selection_radices) else {
        return Ok(());
    };
    while let Some(digits) = selections.next() {
        for (dimension, digit) in selection_dimensions.iter().zip(digits) {
            locals[dimension.slot as usize] = dimension.first + *digit;
        }
        let Some(intermediate) = frames
            .apply(operation_index, predecessor, &locals, receiver)
            .map_err(compile_failure)?
        else {
            continue;
        };
        let fields = field_dimensions(
            ir,
            operation,
            predecessor,
            &intermediate,
            receiver,
            &locals,
            &ranges,
        )?;
        let field_radices = fields.iter().map(|field| field.position.radix).collect();
        let Some(mut values) = Odometer::new(field_radices) else {
            continue;
        };
        while let Some(digits) = values.next() {
            for (field, digit) in fields.iter().zip(digits) {
                let dimension = &field.position;
                locals[dimension.slot as usize] = dimension.first + *digit * dimension.stride;
            }
            meter.charge(ctx)?;
            if let Some(post) = frames
                .apply(operation_index, predecessor, &locals, receiver)
                .map_err(compile_failure)?
            {
                visit(
                    FrameTrial {
                        locals: &locals,
                        post,
                        charge: meter.used(),
                        fields: &fields,
                    },
                    ctx,
                )?;
            }
            *next_charge = NativeExpansionOrdinal(meter.used());
        }
    }
    Ok(())
}

fn action_last_slot(action: &NativeFrameAction) -> u32 {
    match action {
        NativeFrameAction::WriteField { value_slot, .. } => *value_slot,
        NativeFrameAction::DeleteMatchingType { selection_slot, .. } => *selection_slot,
        NativeFrameAction::Create {
            choice_slot,
            variants,
            ..
        } => variants
            .iter()
            .flat_map(|variant| variant.fields.iter().map(|field| field.value_slot))
            .fold(*choice_slot, u32::max),
        NativeFrameAction::SetPresence { object, .. } => match object {
            NativeFrameObject::Parameter(slot) => *slot,
            _ => 0,
        },
        NativeFrameAction::SetVariant { .. } => 0,
    }
}

fn selection_dimensions(
    ir: &NativeModelIr,
    operation: &NativeOperation,
    predecessor: &[u8],
    receiver: u64,
    locals: &[u128],
) -> Result<Vec<Dimension>, fsl_eval::simulation::ExpansionFailure> {
    let mut dimensions = Vec::new();
    for action in &operation.frame {
        match action {
            NativeFrameAction::DeleteMatchingType {
                object,
                types,
                receiver: can_delete_receiver,
                arguments,
                selection_slot,
            } => {
                let NativeFrameObject::Fixed(object_index) = object else {
                    return Err(broken());
                };
                let layout = ir
                    .layout
                    .objects
                    .get(*object_index as usize)
                    .ok_or_else(broken)?;
                let present = read_bits(predecessor, layout.presence_bit, 1)? != 0;
                let variant_index = read_bits(
                    predecessor,
                    layout.variant_bit,
                    usize::from(layout.variant_width),
                )? as usize;
                let variant = layout.variants.get(variant_index).ok_or_else(broken)?;
                let by_type = types
                    .iter()
                    .any(|target| variant.conforms_to.contains(target));
                let by_receiver = *can_delete_receiver && receiver == u64::from(*object_index);
                let by_argument = arguments.iter().any(|parameter| {
                    let reference = locals
                        .get(*parameter as usize)
                        .and_then(|rank| usize::try_from(*rank).ok())
                        .and_then(|rank| reference_codes(operation, *parameter)?.get(rank));
                    reference.is_some_and(|reference| {
                        layout.contains_reference(reference)
                            && variant.effective.as_ref() == Some(reference.reference.object_type())
                    })
                });
                dimensions.push(Dimension {
                    slot: *selection_slot,
                    radix: u128::from(present && (by_type || by_receiver || by_argument)) + 1,
                    first: 0,
                    stride: 1,
                });
            }
            NativeFrameAction::Create {
                object,
                choice_slot,
                variants,
                ..
            } => {
                let layout = ir.layout.objects.get(*object as usize).ok_or_else(broken)?;
                let present = read_bits(predecessor, layout.presence_bit, 1)? != 0;
                dimensions.push(Dimension {
                    slot: *choice_slot,
                    radix: if present {
                        1
                    } else {
                        variants.len() as u128 + 1
                    },
                    first: 0,
                    stride: 1,
                });
            }
            _ => {}
        }
    }
    Ok(dimensions)
}

fn field_dimensions<'a>(
    ir: &'a NativeModelIr,
    operation: &NativeOperation,
    predecessor: &[u8],
    intermediate: &[u8],
    receiver: u64,
    locals: &[u128],
    ranges: &FieldRanges,
) -> Result<Vec<FieldDimension<'a>>, fsl_eval::simulation::ExpansionFailure> {
    let mut result = Vec::new();
    for (object_index, object) in ir.layout.objects.iter().enumerate() {
        if read_bits(intermediate, object.presence_bit, 1)? == 0 {
            continue;
        }
        let variant_index = read_bits(
            intermediate,
            object.variant_bit,
            usize::from(object.variant_width),
        )? as usize;
        let variant = object.variants.get(variant_index).ok_or_else(broken)?;
        let created = read_bits(predecessor, object.presence_bit, 1)? == 0;
        if created {
            for action in &operation.frame {
                let NativeFrameAction::Create {
                    object: created_object,
                    choice_slot,
                    variants,
                    ..
                } = action
                else {
                    continue;
                };
                if *created_object as usize != object_index {
                    continue;
                }
                let choice = locals.get(*choice_slot as usize).copied().unwrap_or(0);
                let Some(created_variant) = choice
                    .checked_sub(1)
                    .and_then(|index| variants.get(index as usize))
                else {
                    continue;
                };
                if created_variant.declaration != variant.declaration {
                    continue;
                }
                for field in &created_variant.fields {
                    result.push(FieldDimension {
                        position: Dimension {
                            slot: field.value_slot,
                            radix: field_cardinality(&field.domain, field.optional)
                                .ok_or_else(broken)?,
                            first: 0,
                            stride: 1,
                        },
                        write: NativeCandidateWrite {
                            object: u32::try_from(object_index).map_err(|_| broken())?,
                            field: field.field,
                        },
                        domain: &variant
                            .fields
                            .iter()
                            .find(|candidate| candidate.index == field.field)
                            .ok_or_else(broken)?
                            .domain,
                        optional: field.optional,
                    });
                }
            }
            continue;
        }
        for field in &variant.fields {
            let slot = operation.frame.iter().find_map(|action| match action {
                NativeFrameAction::WriteField {
                    object: selected,
                    field: index,
                    value_slot,
                } if *index == field.index
                    && object_selector_matches(selected, object_index, receiver) =>
                {
                    Some(*value_slot)
                }
                _ => None,
            });
            if let Some(slot) = slot {
                result.push(FieldDimension {
                    position: Dimension {
                        slot,
                        radix: match ranges.get(&(object_index, field.index)) {
                            Some(range) => range.len(),
                            None => field_cardinality(&field.domain, field.optional)
                                .ok_or_else(broken)?,
                        },
                        first: ranges
                            .get(&(object_index, field.index))
                            .map_or(0, |range| range.first),
                        stride: ranges
                            .get(&(object_index, field.index))
                            .map_or(1, |range| range.stride),
                    },
                    write: NativeCandidateWrite {
                        object: u32::try_from(object_index).map_err(|_| broken())?,
                        field: field.index,
                    },
                    domain: &field.domain,
                    optional: field.optional,
                });
            }
        }
    }
    Ok(result)
}

pub(super) fn reference_codes(
    operation: &NativeOperation,
    parameter: u32,
) -> Option<&[NativeReferenceIdentity]> {
    let NativeValueDomain::Reference { identities, .. } =
        &operation.parameters.get(parameter as usize)?.domain
    else {
        return None;
    };
    Some(identities)
}

fn object_selector_matches(selector: &NativeFrameObject, object: usize, receiver: u64) -> bool {
    match selector {
        NativeFrameObject::Fixed(index) => *index as usize == object,
        NativeFrameObject::Receiver(0) => receiver == object as u64,
        NativeFrameObject::Receiver(_) | NativeFrameObject::Parameter(_) => false,
    }
}

fn field_cardinality(domain: &NativeValueDomain, optional: bool) -> Option<u128> {
    cardinality(domain)?.checked_add(u128::from(optional))
}

fn read_bits(
    bytes: &[u8],
    offset: usize,
    width: usize,
) -> Result<u64, fsl_eval::simulation::ExpansionFailure> {
    if width > 64 {
        return Err(broken());
    }
    let mut value = 0_u64;
    for bit in 0..width {
        let absolute = offset.checked_add(bit).ok_or_else(broken)?;
        let byte = *bytes.get(absolute / 8).ok_or_else(broken)?;
        if byte & (1 << (absolute % 8)) != 0 {
            value |= 1 << bit;
        }
    }
    Ok(value)
}

fn compile_failure(error: CompileError) -> fsl_eval::simulation::ExpansionFailure {
    match error {
        CompileError::Allocation => fsl_eval::simulation::ExpansionFailure::allocation(usize::MAX),
        _ => broken(),
    }
}

fn broken() -> fsl_eval::simulation::ExpansionFailure {
    fsl_eval::simulation::ExpansionFailure::fault(
        filament_semantic_value::catalog::CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        ),
    )
}
