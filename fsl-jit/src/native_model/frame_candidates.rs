// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered candidate enumeration over the compiled native frame ABI.
use super::compile::{CompiledClauses, CompiledFrames};
use super::odometer::{cardinality, Odometer};
use super::provider::{allocation_failed, broken, compile_failure, read_bits, RunError};
use super::relation::{application_ranges, FieldRanges};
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

struct FieldDimension {
    position: Dimension,
    write: NativeCandidateWrite,
}

pub(super) struct FrameTrial<'a> {
    pub(super) locals: &'a [u128],
    pub(super) post: Vec<u8>,
    fields: &'a [FieldDimension],
}

impl FrameTrial<'_> {
    pub(super) fn writes(&self) -> Vec<NativeCandidateWrite> {
        self.fields
            .iter()
            .map(|field| field.write.clone())
            .collect()
    }
}

pub(super) struct FrameInputs<'a> {
    pub(super) ir: &'a NativeModelIr,
    pub(super) operation_index: usize,
    pub(super) operation: &'a NativeOperation,
    pub(super) clauses: &'a CompiledClauses,
    pub(super) frames: &'a CompiledFrames,
    pub(super) predecessor: &'a [u8],
    pub(super) receiver: u64,
}

/// The two odometers hold one invocation's membership and resulting fields.
pub(super) struct FrameCursor {
    locals: Vec<u128>,
    ranges: FieldRanges,
    selection_dimensions: Vec<Dimension>,
    selections: Option<Odometer>,
    fields: Vec<FieldDimension>,
    values: Option<Odometer>,
}

impl FrameCursor {
    pub(super) fn new(
        input: &FrameInputs<'_>,
        arguments: &[u128],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, RunError> {
        Self::prepare(input, arguments, ctx, false).map(|(cursor, _)| cursor)
    }

    fn prepare(
        input: &FrameInputs<'_>,
        arguments: &[u128],
        ctx: &mut EvalContext<'_>,
        successors_only: bool,
    ) -> Result<(Self, Option<super::relation::Solutions>), RunError> {
        let local_count = input
            .operation
            .frame
            .iter()
            .map(action_last_slot)
            .max()
            .unwrap_or(0)
            .max(u32::try_from(arguments.len().saturating_sub(1)).unwrap_or(0));
        let local_len = usize::try_from(local_count)
            .ok()
            .and_then(|slot| slot.checked_add(1))
            .ok_or_else(allocation_failed)?;
        let mut locals = Vec::new();
        locals
            .try_reserve_exact(local_len)
            .map_err(|_| allocation_failed())?;
        locals.resize(local_len, 0);
        locals
            .get_mut(..arguments.len())
            .ok_or_else(broken)?
            .copy_from_slice(arguments);
        let (ranges, solutions) = application_ranges(
            input.clauses,
            input.clauses.relation(input.operation_index),
            input.ir,
            input.operation,
            input.predecessor,
            arguments,
            input.receiver,
            ctx,
            successors_only,
        )?;
        let selection_dimensions = selection_dimensions(
            input.ir,
            input.operation,
            input.predecessor,
            input.receiver,
            &locals,
        )?;
        let selections =
            Odometer::new(selection_dimensions.iter().map(|item| item.radix).collect());
        Ok((
            Self {
                locals,
                ranges,
                selection_dimensions,
                selections,
                fields: Vec::new(),
                values: None,
            },
            solutions,
        ))
    }

    pub(super) fn advance(&mut self, input: &FrameInputs<'_>) -> Result<bool, RunError> {
        loop {
            if let Some(digits) = self.values.as_mut().and_then(Odometer::next) {
                for (field, digit) in self.fields.iter().zip(digits) {
                    let dimension = &field.position;
                    self.locals[dimension.slot as usize] =
                        dimension.first + *digit * dimension.stride;
                }
                return Ok(true);
            }
            let Some(digits) = self.selections.as_mut().and_then(Odometer::next) else {
                return Ok(false);
            };
            for (dimension, digit) in self.selection_dimensions.iter().zip(digits) {
                self.locals[dimension.slot as usize] = dimension.first + *digit;
            }
            // Value writes cannot change membership or variant. The original
            // row already has the final shape, even with overlapping writes.
            let changed;
            let intermediate = if input
                .operation
                .frame
                .iter()
                .all(|action| matches!(action, NativeFrameAction::WriteField { .. }))
            {
                input.predecessor
            } else {
                let Some(row) = input
                    .frames
                    .apply(
                        input.operation_index,
                        input.predecessor,
                        &self.locals,
                        input.receiver,
                    )
                    .map_err(compile_failure)?
                else {
                    continue;
                };
                changed = row;
                &changed
            };
            self.fields = field_dimensions(
                input.ir,
                input.operation,
                input.predecessor,
                intermediate,
                input.receiver,
                &self.locals,
                &self.ranges,
            )?;
            self.values = Odometer::new(
                self.fields
                    .iter()
                    .map(|field| field.position.radix)
                    .collect(),
            );
        }
    }

    pub(super) fn apply(
        &self,
        input: &FrameInputs<'_>,
    ) -> Result<Option<FrameTrial<'_>>, RunError> {
        let post = input
            .frames
            .apply(
                input.operation_index,
                input.predecessor,
                &self.locals,
                input.receiver,
            )
            .map_err(compile_failure)?;
        Ok(post.map(|post| FrameTrial {
            locals: &self.locals,
            post,
            fields: &self.fields,
        }))
    }
}

/// Visit each frame candidate in canonical order under the caller's meter.
pub(super) fn for_each_candidate(
    input: FrameInputs<'_>,
    arguments: &[u128],
    meter: &mut NativeCandidateMeter,
    next_charge: &mut NativeExpansionOrdinal,
    successors_only: bool,
    ctx: &mut EvalContext<'_>,
    mut visit: impl FnMut(
        Option<FrameTrial<'_>>,
        NativeExpansionOrdinal,
        &mut EvalContext<'_>,
    ) -> Result<(), RunError>,
) -> Result<u64, RunError> {
    let (mut frame, solved) = FrameCursor::prepare(&input, arguments, ctx, successors_only)?;
    let mut filtered = 0;
    while frame.advance(&input)? {
        *next_charge = NativeExpansionOrdinal(u128::from(meter.used()));
        meter.charge(ctx)?;
        if solved
            .as_ref()
            .is_some_and(|rows| !rows.contains(&frame.locals))
        {
            filtered += 1;
            continue;
        }
        visit(frame.apply(&input)?, *next_charge, ctx)?;
    }
    Ok(filtered)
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
) -> Result<Vec<Dimension>, RunError> {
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

fn field_dimensions(
    ir: &NativeModelIr,
    operation: &NativeOperation,
    predecessor: &[u8],
    intermediate: &[u8],
    receiver: u64,
    locals: &[u128],
    ranges: &FieldRanges,
) -> Result<Vec<FieldDimension>, RunError> {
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
                    });
                }
            }
            continue;
        }
        for field in &variant.fields {
            // Both a type-wide write and a receiver write can select this
            // field. EN-1 ranges the final value once; the generated writer
            // consumes the slot of the last matching action.
            let slot = operation
                .frame
                .iter()
                .rev()
                .find_map(|action| match action {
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
