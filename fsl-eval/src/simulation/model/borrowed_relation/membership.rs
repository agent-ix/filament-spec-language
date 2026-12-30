// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rank a checked membership frame without materializing its power set.
//! The reserved action width is static so retained labels need no parent.
//! Only the leading row-dependent legal ranks are actually enumerated.

use super::super::native_expansion::read_packed_bits;
use super::super::native_ir::{
    NativeFrameAction, NativeFrameObject, NativeModelIr, NativeOperation,
};
use super::super::{walk::stop, ExpansionFailure, BROKEN};
use super::conditions::Domain;
use crate::context::EvalContext;
use crate::simulation::runtime_contract::RowUpdate;
use filament_exact::FieldValue;
use fsl_eval_kernel::row_view::RowRef;
use ix_trace_rs::implements;

impl super::ModelSystem<'_> {
    // A declared base type can admit concrete subtypes that the packed
    // layout does not contain. Check the same grant and population predicates
    // as frames::slots before relying on any exported creation dimension.
    #[implements("FR-120-AC-3", "FR-1097-AC-9")]
    pub(super) fn prepare_membership(
        &self,
        model: &NativeModelIr,
        plan: &mut super::bind::Plan,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let Some((population, keys)) = self.universes.iter().next() else {
            return Ok(false);
        };
        for operation in &model.operations {
            let Some(application) = self
                .applications
                .values()
                .flatten()
                .find(|entry| entry.key == operation.declaration)
            else {
                return Ok(false);
            };
            let effect = application.declaration.effect();
            if effect.creates.is_empty() {
                continue;
            }
            let mut legal = None;
            for candidate in self
                .creatable_types(effect, ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?
            {
                let Some(identity) = self.model.type_identity(&candidate) else {
                    return Ok(false);
                };
                for member in self
                    .populations
                    .iter()
                    .filter(|p| p.key == *population)
                    .flat_map(|p| p.member_types.iter())
                    .filter_map(|key| self.model.type_identity(key))
                {
                    if self
                        .types
                        .conforms(&identity, &member, ctx.bounds(), ctx.builder())
                        .map_err(ExpansionFailure::from_stop)?
                    {
                        if legal.replace(candidate).is_some() {
                            return Ok(false);
                        }
                        break;
                    }
                }
            }
            for (index, slot) in model.layout.objects.iter().enumerate() {
                let exported = operation.frame.iter().find_map(|item| match item {
                    NativeFrameAction::Create {
                        object, variants, ..
                    } if *object as usize == index => variants.first().map(|v| &v.declaration),
                    _ => None,
                });
                if slot.identity.population != *population || exported != legal.as_ref() {
                    return Ok(false);
                }
            }
        }
        for frame in plan
            .actions
            .iter_mut()
            .filter_map(|a| a.membership.as_mut())
        {
            if !frame.slots.iter().any(|s| s.create) {
                continue;
            }
            // The creation odometer follows supplied universe order. Final
            // field dimensions still follow canonical object order.
            frame
                .creation_order
                .try_reserve_exact(keys.len())
                .map_err(|_| {
                    ExpansionFailure::allocation(
                        keys.len().saturating_mul(std::mem::size_of::<usize>()),
                    )
                })?;
            for key in keys {
                let Some(index) = frame
                    .slots
                    .iter()
                    .position(|s| model.layout.objects[s.object].identity.key == key.as_bytes())
                else {
                    return Ok(false);
                };
                if frame.creation_order.contains(&index) {
                    return Ok(false);
                }
                frame.creation_order.push(index);
            }
            if frame.creation_order.len() != frame.slots.len() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn borrowed_universe(&self) -> bool {
        let mut universe = self.universes.iter();
        let Some((population, keys)) = universe.next() else {
            return false;
        };
        universe.next().is_none()
            && (1..=64).contains(&keys.len())
            && !self.initial_base.is_empty()
            && self.initial_base.iter().all(|initial| {
                let state = initial.state();
                state.extents.is_empty()
                    && state.populations.len() == 1
                    && state.populations.get(population).is_some_and(|objects| {
                        objects
                            .keys()
                            .all(|key| keys.iter().any(|id| key.as_ref() == id))
                    })
            })
    }
}

pub(super) fn literal_targets_are_live(model: &NativeModelIr, fixed: Option<u64>) -> bool {
    use super::super::native_ir::{NativeExpression, NativeLiteral};

    let actions = model
        .operations
        .iter()
        .flat_map(|op| op.preconditions.iter().chain(&op.postconditions));
    for clause in model.invariants.iter().chain(actions) {
        for node in &clause.nodes {
            let NativeExpression::Literal(value) = &node.expression else {
                continue;
            };
            let mut literal = value;
            while let NativeLiteral::Some(inner) = literal {
                literal = inner;
            }
            if let NativeLiteral::ObjectIdentity(rank) = literal {
                let Some(target) = model.layout.references.get(*rank as usize) else {
                    return false;
                };
                let Some(mask) = fixed else {
                    return false;
                };
                if !model
                    .layout
                    .objects
                    .iter()
                    .enumerate()
                    .any(|(slot, object)| {
                        mask & (1u64 << slot) != 0 && object.contains_reference(target)
                    })
                {
                    return false;
                }
            }
        }
    }
    true
}

pub(super) fn active(row: RowRef<'_>, presence: usize) -> Result<bool, ExpansionFailure> {
    Ok(read_packed_bits(row.bytes(), presence, 1).ok_or_else(|| stop(BROKEN))? != 0)
}

pub(super) fn live_mask(model: &NativeModelIr, row: RowRef<'_>) -> Result<u64, ExpansionFailure> {
    let mut live = 0u64;
    for (index, object) in model.layout.objects.iter().enumerate() {
        if active(row, object.presence_bit)? {
            live |= 1u64.checked_shl(index as u32).ok_or_else(|| stop(BROKEN))?;
        }
    }
    Ok(live)
}

impl super::BorrowedRelation<'_, '_> {
    pub(super) fn live_positions(
        &self,
        action: &super::bind::Action,
        mut positions: std::ops::Range<usize>,
        row: RowRef<'_>,
    ) -> Result<std::ops::Range<usize>, ExpansionFailure> {
        if let Some(frame) = &action.membership {
            let base = positions.start - (positions.start - action.positions.start) % action.width;
            positions.end = positions.end.min(base + frame.count(row)?);
        }
        Ok(positions)
    }
}

struct Slot {
    object: usize,
    reference: usize,
    presence: usize,
    delete: bool,
    create: bool,
}

pub(super) struct Membership {
    slots: Vec<Slot>,
    creation_order: Vec<usize>,
    receiver: usize,
    fields: Vec<Domain>,
    variants: usize,
    width: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Selection {
    pub(super) removed: u64,
    pub(super) created: u64,
    field_rank: usize,
    field_count: usize,
}

impl Membership {
    #[implements("FR-120-AC-3", "FR-1097-AC-9")]
    pub(super) fn bind(
        ir: &NativeModelIr,
        operation: &NativeOperation,
        receiver: usize,
    ) -> Option<Self> {
        let objects = &ir.layout.objects;
        if objects.len() > 64 || receiver >= objects.len() || !ir.homogeneous_scalar_receivers() {
            return None;
        }
        let mut slots = Vec::new();
        slots.try_reserve_exact(objects.len()).ok()?;
        for (object, layout) in objects.iter().enumerate() {
            slots.push(Slot {
                object,
                reference: ir
                    .layout
                    .references
                    .iter()
                    .position(|r| layout.contains_reference(r))?,
                presence: layout.presence_bit,
                delete: false,
                create: false,
            });
        }
        for item in &operation.frame {
            match item {
                NativeFrameAction::DeleteMatchingType {
                    object: NativeFrameObject::Fixed(index),
                    types,
                    receiver: by_receiver,
                    arguments,
                    ..
                } if arguments.is_empty() => {
                    let slot = slots.get_mut(*index as usize)?;
                    let variant = &objects[slot.object].variants[0];
                    slot.delete = (*by_receiver && slot.object == receiver)
                        || types.iter().any(|ty| variant.conforms_to.contains(ty));
                }
                NativeFrameAction::Create {
                    population,
                    object,
                    variants,
                    ..
                } => {
                    let slot = slots.get_mut(*object as usize)?;
                    let layout = &objects[slot.object];
                    let variant = &layout.variants[0];
                    let [created] = variants.as_slice() else {
                        return None;
                    };
                    if population != &layout.identity.population
                        || created.declaration != variant.declaration
                        || created.fields.len() != variant.fields.len()
                        || !created.fields.iter().zip(&variant.fields).all(|(a, b)| {
                            a.field == b.index && a.domain == b.domain && !a.optional && !b.optional
                        })
                    {
                        return None;
                    }
                    slot.create = slot.object != receiver;
                }
                _ => return None,
            }
        }

        slots.sort_unstable_by_key(|slot| &objects[slot.object].identity);
        let mut fields = Vec::new();
        let mut variants = 1usize;
        if slots.iter().any(|s| s.create) {
            let schema = &objects[receiver].variants[0].fields;
            fields.try_reserve_exact(schema.len()).ok()?;
            for field in schema {
                let domain = Domain::bind(&field.domain)?;
                variants = variants.checked_mul(domain.count()?)?;
                fields.push(domain);
            }
        }
        let width = slots.iter().try_fold(1usize, |total, slot| {
            let choices = if slot.create {
                variants.checked_add(1)?
            } else {
                1 + usize::from(slot.delete)
            };
            total.checked_mul(choices)
        })?;
        Some(Self {
            slots,
            creation_order: Vec::new(),
            receiver,
            fields,
            variants,
            width,
        })
    }

    pub(super) fn width(&self) -> usize {
        self.width
    }

    #[implements("FR-120-AC-3", "FR-1097-AC-9")]
    pub(super) fn updates<'a>(
        &self,
        model: &'a NativeModelIr,
        choice: &Selection,
        values: &'a mut Vec<FieldValue>,
        eval: &EvalContext<'_>,
    ) -> Result<Vec<RowUpdate<'a>>, ExpansionFailure> {
        let field_count = (choice.created.count_ones() as usize)
            .checked_mul(self.fields.len())
            .ok_or_else(|| stop(BROKEN))?;
        let updates = field_count
            .checked_add((choice.created | choice.removed).count_ones() as usize)
            .ok_or_else(|| stop(BROKEN))?;
        values.clear();
        values.try_reserve(field_count).map_err(|_| {
            ExpansionFailure::allocation(
                field_count.saturating_mul(std::mem::size_of::<FieldValue>()),
            )
        })?;
        self.visit_fields(choice, |object, field, domain, value| {
            let ty = &model.layout.objects[object].variants[0].fields[field].domain;
            values.push(domain.field_value(value, ty, eval)?);
            Ok(())
        })?;
        let mut effects = Vec::new();
        effects.try_reserve_exact(updates).map_err(|_| {
            ExpansionFailure::allocation(
                updates.saturating_mul(std::mem::size_of::<RowUpdate<'_>>()),
            )
        })?;
        let mut supplied = values.iter();
        for slot in &self.slots {
            let bit = 1 << slot.object;
            let layout = &model.layout.objects[slot.object];
            let population = &layout.identity.population;
            let object = &model.layout.references[slot.reference].reference;
            if choice.removed & bit != 0 {
                effects.push(RowUpdate::Remove { population, object });
            } else if choice.created & bit != 0 {
                effects.push(RowUpdate::Create { population, object });
                for field in &layout.variants[0].fields {
                    effects.push(RowUpdate::Field {
                        population,
                        object,
                        field: &field.declaration,
                        value: supplied.next().ok_or_else(|| stop(BROKEN))?,
                    });
                }
            }
        }
        Ok(effects)
    }

    fn present(&self, row: RowRef<'_>) -> Result<u64, ExpansionFailure> {
        let mut live = 0;
        for slot in &self.slots {
            if read_packed_bits(row.bytes(), slot.presence, 1).ok_or_else(|| stop(BROKEN))? != 0 {
                live |= 1 << slot.object;
            }
        }
        Ok(live)
    }

    pub(super) fn count(&self, row: RowRef<'_>) -> Result<usize, ExpansionFailure> {
        Ok(self.choices(self.present(row)?))
    }

    // Each factor is bounded by the corresponding checked width factor.
    fn choices(&self, live: u64) -> usize {
        if live & (1 << self.receiver) == 0 {
            return 0;
        }
        self.slots
            .iter()
            .map(|slot| {
                if live & (1 << slot.object) != 0 {
                    1 + usize::from(slot.delete)
                } else if slot.create {
                    1 + self.variants
                } else {
                    1
                }
            })
            .product()
    }

    pub(super) fn select(
        &self,
        row: RowRef<'_>,
        rank: usize,
    ) -> Result<Selection, ExpansionFailure> {
        self.unrank(self.present(row)?, rank)
            .ok_or_else(|| stop(BROKEN))
    }

    // Deletions are the outer odometer. For each creation digit, the block
    // without this member is followed by a block with its field dimensions.
    // Only after choosing every member is the residual rank a field rank.
    fn unrank(&self, live: u64, mut rank: usize) -> Option<Selection> {
        let mut count = self.choices(live);
        if rank >= count {
            return None;
        }
        let mut removed = 0;
        let mut created = 0;
        for slot in &self.slots {
            let bit = 1 << slot.object;
            if slot.delete && live & bit != 0 {
                count /= 2;
                if rank >= count {
                    removed |= bit;
                    rank -= count;
                }
            }
        }
        for &index in &self.creation_order {
            let slot = &self.slots[index];
            let bit = 1 << slot.object;
            if slot.create && live & bit == 0 {
                count /= 1 + self.variants;
                if rank >= count {
                    created |= bit;
                    rank -= count;
                    count *= self.variants;
                }
            }
        }
        Some(Selection {
            removed,
            created,
            field_rank: rank,
            field_count: count,
        })
    }

    pub(super) fn visit_fields(
        &self,
        selection: &Selection,
        mut emit: impl FnMut(usize, usize, Domain, i128) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let mut stride = selection.field_count;
        for slot in &self.slots {
            if selection.created & (1 << slot.object) == 0 {
                continue;
            }
            for (index, domain) in self.fields.iter().copied().enumerate() {
                let count = domain.count().ok_or_else(|| stop(BROKEN))?;
                stride /= count;
                let rank = (selection.field_rank / stride) % count;
                emit(
                    slot.object,
                    index,
                    domain,
                    domain.decode(rank as u128).ok_or_else(|| stop(BROKEN))?,
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-120-AC-3", "FR-1097-AC-9")]
    fn delete_then_create_then_fields_in_key_order_without_reusing_deleted_keys() {
        // Canonical key order differs from physical slot order.
        let frame = Membership {
            creation_order: vec![0, 1, 2],
            slots: [2, 1, 0]
                .into_iter()
                .map(|object| Slot {
                    object,
                    reference: object,
                    presence: object,
                    delete: true,
                    create: object != 1,
                })
                .collect(),
            receiver: 1,
            fields: vec![Domain::Boolean],
            variants: 2,
            width: 18,
        };
        assert_eq!(frame.choices(0b101), 0);
        assert_eq!(frame.choices(0b010), 18);
        let expected = [
            (0, vec![]),
            (1, vec![(0, 0)]),
            (1, vec![(0, 1)]),
            (4, vec![(2, 0)]),
            (4, vec![(2, 1)]),
            (5, vec![(2, 0), (0, 0)]),
            (5, vec![(2, 0), (0, 1)]),
            (5, vec![(2, 1), (0, 0)]),
            (5, vec![(2, 1), (0, 1)]),
        ];
        for rank in 0..18 {
            let choice = frame.unrank(0b010, rank).unwrap();
            assert_eq!(choice.removed, if rank < 9 { 0 } else { 2 });
            let mut actual = Vec::new();
            frame
                .visit_fields(&choice, |object, _, _, value| {
                    actual.push((object, value));
                    Ok(())
                })
                .unwrap();
            assert_eq!(&(choice.created, actual), &expected[rank % 9]);
        }
        assert!(frame.unrank(0b010, 18).is_none());
    }
}
