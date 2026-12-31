// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower the checked frame once for all receiver slots of an application.

use std::ops::Deref;

use ix_trace_rs::implements;

use super::super::super::packed::checked_type_has_references;
use super::*;

#[cfg(test)]
mod tests;

pub(super) struct LoweredFrame<'s> {
    types: Vec<FrameType<'s>>,
    delete_receiver: bool,
    delete_arguments: Vec<usize>,
    pub(super) narrow: bool,
}

pub(super) struct FrameType<'s> {
    key: &'s DeclarationKey,
    pub(super) delete: bool,
    fields: Vec<FrameField<'s>>,
}

pub(super) struct FrameField<'s> {
    pub(super) field: &'s StateField,
    initialize: bool,
    modify: bool,
    modify_receiver: bool,
    domain: FieldDomain,
}

enum FieldDomain {
    Fixed(Domain),
    Live,
    Solved,
}

pub(super) enum FrameDomain<'a> {
    Fixed(&'a Domain),
    Selected(Domain),
}

impl Deref for FrameDomain<'_> {
    type Target = Domain;

    fn deref(&self) -> &Domain {
        match self {
            Self::Fixed(domain) => domain,
            Self::Selected(domain) => domain,
        }
    }
}

impl<'s> LoweredFrame<'s> {
    #[implements("FR-1070-AC-1", "FR-1097-AC-9", "FR-120-AC-44")]
    pub(super) fn compile<'m: 's>(
        system: &'s ModelSystem<'m>,
        application: &'s Application<'s>,
        receiver_type: &DeclarationKey,
        references: &[ObjectReference],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        let effect = application.declaration.effect();
        let creatable = system
            .creatable_types(effect, ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)?;
        let delete_types = try_collect(
            effect
                .deletes
                .iter()
                .filter_map(|key| system.model.type_identity(key)),
        )?;
        let delete_arguments = try_collect(
            application
                .declaration
                .parameters()
                .iter()
                .enumerate()
                .filter_map(|(slot, (name, _))| {
                    effect.deletes_arguments.contains(name).then_some(slot)
                }),
        )?;
        let narrow = !application.clauses.post.is_empty() && frames::can_narrow(effect);
        let mut types = Vec::new();
        for (key, fields) in &system.fields {
            let Some(reference) = references
                .iter()
                .find(|reference| system.type_key_of(reference) == Some(key))
            else {
                continue;
            };
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let mut delete = false;
            for target in &delete_types {
                if system
                    .types
                    .conforms(reference.object_type(), target, ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?
                {
                    delete = true;
                    break;
                }
            }
            let initialize = creatable.contains(key);
            let mut writes = Vec::new();
            for field in fields.iter() {
                let modify = effect.modifies.contains(&field.key);
                let modify_receiver =
                    key == receiver_type && effect.receiver_modifies.contains(&field.key);
                if !(initialize || modify || modify_receiver) {
                    continue;
                }
                let domain = match system.field_domain(key, field, references, ctx)? {
                    None if narrow && frames::can_solve_without_domain(field) => {
                        FieldDomain::Solved
                    }
                    None => return Ok(None),
                    Some(_)
                        if checked_type_has_references(
                            &field.value_type,
                            system.types,
                            ctx.bounds(),
                        )
                        .map_err(read_failure)? =>
                    {
                        FieldDomain::Live
                    }
                    Some(domain) => FieldDomain::Fixed(domain),
                };
                writes
                    .try_reserve(1)
                    .map_err(|_| allocation::<FrameField<'s>>())?;
                writes.push(FrameField {
                    field,
                    initialize,
                    modify,
                    modify_receiver,
                    domain,
                });
            }
            types
                .try_reserve(1)
                .map_err(|_| allocation::<FrameType<'s>>())?;
            types.push(FrameType {
                key,
                delete,
                fields: writes,
            });
        }
        Ok(Some(Self {
            types,
            delete_receiver: effect.deletes_receiver,
            delete_arguments,
            narrow,
        }))
    }

    pub(super) fn for_type(
        &self,
        key: &DeclarationKey,
    ) -> Result<&FrameType<'s>, ExpansionFailure> {
        let index = self
            .types
            .binary_search_by(|entry| entry.key.cmp(key))
            .map_err(|_| stop(BROKEN))?;
        Ok(&self.types[index])
    }

    pub(super) fn deletes_selected(
        &self,
        receiver: bool,
        reference: &ObjectReference,
        arguments: &[(String, Value)],
    ) -> bool {
        (receiver && self.delete_receiver)
            || self.delete_arguments.iter().any(|&slot| {
                matches!(arguments.get(slot), Some((_, Value::Reference(bound))) if bound == reference)
            })
    }
}

impl<'s> FrameType<'s> {
    pub(super) fn writes(
        &self,
        created: bool,
        receiver: bool,
    ) -> impl Iterator<Item = &FrameField<'s>> {
        self.fields.iter().filter(move |field| {
            (created && field.initialize) || field.modify || (receiver && field.modify_receiver)
        })
    }
}

impl FrameField<'_> {
    pub(super) fn bind<'a>(
        &'a self,
        system: &ModelSystem<'_>,
        key: &DeclarationKey,
        references: &[ObjectReference],
        targets: Option<&frames::FieldTargets>,
        created: bool,
        scope: &frames::NarrowScope<'_, '_, '_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<(FrameDomain<'a>, Option<frames::Allowed>), ExpansionFailure> {
        let domain = match &self.domain {
            FieldDomain::Fixed(domain) => {
                let allowed = frames::allowed_write(domain, self.field, targets, created, scope)?;
                return Ok((FrameDomain::Fixed(domain), allowed));
            }
            FieldDomain::Live => system.field_domain(key, self.field, references, ctx)?,
            FieldDomain::Solved => None,
        };
        let (domain, allowed) = frames::narrow_write(domain, self.field, targets, created, scope)?;
        Ok((FrameDomain::Selected(domain), allowed))
    }
}
