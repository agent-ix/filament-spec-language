// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower the checked frame once for all receiver slots of an application.

use std::ops::Deref;

use ix_trace_rs::implements;

pub(super) use super::super::super::native_ir::NativeIrUnsupported as Unsupported;
use super::super::super::native_ir::{NativeIrNodeIdentity, NativeSourceLocus};
use super::super::super::packed::checked_type_has_references;
use super::*;
use crate::value::action_frame::{self, FrameOperand, FrameScalar, TotalFrameAlternatives};

#[cfg(test)]
mod surface_tests;
#[cfg(test)]
mod tests;

pub(super) struct LoweredFrame<'s> {
    types: Vec<FrameType<'s>>,
    delete_receiver: bool,
    delete_arguments: Vec<usize>,
    pub(super) narrow: bool,
    pub(super) alternatives: Option<TotalFrameAlternatives>,
    pub(super) results: Option<frames::OrderedValues>,
}

pub(super) fn refusal(
    application: &Application<'_>,
    declaration: &DeclarationKey,
    kind: Unsupported,
) -> NativeIrExportError<ExpansionFailure> {
    NativeIrExportError::Unsupported {
        kind,
        locus: NativeSourceLocus {
            declaration: application.key.clone(),
            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
            artifact_id: None,
            coordinates: None,
        },
    }
}

pub(super) fn decline_binding<T>(
    system: &ModelSystem<'_>,
    application: &Application<'_>,
    parameter: Option<&str>,
    lowered: bool,
) -> Result<Option<T>, NativeIrExportError<ExpansionFailure>> {
    if !lowered {
        return Ok(None);
    }
    let declaration = parameter
        .and_then(|name| {
            system
                .model
                .operation_by_key(&application.key)?
                .parameters
                .iter()
                .find(|parameter| {
                    fsl_semantics::model::intake::member_identity_name(
                        &application.key.node,
                        &parameter.key.node,
                    ) == Some(name)
                })
        })
        .map_or(&application.key, |parameter| &parameter.key);
    Err(refusal(
        application,
        declaration,
        Unsupported::RequiresExplicitBound,
    ))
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, NativeIrExportError<ExpansionFailure>> {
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
        let alternatives = if narrow
            && application.clauses.ensures.is_empty()
            && application.declaration.result().is_none()
        {
            compile_alternatives(system, &application.clauses.post, ctx)?
        } else {
            None
        };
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
                let domain = match system.lowered_field_domain(key, field, references, ctx)? {
                    None if narrow && frames::can_solve_without_domain(field) => {
                        FieldDomain::Solved
                    }
                    None => {
                        return Err(refusal(
                            application,
                            &field.key,
                            Unsupported::RequiresExplicitBound,
                        ))
                    }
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
        let results = result_constants(system, application, references, ctx)?;
        Ok(Self {
            types,
            delete_receiver: effect.deletes_receiver,
            delete_arguments,
            narrow,
            alternatives,
            results,
        })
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

fn result_constants(
    system: &ModelSystem<'_>,
    application: &Application<'_>,
    references: &[ObjectReference],
    ctx: &mut EvalContext<'_>,
) -> Result<Option<frames::OrderedValues>, NativeIrExportError<ExpansionFailure>> {
    let Some(ty) = application.declaration.result() else {
        return Ok(None);
    };
    let unsupported = || refusal(application, &application.key, Unsupported::OperationResult);
    if !loan_type(ty) {
        return Err(unsupported());
    }
    if let Some(domain) = system.value_domain(ty, references, ctx)? {
        if domain.len(ctx).map_err(construction_stop)? <= frames::RESULT_ORDER_LIMIT {
            return Ok(None);
        }
    }
    let values = if let Some(package) = system.source_package() {
        system.finite_native_result_values(
            package,
            &application.declaring,
            &application.name,
            ty,
            ctx,
        )?
    } else {
        use super::super::super::PendingPackageForm;
        system
            .finite_package_result_values(&application.declaring, &application.name, ty, ctx)
            .map_err(|failure| match failure {
                PendingPackageForm::Stopped(record) => {
                    NativeIrExportError::Model(ExpansionFailure::Stopped(record))
                }
                PendingPackageForm::Allocation { requested_bytes } => {
                    NativeIrExportError::Model(ExpansionFailure::allocation(requested_bytes))
                }
                _ => unsupported(),
            })?
    };
    if let Some(values) = values {
        return Ok(Some(values.into_ordered(system.typing(), ctx)?));
    }
    if let Some(domain) = system.lowered_value_domain(ty, references, ctx)? {
        if domain.len(ctx).map_err(construction_stop)? <= frames::RESULT_ORDER_LIMIT {
            return Ok(None);
        }
    }
    Err(unsupported())
}

fn compile_alternatives(
    system: &ModelSystem<'_>,
    post: &[usize],
    ctx: &EvalContext<'_>,
) -> Result<Option<TotalFrameAlternatives>, ExpansionFailure> {
    let [index] = post else { return Ok(None) };
    let entry = &system.clauses.postconditions[*index];
    if let Some(owner) = system.original_package_owner {
        let clause = match owner.package().project_state_clause_with_types(
            &entry.identity,
            &entry.name,
            system.types,
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok(clause) => clause,
            Err(failure) => {
                return crate::value::selection_stop(&failure)
                    .map_or(Ok(None), |stop| Err(ExpansionFailure::from_stop(stop)));
            }
        };
        TotalFrameAlternatives::package(&clause, ctx.bounds()).map_err(ExpansionFailure::from_stop)
    } else {
        let Some(clause) = system
            .input
            .evaluator
            .state_clause(&entry.name)
            .filter(|clause| clause.identity() == &entry.identity)
        else {
            return Ok(None);
        };
        TotalFrameAlternatives::checked(clause, ctx.bounds()).map_err(ExpansionFailure::from_stop)
    }
}

// Resolve literal targets from the checked clauses themselves. The scalar
// export can decline a composite layout before it reaches those clauses.
#[implements("FR-1070-AC-2", "FR-1097-AC-9")]
pub(super) fn check_literal_roots(
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    root: &PackedModelState,
    ctx: &EvalContext<'_>,
) -> Result<(), NativeIrExportError<ExpansionFailure>> {
    let stable_members = system.single_initial_membership()
        && system.applications.values().flatten().all(|application| {
            let effect = application.declaration.effect();
            effect.deletes.is_empty()
                && !effect.deletes_receiver
                && effect.deletes_arguments.is_empty()
        });
    let row = root
        .row_view()
        .map_err(|_| NativeIrExportError::Model(stop(BROKEN)))?;
    let live = |object_type: &filament_exact::EffectiveId, identity: &[u8]| {
        if !stable_members {
            return Ok(false);
        }
        for (population, references) in layout.population_references() {
            for reference in references {
                if reference.object().as_str().as_bytes() == identity
                    && system
                        .types
                        .conforms(
                            reference.object_type(),
                            object_type,
                            ctx.bounds(),
                            ctx.builder(),
                        )
                        .map_err(ExpansionFailure::from_stop)?
                    && super::super::observation::active(layout, row, population, reference)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    };
    for entry in &system.input.state_clauses {
        let unsupported = || {
            let Some(declaration) = system.model.type_key(entry.context.clone()).cloned() else {
                return NativeIrExportError::UnrepresentableLayout;
            };
            NativeIrExportError::Unsupported {
                kind: Unsupported::Expression,
                locus: NativeSourceLocus {
                    declaration,
                    node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
                    artifact_id: None,
                    coordinates: None,
                },
            }
        };
        let admitted = if let Some(owner) = system.original_package_owner {
            let clause = owner
                .package()
                .project_state_clause_with_types(
                    &entry.identity,
                    &entry.name,
                    system.types,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|failure| {
                    crate::value::selection_stop(&failure).map_or_else(unsupported, |stop| {
                        NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                    })
                })?;
            action_frame::package_literals_live(&clause, ctx.bounds(), live)
        } else {
            let package = system.source_package().ok_or_else(unsupported)?;
            let graph = package.checked();
            let clause = graph
                .state_clause(&entry.name)
                .filter(|clause| clause.identity() == &entry.identity)
                .ok_or_else(unsupported)?;
            action_frame::checked_literals_live(graph, clause, ctx.bounds(), live)
        }
        .map_err(NativeIrExportError::Model)?;
        if !admitted {
            return Err(unsupported());
        }
    }
    Ok(())
}

pub(super) struct ArmRanks(Vec<Vec<(usize, u128)>>);

impl ArmRanks {
    pub(super) fn admits(&self, ranks: &FrameRanks<'_>) -> bool {
        self.0.iter().any(|arm| {
            arm.iter()
                .all(|&(slot, expected)| ranks.digit(slot) == expected)
        })
    }
}

// Resolve a whole arm against the immutable predecessor and the actual
// frame domains. An unsupported operand leaves the original frame intact.
// A false arm contributes no ranks, and equal arms cannot duplicate a rank.
#[implements("FR-1070-AC-1", "FR-1097-AC-9")]
pub(super) fn solve_arms(
    alternatives: &TotalFrameAlternatives,
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    parent: RowRef<'_>,
    invocation: &Invocation<'_>,
    frame: &Frame<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Option<ArmRanks>, ExpansionFailure> {
    let action = invocation.action;
    let resolve = |field: &filament_semantic_value::declaration::FieldRef| {
        frames::resolve_target_field(
            system,
            &action.receiver,
            &crate::value::PostField {
                argument: None,
                declaration: field.clone(),
            },
        )
    };
    let frozen = |operand: &FrameOperand| -> Result<Option<FrameScalar>, ExpansionFailure> {
        match operand {
            FrameOperand::Literal(value) => Ok(Some(*value)),
            FrameOperand::Argument(slot) => Ok(invocation
                .arguments
                .get(*slot)
                .and_then(|(_, value)| FrameScalar::from_value(value))),
            FrameOperand::Parent(field) => {
                let Some(field) = resolve(field) else {
                    return Ok(None);
                };
                let id = layout
                    .field_id(&action.population, &action.receiver, &field.key)
                    .map_err(read_failure)?;
                let field = layout.field(id).map_err(read_failure)?;
                Ok(match layout.read(parent, &field).map_err(read_failure)? {
                    ValueRef::Bool(value) => Some(FrameScalar::Boolean(value)),
                    ValueRef::BoundedInteger { lower, offset } => lower
                        .to_i128()
                        .and_then(|lower| lower.checked_add(i128::from(offset)))
                        .map(FrameScalar::Integer),
                    _ => None,
                })
            }
            FrameOperand::Post(_) => Ok(None),
        }
    };
    // Bypass C1 writes for rejected ranks only when all candidate writes are
    // fixed scalar fields on existing objects. A membership or reference
    // check could otherwise precede the postcondition's rejection.
    if layout.has_reference_fields()
        || frame.dimensions.iter().any(|dimension| {
            dimension.field.optional
                || !matches!(&*dimension.values, Domain::Boolean | Domain::Int { .. })
                || !matches!(dimension.allowed, frames::Allowed::All)
        })
    {
        return Ok(None);
    }
    let mut solved = Vec::new();
    'arms: for arm in &alternatives.0 {
        let mut ranks = Vec::new();
        for (left, right) in arm {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let (field, value) = match (left, right) {
                (FrameOperand::Post(field), operand) | (operand, FrameOperand::Post(field)) => {
                    (field, operand)
                }
                _ => {
                    let (Some(left), Some(right)) = (frozen(left)?, frozen(right)?) else {
                        return Ok(None);
                    };
                    if left != right {
                        continue 'arms;
                    }
                    continue;
                }
            };
            let Some(field) = resolve(field) else {
                return Ok(None);
            };
            let Some((slot, dimension)) =
                frame.dimensions.iter().enumerate().find(|(_, dimension)| {
                    *dimension.member.0 == action.population
                        && *dimension.member.1 == action.receiver
                        && dimension.field.key == field.key
                })
            else {
                return Ok(None);
            };
            let Some(value) = frozen(value)? else {
                return Ok(None);
            };
            let rank = match (&*dimension.values, value) {
                (Domain::Boolean, FrameScalar::Boolean(value)) => u128::from(value),
                (Domain::Int { lower, len }, FrameScalar::Integer(value)) => {
                    let Some(lower) = lower.to_i128() else {
                        return Ok(None);
                    };
                    if value < lower || value.abs_diff(lower) >= *len {
                        continue 'arms;
                    }
                    value.abs_diff(lower)
                }
                _ => return Ok(None),
            };
            ranks
                .try_reserve(1)
                .map_err(|_| allocation::<(usize, u128)>())?;
            ranks.push((slot, rank));
        }
        solved
            .try_reserve(1)
            .map_err(|_| allocation::<Vec<(usize, u128)>>())?;
        solved.push(ranks);
    }
    Ok(Some(ArmRanks(solved)))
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
            FieldDomain::Live => system.lowered_field_domain(key, self.field, references, ctx)?,
            FieldDomain::Solved => None,
        };
        let (domain, allowed) = frames::narrow_write(domain, self.field, targets, created, scope)?;
        Ok((FrameDomain::Selected(domain), allowed))
    }
}
