// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower the checked frame once for all receiver slots of an application.

use std::ops::Deref;

use ix_trace_rs::implements;

use super::super::super::domain::Space;
pub(super) use super::super::super::native_ir::NativeIrUnsupported as Unsupported;
use super::super::super::native_ir::{NativeIrNodeIdentity, NativeSourceLocus};
use super::super::super::packed::checked_type_has_references;
use super::*;
use crate::simulation::runtime_contract::RowLayoutError;
use crate::value::action_frame::{
    self, FrameComparison, FrameOperand, FrameScalar, TotalFrameAlternatives,
};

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

pub(super) fn check_effects(
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), NativeIrExportError<ExpansionFailure>> {
    for application in system.applications.values().flatten() {
        for position in 0..application.declaration.parameters().len() {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            if system
                .probabilistic
                .support(application.declaring.clone(), &application.name, position)
                .is_some()
            {
                return Err(refusal(
                    application,
                    &application.key,
                    Unsupported::ProbabilisticEffect,
                ));
            }
        }
    }
    Ok(())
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
    Fixed(super::rank_domain::FixedDomain),
    Live,
}

pub(super) enum FrameDomain<'a> {
    Fixed(&'a super::rank_domain::FixedDomain),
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
                    None => {
                        let kind = match loan_payload_type(&field.value_type) {
                            ValueType::Float(ty)
                                if ty.width() == filament_exact::IeeeWidth::Binary32 =>
                            {
                                Unsupported::Binary32
                            }
                            ValueType::Decimal(_) => Unsupported::ValueShape,
                            _ => Unsupported::RequiresExplicitBound,
                        };
                        return Err(refusal(application, &field.key, kind));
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
                    Some(domain) => {
                        FieldDomain::Fixed(super::rank_domain::FixedDomain::new(domain, ctx)?)
                    }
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
    if !loan_type(ty, true) {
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
        package_result_constants(system, application, ty, ctx)?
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

fn package_result_constants(
    system: &ModelSystem<'_>,
    application: &Application<'_>,
    result_type: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<Option<frames::CandidateValues>, NativeIrExportError<ExpansionFailure>> {
    use crate::value::plan_nodes::ReaderNode;

    let Some(owner) = system.original_package_owner else {
        return Ok(None);
    };
    for &index in &application.clauses.post {
        let entry = &system.clauses.postconditions[index];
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
                crate::value::selection_stop(&failure)
                    .map(ExpansionFailure::from_stop)
                    .map_or_else(
                        || clause_refusal(application, entry),
                        NativeIrExportError::Model,
                    )
            })?;
        let Some((_, slot)) = clause
            .parameters()
            .iter()
            .find(|(name, _)| name == "result")
        else {
            continue;
        };
        if let Some(values) = frames::finite_result_conjunct(
            ReaderNode::root(clause.projection()),
            *slot,
            result_type,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(ExpansionFailure::from_stop)?
        {
            return Ok(Some(values));
        }
    }
    Ok(None)
}

fn clause_refusal(
    application: &Application<'_>,
    entry: &super::super::super::ClauseInfo,
) -> NativeIrExportError<ExpansionFailure> {
    NativeIrExportError::Unsupported {
        kind: Unsupported::OperationResult,
        locus: NativeSourceLocus {
            declaration: application.key.clone(),
            node: NativeIrNodeIdentity::Clause(entry.identity.clone()),
            artifact_id: None,
            coordinates: None,
        },
    }
}

fn compile_alternatives(
    system: &ModelSystem<'_>,
    post: &[usize],
    ctx: &EvalContext<'_>,
) -> Result<Option<TotalFrameAlternatives>, ExpansionFailure> {
    let mut operation = None;
    for index in post {
        let entry = &system.clauses.postconditions[*index];
        let Some(clause) = compile_clause_alternatives(system, entry, ctx)? else {
            return Ok(None);
        };
        operation = if let Some(previous) = operation {
            let Some(joined) = TotalFrameAlternatives::and(previous, clause, ctx.bounds())
                .map_err(ExpansionFailure::from_stop)?
            else {
                return Ok(None);
            };
            Some(joined)
        } else {
            Some(clause)
        };
    }
    Ok(operation)
}

fn compile_clause_alternatives(
    system: &ModelSystem<'_>,
    entry: &super::super::super::ClauseInfo,
    ctx: &EvalContext<'_>,
) -> Result<Option<TotalFrameAlternatives>, ExpansionFailure> {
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

#[derive(Default)]
pub(super) struct FrameArmScratch {
    bindings: Scratch<BoundOperand>,
    anchors: Scratch<Option<FrameScalar>>,
    ranks: Scratch<(usize, u128)>,
    arm_ends: Scratch<usize>,
}

impl FrameArmScratch {
    pub(super) fn resident_bytes(&self) -> u128 {
        u128::from(self.bindings.retained_bytes())
            + u128::from(self.anchors.retained_bytes())
            + u128::from(self.ranks.retained_bytes())
            + u128::from(self.arm_ends.retained_bytes())
    }

    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn reserve(
        &mut self,
        plan: &PreparedFrameArms<'_>,
        ctx: &EvalContext<'_>,
        mut admit: impl FnMut(u128) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        fn grow<T>(
            buffer: &mut Scratch<T>,
            needed: usize,
            ctx: &EvalContext<'_>,
            live: &mut u128,
            admit: &mut impl FnMut(u128) -> Result<(), ExpansionFailure>,
        ) -> Result<(), ExpansionFailure> {
            let original = u128::from(buffer.retained_bytes());
            let result = buffer.reserve_admitted(needed, ctx, |new| admit(*live + u128::from(new)));
            let retained = u128::from(buffer.retained_bytes());
            *live = *live - original + retained;
            result?;
            if retained != original {
                admit(*live)?;
            }
            Ok(())
        }
        let mut live = self.resident_bytes();
        grow(
            &mut self.bindings,
            plan.max_operands,
            ctx,
            &mut live,
            &mut admit,
        )?;
        grow(
            &mut self.anchors,
            plan.max_operands,
            ctx,
            &mut live,
            &mut admit,
        )?;
        grow(&mut self.ranks, plan.max_ranks, ctx, &mut live, &mut admit)?;
        grow(
            &mut self.arm_ends,
            plan.arms.len(),
            ctx,
            &mut live,
            &mut admit,
        )
    }
}

pub(super) struct ArmRanks<'a> {
    ranks: &'a [(usize, u128)],
    arm_ends: &'a [usize],
}

impl ArmRanks<'_> {
    pub(super) fn admits(&self, ranks: &FrameRanks<'_>) -> bool {
        let mut start = 0;
        self.arm_ends.iter().any(|&end| {
            let arm = &self.ranks[start..end];
            start = end;
            arm.iter()
                .all(|&(slot, expected)| ranks.digit(slot) == expected)
        })
    }
}

#[derive(Clone, Copy)]
enum BoundOperand {
    Frozen(FrameScalar),
    Write(usize),
}

pub(super) struct PreparedFrameArms<'s> {
    arms: Vec<PreparedFrameArm<'s>>,
    max_operands: usize,
    max_ranks: usize,
}

struct PreparedFrameArm<'s> {
    operands: Vec<PreparedFrameOperand<'s>>,
    components: Vec<usize>,
    tests: Vec<PreparedFrameTest>,
}

struct PreparedFrameTest {
    left: usize,
    right: usize,
    comparison: FrameComparison,
}

enum PreparedFrameOperand<'s> {
    Literal(FrameScalar),
    Argument(usize),
    Field {
        field: &'s StateField,
        row_field: Result<fsl_eval_kernel::row_view::RowField, RowLayoutError>,
        post: bool,
    },
    Unresolved,
}

impl PreparedFrameOperand<'_> {
    fn post_field(&self) -> Option<&StateField> {
        match self {
            Self::Field {
                field, post: true, ..
            } => Some(field),
            _ => None,
        }
    }
}

fn component(parents: &[usize], mut operand: usize) -> usize {
    while parents[operand] != operand {
        operand = parents[operand];
    }
    operand
}

impl<'s> PreparedFrameArms<'s> {
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub(super) fn bind(
        alternatives: &TotalFrameAlternatives,
        system: &'s ModelSystem<'_>,
        layout: &PackedLayout,
        population: &DeclarationKey,
        receiver: &ObjectReference,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let bind_operand = |operand: &FrameOperand| match operand {
            FrameOperand::Literal(value) => PreparedFrameOperand::Literal(*value),
            FrameOperand::Argument(slot) => PreparedFrameOperand::Argument(*slot),
            FrameOperand::Parent(declaration) | FrameOperand::Post(declaration) => {
                let Some(field) = frames::resolve_target_field(
                    system,
                    receiver,
                    &crate::value::PostField {
                        argument: None,
                        declaration: declaration.clone(),
                    },
                ) else {
                    return PreparedFrameOperand::Unresolved;
                };
                let row_field = layout
                    .field_id(population, receiver, &field.key)
                    .and_then(|id| layout.field(id));
                PreparedFrameOperand::Field {
                    field,
                    row_field,
                    post: matches!(operand, FrameOperand::Post(_)),
                }
            }
        };
        let mut plan = Self {
            arms: Vec::new(),
            max_operands: 0,
            max_ranks: 0,
        };
        plan.arms
            .try_reserve_exact(alternatives.0.len())
            .map_err(|_| allocation::<PreparedFrameArm<'_>>())?;
        for arm in &alternatives.0 {
            let mut prepared = PreparedFrameArm {
                operands: Vec::new(),
                components: Vec::new(),
                tests: Vec::new(),
            };
            prepared
                .tests
                .try_reserve_exact(arm.len())
                .map_err(|_| allocation::<PreparedFrameTest>())?;
            for test in arm {
                ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                let left = prepared.add_operand(bind_operand(&test.left))?;
                let right = prepared.add_operand(bind_operand(&test.right))?;
                if matches!(test.comparison, FrameComparison::Equal(true)) {
                    let left = component(&prepared.components, left);
                    let right = component(&prepared.components, right);
                    prepared.components[right] = left;
                } else {
                    prepared.tests.push(PreparedFrameTest {
                        left,
                        right,
                        comparison: test.comparison,
                    });
                }
            }
            for operand in 0..prepared.components.len() {
                prepared.components[operand] = component(&prepared.components, operand);
            }
            plan.max_operands = plan.max_operands.max(prepared.operands.len());
            let writes = prepared
                .operands
                .iter()
                .filter(|operand| operand.post_field().is_some())
                .count();
            plan.max_ranks = plan
                .max_ranks
                .checked_add(writes)
                .ok_or_else(allocation::<(usize, u128)>)?;
            plan.arms.push(prepared);
        }
        Ok(plan)
    }
}

impl<'s> PreparedFrameArm<'s> {
    fn add_operand(
        &mut self,
        operand: PreparedFrameOperand<'s>,
    ) -> Result<usize, ExpansionFailure> {
        if let Some(field) = operand.post_field() {
            if let Some(index) = self.operands.iter().position(|existing| {
                existing
                    .post_field()
                    .is_some_and(|existing| existing.key == field.key)
            }) {
                return Ok(index);
            }
        }
        let index = self.operands.len();
        self.operands
            .try_reserve(1)
            .map_err(|_| allocation::<PreparedFrameOperand<'_>>())?;
        self.components
            .try_reserve(1)
            .map_err(|_| allocation::<usize>())?;
        self.operands.push(operand);
        self.components.push(index);
        Ok(index)
    }
}

// Resolve a whole arm against the immutable predecessor and the actual
// frame domains. An unsupported operand leaves the original frame intact.
// A false arm contributes no ranks, and equal arms cannot duplicate a rank.
#[implements("FR-1070-AC-1", "FR-1097-AC-9")]
pub(super) fn solve_arms<'a>(
    alternatives: &PreparedFrameArms<'_>,
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    parent: RowRef<'_>,
    invocation: &Invocation<'_>,
    frame: &Frame<'_>,
    scratch: &'a mut FrameArmScratch,
    ctx: &EvalContext<'_>,
) -> Result<Option<ArmRanks<'a>>, ExpansionFailure> {
    let action = invocation.action;
    let read_parent = |field: &fsl_eval_kernel::row_view::RowField| -> Result<_, ExpansionFailure> {
        Ok(match layout.read(parent, field).map_err(read_failure)? {
            ValueRef::Bool(value) => Some(FrameScalar::Boolean(value)),
            ValueRef::BoundedInteger { lower, offset } => lower
                .to_i128()
                .and_then(|lower| lower.checked_add(i128::from(offset)))
                .map(FrameScalar::Integer),
            ValueRef::Enumeration { ordinal, .. } => {
                u32::try_from(ordinal).ok().map(FrameScalar::Enumeration)
            }
            ValueRef::Binary64Bits(bits) => Some(FrameScalar::Binary64(bits)),
            _ => None,
        })
    };
    let bind =
        |operand: &PreparedFrameOperand<'_>| -> Result<Option<BoundOperand>, ExpansionFailure> {
            let frozen = match operand {
                PreparedFrameOperand::Literal(value) => Some(*value),
                PreparedFrameOperand::Argument(slot) => invocation
                    .arguments
                    .get(*slot)
                    .and_then(|(_, value)| FrameScalar::from_value(value)),
                PreparedFrameOperand::Unresolved => return Ok(None),
                PreparedFrameOperand::Field {
                    field,
                    row_field,
                    post,
                } => {
                    if *post {
                        if let Some(slot) = frame.dimensions.iter().position(|dimension| {
                            *dimension.member.0 == action.population
                                && *dimension.member.1 == action.receiver
                                && dimension.field.key == field.key
                        }) {
                            if field.optional {
                                return Ok(None);
                            }
                            return Ok(Some(BoundOperand::Write(slot)));
                        }
                    }
                    // A post write may have used the frame dimension above without
                    // reading a predecessor field. Surface the layout refusal only
                    // at the original read site.
                    read_parent(
                        row_field
                            .as_ref()
                            .map_err(|error| read_failure(error.clone()))?,
                    )?
                }
            };
            Ok(frozen.map(BoundOperand::Frozen))
        };
    // Membership-preserving frames can reject ranks without opening C1
    // when every reference-bearing field survives unchanged.
    if layout.has_reference_fields() {
        for dimension in frame.dimensions.iter() {
            if checked_type_has_references(&dimension.field.value_type, system.types, ctx.bounds())
                .map_err(read_failure)?
            {
                return Ok(None);
            }
        }
    }
    scratch.reserve(alternatives, ctx, |_| Ok(()))?;
    scratch.arm_ends.clear();
    let mut rank_end = 0;
    'arms: for arm in &alternatives.arms {
        scratch.bindings.clear();
        for operand in &arm.operands {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let Some(value) = bind(operand)? else {
                return Ok(None);
            };
            scratch.bindings.push(value, ctx)?;
        }
        scratch.anchors.resize(arm.operands.len(), None, ctx)?;
        scratch.anchors.as_mut_slice().fill(None);
        for (&operand, &component) in scratch.bindings.iter().zip(&arm.components) {
            if let BoundOperand::Frozen(value) = operand {
                let anchor = &mut scratch.anchors.as_mut_slice()[component];
                if anchor.is_some_and(|existing| existing != value) {
                    continue 'arms;
                }
                *anchor = Some(value);
            }
        }
        // Unanchored components stay residual at their original ranks. The
        // originating clauses still validate the complete selected frame.
        for test in &arm.tests {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let left = scratch.anchors[arm.components[test.left]];
            let right = scratch.anchors[arm.components[test.right]];
            if let (Some(left), Some(right)) = (left, right) {
                match test.comparison.accepts(left, right) {
                    Some(false) => continue 'arms,
                    Some(true) => {}
                    None => return Ok(None),
                }
            }
        }
        let mut arm_end = rank_end;
        for (&operand, &component) in scratch.bindings.iter().zip(&arm.components) {
            let (BoundOperand::Write(slot), Some(value)) = (operand, scratch.anchors[component])
            else {
                continue;
            };
            let dimension = &frame.dimensions[slot];
            let domain_rank = match (&*dimension.values, value) {
                (Domain::Boolean, FrameScalar::Boolean(value)) => u128::from(value),
                (Domain::Binary64, FrameScalar::Binary64(bits)) => u128::from(bits),
                (Domain::Int { lower, len }, FrameScalar::Integer(value)) => {
                    let Some(lower) = lower.to_i128() else {
                        return Ok(None);
                    };
                    if value < lower || value.abs_diff(lower) >= *len {
                        continue 'arms;
                    }
                    value.abs_diff(lower)
                }
                (Domain::Listed(values), value) => {
                    let Some(index) = values
                        .iter()
                        .position(|candidate| FrameScalar::from_value(candidate) == Some(value))
                    else {
                        continue 'arms;
                    };
                    index as u128
                }
                (Domain::Space(space), FrameScalar::Enumeration(rank)) => {
                    let Space::Enum(values) = &**space else {
                        return Ok(None);
                    };
                    let Some(index) = values.iter().position(|candidate| {
                        FrameScalar::from_value(candidate) == Some(FrameScalar::Enumeration(rank))
                    }) else {
                        continue 'arms;
                    };
                    index as u128
                }
                _ => return Ok(None),
            };
            let rank = match &dimension.allowed {
                frames::Allowed::All => Some(domain_rank),
                frames::Allowed::Range { start, len } => {
                    domain_rank.checked_sub(*start).filter(|rank| rank < len)
                }
                frames::Allowed::Listed(ranks) => ranks
                    .iter()
                    .position(|rank| *rank == domain_rank)
                    .map(|rank| rank as u128),
            };
            let Some(rank) = rank.filter(|rank| *rank < frame.radices[slot]) else {
                continue 'arms;
            };
            if arm_end == scratch.ranks.len() {
                scratch.ranks.push((slot, rank), ctx)?;
            } else {
                scratch.ranks.as_mut_slice()[arm_end] = (slot, rank);
            }
            arm_end += 1;
        }
        scratch.arm_ends.push(arm_end, ctx)?;
        rank_end = arm_end;
    }
    Ok(Some(ArmRanks {
        ranks: &scratch.ranks[..rank_end],
        arm_ends: &scratch.arm_ends,
    }))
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
        };
        let (domain, allowed) = frames::narrow_write(domain, self.field, targets, created, scope)?;
        Ok((FrameDomain::Selected(domain), allowed))
    }
}
