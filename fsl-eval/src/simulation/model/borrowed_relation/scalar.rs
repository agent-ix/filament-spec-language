// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lend scalar emissions through the same checked occurrence and field views
//! as every other C3 expansion. Only the provider enumerates the actions.

use super::super::{
    frames, native_scalar::supports_complete_scalar_plan, NativeCandidateMeter, NativeScalarAction,
    NativeScalarPlan, SelectedAnchor, StateClauseEntry,
};
use super::conditions::RegisterRange;
use super::{
    bind, issue_context, next_binding, stop, ActionKernel, ActionOccurrence, Arc, BorrowedRelation,
    EvalContext, ExpansionEvent, ExpansionFailure, ExpansionScratch, ExpansionSummary,
    ModelKeyExpansionError, ModelSimState, ModelSystem, NativeModelIr, NativeParentOrdinal,
    NativeRank, NativeRowOrdinal, ObservationContext, RowRef, StepRef, SuccessorSink,
    TransitionLabel, BROKEN,
};
use crate::simulation::runtime_contract::{BorrowedRelationKey, RowLayout};
use fsl_eval_kernel::row_view::RowSchema;
use ix_trace_rs::implements;

/// A prepared scalar plan and the checked actions in its canonical label order.
/// The scalar invariant route checks `plan().holds(word)` on first discovery,
/// before expansion. Only parents that passed this check may be expanded.
pub struct NativeScalarRelation<'a> {
    plan: Box<dyn NativeScalarPlan + 'a>,
    model: &'a NativeModelIr,
    owner: &'a Arc<()>,
    binding: u64,
    layout: triomphe::Arc<super::PackedLayout>,
    root_anchor: Option<SelectedAnchor>,
    claim: &'a StateClauseEntry,
    limit: u64,
    bound: Option<bind::Plan>,
}

impl bind::Plan {
    fn admits_all_live(&self, model: &NativeModelIr, row: RowRef<'_>) -> bool {
        let required = model
            .layout
            .objects
            .iter()
            .fold(0u64, |bits, _| (bits << 1) | 1);
        self.admits_row(model, row, Some(required))
    }
}

impl ModelSystem<'_> {
    /// Prepare a scalar producer for relation-bound discovery. A capability
    /// miss declines before any root or successor has been published.
    #[implements("FR-1097-AC-9", "FR-1070-AC-1")]
    pub fn native_scalar_relation(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<NativeScalarRelation<'_>>, ModelKeyExpansionError> {
        self.bind_scalar_relation(root, invariant, ctx, false)
    }

    pub(in crate::simulation::model) fn native_scalar_relation_ordered(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<NativeScalarRelation<'_>>, ModelKeyExpansionError> {
        self.bind_scalar_relation(root, invariant, ctx, true)
    }

    fn bind_scalar_relation(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
        require_ordered: bool,
    ) -> Result<Option<NativeScalarRelation<'_>>, ModelKeyExpansionError> {
        if !root.admitted_by(&self.observation_owner) {
            return Ok(None);
        }
        let Some(plan) = self.prepare_scalar_plan(root, invariant, ctx, require_ordered)? else {
            return Ok(None);
        };
        if !supports_complete_scalar_plan(plan.as_ref(), ctx)? {
            return Ok(None);
        }
        let layout = self.packed_layout(ctx)?.ok_or_else(|| stop(BROKEN))?;
        // Bind row effects against the exact IR already owned by the installed
        // provider. That export admits no operation results.
        let model = self
            .native_successors
            .get()
            .ok_or_else(|| stop(BROKEN))?
            .model
            .as_ref();
        let Some((_, claim)) = self.scalar_invariant(invariant) else {
            return Err(stop(BROKEN).into());
        };
        if self
            .native_scalar_invariant_index(model, invariant)
            .is_none()
        {
            return Err(stop(BROKEN).into());
        }
        let word = plan.root().to_le_bytes();
        let row = layout
            .validate(&word)
            .map_err(super::observation::read_failure)?;
        let bound = if require_ordered {
            if !model.homogeneous_scalar_receivers()
                || !self.native_scalar_matches(model)
                || model
                    .operations
                    .iter()
                    .flat_map(|op| &op.frame)
                    .any(|write| {
                        !matches!(
                            write,
                            super::super::native_ir::NativeFrameAction::WriteField { .. }
                        )
                    })
                || (plan.action_count() > 0 && plan.action_binding(0).is_none())
            {
                return Ok(None);
            }
            if u64::from(plan.action_count()) > self.native_candidate_meter().limit() {
                return Ok(None);
            }
            verify_action_order(self, model, plan.as_ref(), ctx, false)?;
            None
        } else {
            let domains = super::super::native_export::ResultDomains::new();
            let Some(mut bound) = bind::Plan::bind(model, &layout, &domains, ctx.bounds())? else {
                return Ok(None);
            };
            if bound.actions.iter().any(|action| {
                action.membership.is_some()
                    || !action.arguments.is_empty()
                    || action.signature.result.is_some()
            }) {
                return Ok(None);
            }
            if bound.actions.len() != plan.action_count() as usize
                || !bound.admits_all_live(model, row)
            {
                return Err(stop(BROKEN).into());
            }
            if plan.action_binding(0).is_some() {
                verify_action_order(self, model, plan.as_ref(), ctx, true)?;
                bind_action_order(plan.as_ref(), &mut bound.actions, ctx)?;
            } else {
                self.bind_legacy_scalar_order(model, plan.as_ref(), &mut bound.actions, ctx)?;
            }
            Some(bound)
        };
        Ok(Some(NativeScalarRelation {
            binding: next_binding().ok_or_else(|| stop(BROKEN))?,
            owner: &self.observation_owner,
            model,
            plan,
            layout,
            root_anchor: root.anchor().cloned(),
            claim,
            bound,
            limit: self.native_candidate_meter().limit(),
        }))
    }

    /// Build the original canonical transition for a frozen finite scalar
    /// argument tuple. The plan owns the key; the model memo remains separate.
    /// Ranks are in checked operation parameter order.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn native_scalar_bound_action(
        &self,
        model: &NativeModelIr,
        operation: usize,
        receiver: usize,
        ranks: &[u128],
        ctx: &EvalContext<'_>,
    ) -> Result<NativeScalarAction, ModelKeyExpansionError> {
        let parameters = &model
            .operations
            .get(operation)
            .ok_or_else(|| stop(BROKEN))?
            .parameters;
        if parameters.len() != ranks.len() {
            return Err(stop(BROKEN).into());
        }
        let mut arguments = Vec::new();
        arguments.try_reserve_exact(parameters.len()).map_err(|_| {
            ExpansionFailure::allocation(
                parameters
                    .len()
                    .saturating_mul(std::mem::size_of::<String>()),
            )
        })?;
        for (parameter, rank) in parameters.iter().zip(ranks) {
            arguments.push(scalar_argument_text(self, &parameter.domain, *rank, ctx)?);
        }
        let transition =
            self.scalar_action_transition(model, operation, receiver, arguments, ctx)?;
        #[cfg(feature = "engine-probe")]
        self.record_work(super::super::probe::ModelWorkEvent::TransitionEncode, 1);
        if let Some(probe) = self.input().native_probe() {
            probe.transition_serialized();
        }
        let key =
            crate::simulation::key::canonical_bytes(&transition, self.identity_limits())?.into();
        Ok(NativeScalarAction { key, transition })
    }

    // Existing general C3 providers can supply only their original label keys.
    fn bind_legacy_scalar_order(
        &self,
        model: &NativeModelIr,
        plan: &dyn NativeScalarPlan,
        actions: &mut Vec<bind::Action>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ModelKeyExpansionError> {
        let count = actions.len();
        let mut ordered = Vec::new();
        ordered.try_reserve_exact(count).map_err(|_| {
            ExpansionFailure::allocation(
                count.saturating_mul(std::mem::size_of::<(Arc<[u8]>, bind::Action)>()),
            )
        })?;
        for action in actions.drain(..) {
            ctx.bounds().poll()?;
            let label = self.native_scalar_action(model, action.operation, action.object, ctx)?;
            ordered.push((label.key, action));
        }
        ordered.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        if ordered.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(stop(BROKEN).into());
        }
        for (index, (key, action)) in ordered.into_iter().enumerate() {
            if plan
                .action(index as u32)
                .is_none_or(|label| label.key != key)
            {
                return Err(stop(BROKEN).into());
            }
            actions.push(action);
        }
        Ok(())
    }
}

fn bind_action_order(
    plan: &dyn NativeScalarPlan,
    actions: &mut [bind::Action],
    ctx: &EvalContext<'_>,
) -> Result<(), ModelKeyExpansionError> {
    for index in 0..actions.len() {
        ctx.bounds().poll()?;
        let binding = plan
            .action_binding(index as u32)
            .ok_or_else(|| stop(BROKEN))?;
        let offset = actions[index..]
            .iter()
            .position(|action| (action.operation, action.object, 0) == binding)
            .ok_or_else(|| stop(BROKEN))?;
        actions.swap(index, index + offset);
    }
    Ok(())
}

pub(super) fn verify_action_order(
    system: &ModelSystem<'_>,
    model: &NativeModelIr,
    plan: &dyn NativeScalarPlan,
    ctx: &EvalContext<'_>,
    verify_encoded_keys: bool,
) -> Result<(), ModelKeyExpansionError> {
    let mut domains = Vec::new();
    domains
        .try_reserve_exact(model.operations.len())
        .map_err(|_| {
            ExpansionFailure::allocation(
                model
                    .operations
                    .len()
                    .saturating_mul(std::mem::size_of::<(usize, usize)>()),
            )
        })?;
    let receivers = model.layout.objects.len();
    let mut count = 0_usize;
    for operation in &model.operations {
        ctx.bounds().poll()?;
        let width = operation
            .parameters
            .iter()
            .try_fold(1_usize, |width, parameter| {
                width.checked_mul(RegisterRange::bind(&parameter.domain)?.count()?)
            })
            .ok_or_else(|| stop(BROKEN))?;
        domains.push((count, width));
        count = width
            .checked_mul(receivers)
            .and_then(|block| count.checked_add(block))
            .ok_or_else(|| stop(BROKEN))?;
    }
    if count != plan.action_count() as usize {
        return Err(stop(BROKEN).into());
    }
    let mut receiver_texts = Vec::new();
    receiver_texts.try_reserve_exact(receivers).map_err(|_| {
        ExpansionFailure::allocation(receivers.saturating_mul(std::mem::size_of::<String>()))
    })?;
    for receiver in 0..receivers {
        ctx.bounds().poll()?;
        receiver_texts.push(system.scalar_receiver_text(model, receiver, ctx)?);
    }
    let mut seen = Vec::new();
    seen.try_reserve_exact(count)
        .map_err(|_| ExpansionFailure::allocation(count))?;
    seen.resize(count, false);
    let mut prior = None;
    for index in 0..plan.action_count() {
        ctx.bounds().poll()?;
        let action = plan.action(index).ok_or_else(|| stop(BROKEN))?;
        if prior.is_some_and(|previous: &NativeScalarAction| {
            previous.key >= action.key || previous.transition >= action.transition
        }) {
            return Err(stop(BROKEN).into());
        }
        prior = Some(action);
        let (operation_index, receiver, tuple) =
            plan.action_binding(index).ok_or_else(|| stop(BROKEN))?;
        let (offset, width) = *domains.get(operation_index).ok_or_else(|| stop(BROKEN))?;
        if receiver >= receivers || tuple >= width {
            return Err(stop(BROKEN).into());
        }
        let seen = &mut seen[offset + receiver * width + tuple];
        if std::mem::replace(seen, true) {
            return Err(stop(BROKEN).into());
        }
        let operation = &model.operations[operation_index];
        let arguments = action.transition.arguments();
        if action.transition.operation() != operation.operation_text
            || action.transition.receiver() != Some(receiver_texts[receiver].as_str())
            || arguments.len() != operation.parameters.len()
        {
            return Err(stop(BROKEN).into());
        }
        let mut remaining = tuple;
        for (argument, parameter) in arguments.iter().zip(&operation.parameters).rev() {
            let radix = RegisterRange::bind(&parameter.domain)
                .and_then(RegisterRange::count)
                .ok_or_else(|| stop(BROKEN))?;
            let expected =
                scalar_argument_text(system, &parameter.domain, (remaining % radix) as u128, ctx)?;
            if *argument != expected {
                return Err(stop(BROKEN).into());
            }
            remaining /= radix;
        }
        if verify_encoded_keys {
            let expected = crate::simulation::key::canonical_bytes(
                &action.transition,
                system.identity_limits(),
            )?;
            if expected.as_slice() != action.key.as_ref() {
                return Err(stop(BROKEN).into());
            }
        }
    }
    Ok(())
}

fn scalar_argument_text(
    system: &ModelSystem<'_>,
    domain: &super::super::native_ir::NativeValueDomain,
    rank: u128,
    ctx: &EvalContext<'_>,
) -> Result<String, ModelKeyExpansionError> {
    ctx.bounds().poll()?;
    let range = RegisterRange::bind(domain).ok_or_else(|| stop(BROKEN))?;
    let value = range.at(rank).ok_or_else(|| stop(BROKEN))?;
    let filament_exact::FieldValue::Present(value) = range.field_value(value, domain)? else {
        return Err(stop(BROKEN).into());
    };
    Ok(frames::text_of(&value, system.typing())?)
}

impl TransitionLabel for NativeScalarAction {
    fn encode(&self, _: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.key.clone())
    }
}

impl<'s> BorrowedRelation<'s, '_> {
    /// Select scalar action production for the same checked discovery relation.
    /// All admitted snapshots must share the immutable set of live receivers.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn prepare_scalar_expansion(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<NativeScalarRelation<'s>>, ModelKeyExpansionError> {
        if self.system.initial_domain || !self.system.native_fixed_population_preflight() {
            return Ok(None);
        }
        let Some(mut scalar) = self.system.native_scalar_relation(root, invariant, ctx)? else {
            return Ok(None);
        };
        if !triomphe::Arc::ptr_eq(&self.layout, &scalar.layout) {
            return Err(stop(BROKEN).into());
        }
        scalar.binding = self.binding;
        Ok(Some(scalar))
    }
}

impl NativeScalarRelation<'_> {
    /// Original admitted initialization anchor carried by the prepared root.
    pub fn root_anchor(&self) -> Option<&SelectedAnchor> {
        self.root_anchor.as_ref()
    }

    /// Original checked declaration and consuming claim selected by this plan.
    pub fn invariant_claim(&self) -> (&filament_exact::NodeKey, &filament_exact::Origin) {
        (&self.claim.identity, &self.claim.claim)
    }

    /// Authority for a store created for this exact relation.
    pub fn discovery_key(&self) -> BorrowedRelationKey {
        BorrowedRelationKey(self.binding)
    }

    /// Row identity of the complete little-endian word.
    pub fn schema(&self) -> RowSchema {
        self.layout.row_schema()
    }

    /// Use the same admitted plan for the root, membership and observations.
    pub fn plan(&self) -> &dyn NativeScalarPlan {
        self.plan.as_ref()
    }

    /// Original per-parent bound on attempted action positions, including disabled ones.
    pub fn candidate_limit(&self) -> u64 {
        self.limit
    }

    /// Check the prepared invariant on a successor issued by this provider.
    #[implements("FR-1070-AC-1", "FR-1097-AC-10")]
    pub fn step_holds(
        &self,
        parent: NativeParentOrdinal,
        step: StepRef<'_>,
    ) -> Result<bool, ExpansionFailure> {
        if !step.is_successor_of(self.discovery_key(), step.parent, parent) {
            return Err(stop(BROKEN));
        }
        let bytes = step
            .post_state()
            .bytes()
            .try_into()
            .map_err(|_| stop(BROKEN))?;
        let word = u64::from_le_bytes(bytes);
        self.plan.holds(word).ok_or_else(|| stop(BROKEN))
    }

    /// Check the parent and bind one expansion to this exact loan.
    pub fn context<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        row: RowRef<'a>,
    ) -> Result<ObservationContext<'a>, ExpansionFailure> {
        let bound = self.bound.as_ref().ok_or_else(|| stop(BROKEN))?;
        if row.schema() != self.layout.row_schema() || !bound.admits_all_live(self.model, row) {
            return Err(stop(BROKEN));
        }
        issue_context(self.owner, self.binding, parent, row, self.limit)
    }

    /// Resolve a retained first predecessor without running the action again.
    pub fn retained_label(
        &self,
        parent: NativeParentOrdinal,
        occurrence: ActionOccurrence,
    ) -> Result<&NativeScalarAction, ExpansionFailure> {
        occurrence
            .index_in(self.binding, parent)
            .and_then(|i| u32::try_from(i).ok())
            .and_then(|i| self.plan.action(i))
            .ok_or_else(|| stop(BROKEN))
    }
}

#[derive(Default)]
struct Effects {
    results: Vec<i128>,
    values: Vec<filament_exact::FieldValue>,
}

impl ActionKernel for NativeScalarRelation<'_> {
    #[implements("FR-1097-AC-9")]
    fn expand<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, S::Error> {
        let bound = self.bound.as_ref().ok_or_else(|| stop(BROKEN))?;
        let Some((binding, id, visit, expected)) = context.relation else {
            return Err(stop(BROKEN).into());
        };
        if binding != self.binding
            || !Arc::ptr_eq(self.owner, context.owner)
            || parent.schema() != self.layout.row_schema()
            || !std::ptr::eq(parent.bytes(), expected.bytes())
        {
            return Err(stop(BROKEN).into());
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let word = u64::from_le_bytes(parent.bytes().try_into().map_err(|_| stop(BROKEN))?);
        sink.preflight_complete(eval)?;
        let mut meter = NativeCandidateMeter {
            position: 0,
            limit: self.limit,
        };
        let mut enabled = false;
        let mut effects = Effects::default();
        let issue = |index| ActionOccurrence::general(binding, id, visit, NativeRowOrdinal(index));
        let mut emit = |index: u32, post: Option<u64>| -> Result<(), S::Error> {
            if u64::from(index) != meter.used() || index >= self.plan.action_count() {
                return Err(stop(BROKEN).into());
            }
            meter.advance(eval)?;
            let occurrence = issue(u128::from(index));
            let Some(post) = post else {
                return sink.observe(
                    ExpansionEvent::Disabled {
                        occurrence: occurrence.disabled(),
                    },
                    eval,
                );
            };
            let action = bound
                .actions
                .get(index as usize)
                .ok_or_else(|| stop(BROKEN))?;
            // The admitted parent supplies every untouched field, tag and membership bit.
            // read_results below validates each written rank, including unchanged writes.
            if (word ^ post) & !action.frame_mask(bound).ok_or_else(|| stop(BROKEN))? != 0 {
                return Err(stop(BROKEN).into());
            }
            let bytes = post.to_le_bytes();
            let post_state = self
                .layout
                .validate(&bytes)
                .map_err(super::observation::read_failure)?;
            action.read_results(bound, post_state, &mut effects.results)?;
            let updates =
                action.field_updates(self.model, &effects.results, &mut effects.values)?;
            if eval.bounds().limits().integer_bits < 128 {
                super::checked_write(
                    &self.layout,
                    parent,
                    updates.as_slice(),
                    &mut scratch.successor,
                    eval,
                )?;
                if scratch.successor.as_slice() != bytes {
                    return Err(stop(BROKEN).into());
                }
            }
            let step = StepRef {
                parent,
                post_state,
                occurrence,
                operation: &self.model.operations[action.operation].declaration,
                receiver: Some(&self.model.layout.references[action.reference].reference),
                arguments: &[],
                exact_arguments: &[],
                argument_ranks: &[],
                choice: NativeRank::Absent,
                result: None,
                exact_result: None,
                effects: crate::simulation::runtime_contract::StepEffects::Bound(
                    updates.as_slice(),
                ),
                prepared: None,
                parent_origins: None,
                origins: None,
                authenticated_origins: false,
                history: &[],
                clocks: &[],
                label: self.retained_label(id, occurrence)?,
            };
            enabled = true;
            sink.observe(
                if post == word {
                    ExpansionEvent::EnabledSelfLoop(step)
                } else {
                    ExpansionEvent::Enabled(step)
                },
                eval,
            )
        };
        let mut result = Ok(());
        let positions = self.plan.visit_positions(word, &mut |index, post| {
            if result.is_ok() {
                result = emit(index, post);
            }
            result.is_ok()
        });
        result?;
        let visited = positions.map_err(|_| stop(BROKEN))?;
        if visited != self.plan.action_count() || u64::from(visited) != meter.used() {
            return Err(stop(BROKEN).into());
        }
        Ok(ExpansionSummary {
            candidates: meter.used(),
            enabled,
            finding: false,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::model::FusedPrepareError;
    use crate::simulation::sampled::world::{Model, Operation, World};
    use crate::simulation::{
        NativeKernelCompileError, NativeKernelPreparationMeter, NativeKernelPreparationStopped,
        NativeKernelProviderFailure, NativeModelPreparationError,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    struct Actions(Vec<(usize, NativeScalarAction)>, Option<u64>);

    impl NativeScalarPlan for Actions {
        fn root(&self) -> u64 {
            unreachable!()
        }

        fn key_bits(&self) -> u32 {
            unreachable!()
        }

        fn scalar_key(&self, _: u64) -> u64 {
            unreachable!()
        }

        fn action_count(&self) -> u32 {
            self.0.len() as u32
        }

        fn visit_positions(
            &self,
            _: u64,
            _: &mut dyn FnMut(u32, Option<u64>) -> bool,
        ) -> Result<u32, NativeKernelProviderFailure> {
            unreachable!()
        }

        fn holds(&self, _: u64) -> Option<bool> {
            unreachable!()
        }

        fn action(&self, index: u32) -> Option<&NativeScalarAction> {
            self.0.get(index as usize).map(|(_, action)| action)
        }

        fn action_binding(&self, index: u32) -> Option<(usize, usize, usize)> {
            self.0.get(index as usize).map(|(tuple, _)| (0, 0, *tuple))
        }

        fn retained_fused_bytes(&self) -> Option<u64> {
            self.1
        }
    }

    struct ByteCeiling(u64);

    impl NativeKernelPreparationMeter for ByteCeiling {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            self.0 = self
                .0
                .checked_sub(bytes)
                .ok_or(NativeKernelPreparationStopped)?;
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1070-AC-7", "FR-1097-AC-9")]
    fn fused_order_requires_every_typed_argument_tuple_once() {
        let digit = "ix://test/scalar-arguments/Digit".to_owned();
        let fixture = World::new(&Model {
            package: "test/scalar-arguments",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Digit", 0, 2)],
            fields: vec![("value", digit.clone())],
            operations: vec![Operation {
                name: "place",
                parameters: vec![("destination", digit)],
                modifies: vec!["value"],
            }],
            body: "post Place using v on M::Cell::place { self.value = destination }\n\
                   invariant Live using v on M::Cell at current { true }"
                .to_owned(),
            initial: json!({"value": {"integer": "0"}}),
        });
        let system = fixture.system();
        crate::simulation::test_route::with_ctx(|ctx| {
            let model = system
                .native_model_ir(ctx, &mut || Ok::<(), std::convert::Infallible>(()))
                .unwrap()
                .unwrap();
            let mut actions = (0..3)
                .map(|tuple| {
                    let action = system
                        .native_scalar_bound_action(&model, 0, 0, &[tuple as u128], ctx)
                        .unwrap();
                    let [argument] = action.transition.arguments() else {
                        panic!("one checked parameter must contribute one argument");
                    };
                    let argument: serde_json::Value = serde_json::from_str(argument).unwrap();
                    assert_eq!(argument["value"].as_str(), Some(tuple.to_string().as_str()));
                    (tuple, action)
                })
                .collect::<Vec<_>>();
            assert!(system
                .native_scalar_bound_action(&model, 0, 0, &[3], ctx)
                .is_err());
            actions.sort_unstable_by(|(_, a), (_, b)| a.key.cmp(&b.key));
            let mut plan = Actions(actions, None);
            verify_action_order(&system, &model, &plan, ctx, false).unwrap();
            assert!(!ModelSystem::retain_fused_plan(&plan, &mut ByteCeiling(0)).unwrap());
            plan.1 = Some(128);
            let mut bytes = 128;
            for (_, action) in &plan.0 {
                let header = std::mem::size_of::<[usize; 2]>();
                let alignment = std::mem::align_of::<usize>();
                bytes += (header + action.key.len()).next_multiple_of(alignment) as u64;
            }
            let mut exact = ByteCeiling(bytes);
            assert!(ModelSystem::retain_fused_plan(&plan, &mut exact).unwrap());
            assert_eq!(exact.0, 0);
            assert!(matches!(
                ModelSystem::retain_fused_plan(&plan, &mut ByteCeiling(bytes - 1)),
                Err(FusedPrepareError::Preparation(
                    NativeModelPreparationError::Compile(
                        NativeKernelCompileError::PreparationStopped
                    )
                ))
            ));
            {
                let cache = system.transition_keys.lock().unwrap();
                assert!(plan
                    .0
                    .iter()
                    .all(|(_, action)| !cache.entries.contains_key(&action.transition)));
            }
            verify_action_order(&system, &model, &plan, ctx, true).unwrap();
            let canonical_key = std::mem::replace(&mut plan.0[0].1.key, Arc::from([]));
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_ok());
            assert!(verify_action_order(&system, &model, &plan, ctx, true).is_err());
            plan.0[0].1.key = canonical_key;
            plan.0.swap(0, 1);
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_err());
            plan.0.swap(0, 1);
            let (first, second) = plan.0.split_at_mut(1);
            std::mem::swap(&mut first[0].0, &mut second[0].0);
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_err());
            let (first, second) = plan.0.split_at_mut(1);
            std::mem::swap(&mut first[0].0, &mut second[0].0);
            plan.0[1].0 = plan.0[0].0;
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_err());
        });
    }
}
