// SPDX-License-Identifier: AGPL-3.0-or-later
//! Interpreted actions on checked borrowed rows. The prepared relation owns
//! the receiver, field bindings, and the meaning of each candidate index.

mod bind;
mod conditions;

use super::{
    native_ir::{
        NativeIrExportError, NativeModelIr, NativeParentOrdinal, NativeRank, NativeRowOrdinal,
    },
    walk::{exhausted, stop},
    ExpansionFailure, ExpansionLimit, ModelKeyExpansionError, ModelSimState, ModelSystem,
    PackedLayout, PackedModelState, BROKEN,
};
use crate::context::EvalContext;
use crate::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, ExpansionEvent, ExpansionScratch, ExpansionSummary,
    ObservationContext, RowLayoutErrorCode, RowUpdate, StepRef, SuccessorSink, TransitionLabel,
};
use fsl_eval_kernel::row_view::RowRef;
use ix_trace_rs::implements;
use std::sync::{
    atomic::{AtomicU64, Ordering},
    Arc,
};

static NEXT_RELATION: AtomicU64 = AtomicU64::new(1);

/// A checked, fixed-membership relation with simultaneous deterministic writes.
/// No compiler or scalar exploration plan is installed by preparation.
pub struct BorrowedRelation<'s, 'm> {
    system: &'s ModelSystem<'m>,
    layout: triomphe::Arc<PackedLayout>,
    model: NativeModelIr,
    plan: bind::Plan,
    root: PackedModelState,
    binding: u64,
}

impl<'m> ModelSystem<'m> {
    /// Bind the selected invariant and every operation. Decline the entire
    /// route before search if even one legal assignment cannot be represented.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        let [selected] = self.clauses.invariants.as_slice() else {
            return Ok(None);
        };
        if selected.name != invariant
            || !self.input().permits_untimed_native_invariant()
            || !self.native_fixed_population_preflight()
        {
            return Ok(None);
        }
        self.check_package_context_population_bound(root, selected, ctx)
            .map_err(NativeIrExportError::Model)?;
        let Some(layout) = self
            .packed_layout(ctx)
            .map_err(NativeIrExportError::Model)?
        else {
            return Ok(None);
        };
        let Some(model) = self.native_model_ir(ctx, &mut || {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)
        })?
        else {
            return Ok(None);
        };
        let Some(plan) = bind::Plan::bind(&model, &layout, invariant) else {
            return Ok(None);
        };
        let reference = &model.layout.references[plan.receiver].reference;
        if !self
            .bound_invariants(reference.object_type())
            .any(|entry| entry.identity == selected.identity && entry.name == selected.name)
        {
            return Ok(None);
        }
        let Some(root) = layout
            .pack_strict(root.state(), ctx.bounds(), ctx.builder())
            .map_err(|e| NativeIrExportError::Model(ExpansionFailure::from_stop(e)))?
        else {
            return Ok(None);
        };
        let object = &model.layout.objects[0];
        let present = root
            .with_row_view(|row| {
                super::native_expansion::read_packed_bits(row.bytes(), object.presence_bit, 1)
                    == Some(1)
            })
            .map_err(|_| NativeIrExportError::Model(stop(BROKEN)))?;
        if !present {
            return Ok(None);
        }
        let binding = NEXT_RELATION
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |v| v.checked_add(1))
            .map_err(|_| NativeIrExportError::UnrepresentableLayout)?;
        Ok(Some(BorrowedRelation {
            system: self,
            layout,
            model,
            plan,
            root,
            binding,
        }))
    }
}

struct Label<'a, 's, 'm> {
    relation: &'a BorrowedRelation<'s, 'm>,
    action: usize,
}

impl TransitionLabel for Label<'_, '_, '_> {
    fn encode(&self, ctx: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self
            .relation
            .system
            .zero_argument_label(&self.relation.model, self.action, 0, ctx)?
            .key)
    }
}

impl BorrowedRelation<'_, '_> {
    /// Lend the checked root without materializing another model state.
    pub fn root(&self) -> &PackedModelState {
        &self.root
    }

    /// Check the selected invariant once on a discovered state.
    #[implements("FR-1097-AC-10")]
    pub fn holds(&self, row: RowRef<'_>) -> Result<bool, ExpansionFailure> {
        if self.layout.row_schema() != row.schema() {
            return Err(stop(BROKEN));
        }
        self.plan.invariant.holds(&self.plan, row)
    }

    /// Bind a discovered parent to this relation and its original search bound.
    pub fn context(&self, parent: NativeParentOrdinal) -> ObservationContext<'_> {
        ObservationContext {
            owner: &self.system.observation_owner,
            relation: Some((self.binding, parent)),
            observations: &[],
            history: &[],
            clocks: &[],
            candidate_limit: self.system.native_candidate_meter().limit(),
        }
    }
}

impl ActionKernel for BorrowedRelation<'_, '_> {
    #[implements("FR-1097-AC-9")]
    fn expand<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, ExpansionFailure> {
        let Some((binding, parent_id)) = context.relation else {
            return Err(stop(BROKEN));
        };
        if !Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || binding != self.binding
            || self.layout.row_schema() != parent.schema()
        {
            return Err(stop(BROKEN));
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let mut summary = ExpansionSummary::default();
        let object = &self.model.layout.objects[0];
        let receiver = &self.model.layout.references[self.plan.receiver].reference;
        let mut effects = Vec::new();
        let out = &mut scratch.successor;
        for (index, action) in self.plan.actions.iter().enumerate() {
            if summary.candidates >= context.candidate_limit {
                return Err(exhausted(
                    ExpansionLimit::MaxCandidates,
                    context.candidate_limit,
                    summary.candidates.saturating_add(1),
                ));
            }
            let occurrence =
                ActionOccurrence::general(binding, parent_id, NativeRowOrdinal(index as u128));
            summary.candidates += 1;
            if !action.guard.holds(&self.plan, parent)? {
                sink.observe(ExpansionEvent::Disabled { occurrence })?;
                continue;
            }
            effects.clear();
            effects.try_reserve(action.writes.len()).map_err(|_| {
                ExpansionFailure::allocation(
                    action
                        .writes
                        .len()
                        .saturating_mul(std::mem::size_of::<RowUpdate<'_>>()),
                )
            })?;
            for assignment in &action.writes {
                effects.push(RowUpdate::Field {
                    population: &object.identity.population,
                    object: receiver,
                    field: &object.variants[0].fields[assignment.field].declaration,
                    value: &assignment.value,
                });
            }
            self.layout
                .apply_updates(parent, &effects, out, eval.bounds(), eval.builder())
                .map_err(|error| match error.code {
                    RowLayoutErrorCode::Allocation => {
                        ExpansionFailure::allocation(parent.bytes().len())
                    }
                    _ => eval
                        .bounds()
                        .poll()
                        .err()
                        .map(ExpansionFailure::from_stop)
                        .unwrap_or_else(|| stop(BROKEN)),
                })?;
            let post_state = RowRef::try_from_bytes(out.as_slice(), parent.schema())
                .map_err(|_| stop(BROKEN))?;
            let label = Label {
                relation: self,
                action: index,
            };
            let step = StepRef {
                post_state,
                operation: &self.model.operations[index].declaration,
                receiver: Some(receiver),
                arguments: &[],
                argument_ranks: &[],
                occurrence,
                choice: NativeRank::Absent,
                result: None,
                effects: &effects,
                label: &label,
            };
            summary.enabled = true;
            sink.observe(if post_state.bytes() == parent.bytes() {
                ExpansionEvent::EnabledSelfLoop(step)
            } else {
                ExpansionEvent::Enabled(step)
            })?;
        }
        Ok(summary)
    }
}
