// SPDX-License-Identifier: AGPL-3.0-or-later
//! One-word state specialization for a pure invariant search.

use super::{
    encode, frames,
    native_ir::{NativeExpression, NativeIrExportError, NativeModelIr},
    ModelKeyExpansionError, ModelSimState, ModelSystem, ModelTransition,
    NativeKernelPreparationMeter, NativeModelPreparationError, NativeScalarRelation,
};
use crate::context::EvalContext;
use ix_trace_rs::implements;
use std::sync::Arc;

/// Immutable action metadata, shared across all discoveries.
pub struct NativeScalarAction {
    /// Exact FR-101 sort key.
    pub key: Arc<[u8]>,
    /// Original label for witness lifting.
    pub transition: ModelTransition,
}

/// Preparation stopped after entering the checked fused capability.
#[derive(Debug)]
pub enum FusedPrepareError {
    /// The exact provider export or compilation failure.
    Preparation(NativeModelPreparationError),
    /// The original root, action or invariant binding failure.
    Binding(ModelKeyExpansionError),
}

/// Execute one checked action binding against immutable predecessor bytes.
/// C3 owns the action's occurrence, label, effects and row publication.
pub trait NativeScalarPositionExecutor: Send + Sync {
    /// Report cold capability for a checked canonical plan index.
    fn supports_position(&self, _canonical_index: u32) -> bool {
        true
    }

    /// Prove that replaying a checked position on the same predecessor is
    /// deterministic and has no side effects. Fixed-stride staging requires
    /// this capability when the builder cannot hold an entire parent.
    fn supports_reselection(&self) -> bool {
        false
    }

    /// Evaluate one canonical plan index and write its complete row if enabled.
    /// The caller prepares and verifies that this position is supported first.
    fn execute_position(
        &self,
        index: u32,
        parent: &[u8],
        post: &mut [u8],
    ) -> Result<NativeScalarPositionOutcome, super::NativeKernelProviderFailure>;
}

/// The checked result of one packed action position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeScalarPositionOutcome {
    /// The precondition rejected the invocation before its candidate frame.
    PreconditionFalse,
    /// The precondition held, but no postcondition-accepted candidate exists.
    PostconditionFalse,
    /// The complete post row is present, including an enabled identity.
    Enabled,
}

/// Only feed back the root and successors from this same prepared plan.
/// The full padded little-endian row is the exact state identity.
pub trait NativeScalarPlan: Send + Sync {
    /// Initial packed state validated at admission.
    fn root(&self) -> u64;
    /// Original row bytes for a fixed-stride prepared position loan.
    fn fixed_root(&self) -> Option<&[u8]> {
        None
    }
    /// Variable field bits, excluding fixed membership and variant.
    fn key_bits(&self) -> u32;
    /// Exact variable bits. Narrow only after checking the dense table width.
    fn scalar_key(&self, row: u64) -> u64;
    /// Number of distinct canonical labels, including positions that need exact execution.
    fn action_count(&self) -> u32;
    /// Emit (action index, post-state) in canonical order until false.
    /// Return the number of guard positions actually reached.
    ///
    /// # Errors
    /// Propagate a failed predicate call instead of treating it as a disabled action.
    fn expand(
        &self,
        parent: u64,
        emit: &mut dyn FnMut(u32, u64) -> bool,
    ) -> Result<u32, super::NativeKernelProviderFailure> {
        self.visit_positions(parent, &mut |index, post| {
            post.is_none_or(|row| emit(index, row))
        })
    }
    /// Visit a complete plan in order, with None for a disabled action. Stop
    /// before evaluating the next guard when the visitor returns false. Callers
    /// using the whole-plan visitor must preflight any exposed position executor.
    fn visit_positions(
        &self,
        parent: u64,
        emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
    ) -> Result<u32, super::NativeKernelProviderFailure>;
    /// Report cold eligibility of the selected scalar invariant.
    fn supports_invariant(&self) -> bool {
        true
    }
    /// Evaluate a supported invariant once on discovery. None indicates a provider failure.
    fn holds(&self, state: u64) -> Option<bool>;
    /// Recover an emitted action for the selected witness.
    fn action(&self, index: u32) -> Option<&NativeScalarAction>;
    /// Checked operation, physical receiver and finite argument tuple ordinals.
    /// Plans without these bindings cannot issue fused packed successors.
    fn action_binding(&self, _index: u32) -> Option<(usize, usize, usize)> {
        None
    }
    /// Lend the optional checked implementation for one prepared position.
    /// Absence is a capability decline before execution begins.
    fn position_executor(&self) -> Option<&dyn NativeScalarPositionExecutor> {
        None
    }
    /// Bytes retained by the plan and its immutable tables, excluding code
    /// and IR already owned by the provider, and action key buffers which
    /// the relation accounts for separately.
    /// An unreported allocation cannot be admitted to fused preparation.
    fn retained_fused_bytes(&self) -> Option<u64> {
        None
    }
}

pub(super) fn supports_complete_scalar_plan(
    plan: &dyn NativeScalarPlan,
    ctx: &EvalContext<'_>,
) -> Result<bool, ModelKeyExpansionError> {
    if !plan.supports_invariant() {
        return Ok(false);
    }
    if let Some(executor) = plan.position_executor() {
        for index in 0..plan.action_count() {
            ctx.bounds().poll()?;
            if !executor.supports_position(index) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

// Optional measurement is outside the production action loop.
struct Observed<'a> {
    inner: Box<dyn NativeScalarPlan + 'a>,
    probe: &'a dyn super::NativeExecutionProbe,
}

impl NativeScalarPlan for Observed<'_> {
    fn fixed_root(&self) -> Option<&[u8]> {
        self.inner.fixed_root()
    }
    fn key_bits(&self) -> u32 {
        self.inner.key_bits()
    }
    fn scalar_key(&self, row: u64) -> u64 {
        self.inner.scalar_key(row)
    }
    fn root(&self) -> u64 {
        self.inner.root()
    }

    fn action_count(&self) -> u32 {
        self.inner.action_count()
    }

    fn visit_positions(
        &self,
        parent: u64,
        emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
    ) -> Result<u32, super::NativeKernelProviderFailure> {
        let mut successors = 0;
        let positions = self.inner.visit_positions(parent, &mut |index, row| {
            if row.is_some() {
                successors += 1;
            }
            emit(index, row)
        })?;
        self.probe.scalar_expanded(successors);
        self.probe.scalar_attempts(positions);
        Ok(positions)
    }

    fn supports_invariant(&self) -> bool {
        self.inner.supports_invariant()
    }

    fn holds(&self, state: u64) -> Option<bool> {
        let holds = self.inner.holds(state)?;
        self.probe.scalar_observed();
        Some(holds)
    }

    fn action(&self, index: u32) -> Option<&NativeScalarAction> {
        self.inner.action(index)
    }

    fn action_binding(&self, index: u32) -> Option<(usize, usize, usize)> {
        self.inner.action_binding(index)
    }

    fn position_executor(&self) -> Option<&dyn NativeScalarPositionExecutor> {
        self.inner.position_executor()
    }

    fn retained_fused_bytes(&self) -> Option<u64> {
        self.inner
            .retained_fused_bytes()?
            .checked_add(u64::try_from(std::mem::size_of::<Self>()).ok()?)
    }
}

impl NativeModelIr {
    /// Check that every fixed receiver shares one checked schema. Absolute
    /// offsets differ by slot and are verified against the packed word by the provider.
    #[implements("FR-1070-AC-1")]
    pub fn homogeneous_scalar_receivers(&self) -> bool {
        let Some(first) = self.layout.objects.first() else {
            return false;
        };
        let [schema] = first.variants.as_slice() else {
            return false;
        };
        schema.effective.is_some()
            && self.layout.objects.iter().all(|object| {
                let [variant] = object.variants.as_slice() else {
                    return false;
                };
                object.variant_width == first.variant_width
                    && variant.declaration == schema.declaration
                    && variant.effective == schema.effective
                    && variant.conforms_to == schema.conforms_to
                    && variant.fields.len() == schema.fields.len()
                    && variant.fields.iter().zip(&schema.fields).all(|(a, b)| {
                        a.index == b.index
                            && a.owner == b.owner
                            && a.declaration == b.declaration
                            && a.domain == b.domain
                            && a.optional == b.optional
                            && a.bit_width == b.bit_width
                    })
            })
    }
}

impl ModelSystem<'_> {
    /// Prepare one immutable packed invariant relation before search publishes its root.
    /// An unsupported capability keeps the original root stream available.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn prepare_fused(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
        preparation: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Option<NativeScalarRelation<'_>>, FusedPrepareError> {
        if !self.prepare_packed_provider(root, invariant, ctx, preparation)? {
            return Ok(None);
        }
        let broken = || FusedPrepareError::Binding(super::walk::stop(super::BROKEN).into());
        let installed = self.native_successors.get().ok_or_else(broken)?;
        let index = self
            .native_scalar_invariant_index(&installed.model, invariant)
            .ok_or_else(broken)?;
        let arithmetic_free = fused_predicates_without_arithmetic(&installed.model, index);
        check_fused_preparation(preparation)?;
        if !arithmetic_free {
            return Ok(None);
        }
        let relation = self.native_scalar_relation_ordered(root, invariant, ctx);
        check_fused_preparation(preparation)?;
        let Some(relation) = relation.map_err(FusedPrepareError::Binding)? else {
            return Ok(None);
        };
        if !Self::retain_fused_plan(relation.plan(), preparation)? {
            return Ok(None);
        }
        check_fused_preparation(preparation)?;
        Ok(Some(relation))
    }

    pub(super) fn prepare_packed_provider(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
        preparation: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<bool, FusedPrepareError> {
        if self.scalar_invariant(invariant).is_none() {
            return Ok(false);
        }
        if !root.admitted_by(&self.observation_owner)
            || !self.input().permits_untimed_native_invariant()
            || self.initial_domain
            || self.initial_base.len() != 1
            || !self.initial_stages.is_empty()
            || !self.member_bounds.is_empty()
            || !self.native_fixed_population_preflight()
            || *ctx.bounds().limits() != fsl_foundation::setting::default_value_limits()
            || self.identity_limits() != Default::default()
        {
            return Ok(false);
        }
        let anchor = root
            .required_anchor()
            .map_err(|error| FusedPrepareError::Binding(error.into()))?;
        if anchor.kind != super::AnchorKind::Initialization {
            return Ok(false);
        }
        let Some(layout) = self
            .packed_layout(ctx)
            .map_err(|error| FusedPrepareError::Binding(error.into()))?
        else {
            return Ok(false);
        };
        if layout.packed_row_bytes() == 0 {
            return Ok(false);
        }
        if self.native_successors.get().is_none() {
            if self.input().native_kernel_compiler().is_none() {
                return Ok(false);
            }
            check_fused_preparation(preparation)?;
            let prepared = self.prepare_native_successors(ctx, preparation);
            check_fused_preparation(preparation)?;
            match prepared {
                Ok(true) => {}
                Ok(false)
                | Err(NativeModelPreparationError::Export(
                    NativeIrExportError::Unsupported { .. }
                    | NativeIrExportError::UnrepresentableLayout,
                )) => return Ok(false),
                Err(error) => return Err(FusedPrepareError::Preparation(error)),
            }
        }
        check_fused_preparation(preparation)?;
        let installed = self
            .native_successors
            .get()
            .ok_or_else(|| FusedPrepareError::Binding(super::walk::stop(super::BROKEN).into()))?;
        if self
            .native_scalar_invariant_index(&installed.model, invariant)
            .is_none()
        {
            return Err(FusedPrepareError::Binding(
                super::walk::stop(super::BROKEN).into(),
            ));
        }
        Ok(true)
    }

    #[implements("FR-1070-AC-7")]
    pub(super) fn retain_fused_plan(
        plan: &dyn NativeScalarPlan,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<bool, FusedPrepareError> {
        let Some(mut bytes) = plan.retained_fused_bytes() else {
            return Ok(false);
        };
        let overflow = || FusedPrepareError::Binding(super::ModelKeyError::SizeOverflow.into());
        for index in 0..plan.action_count() {
            let action = plan.action(index).ok_or_else(|| {
                FusedPrepareError::Binding(super::walk::stop(super::BROKEN).into())
            })?;
            // Each canonical label is unique. Prepared keys are owned by
            // this plan and are never inserted into the model cache.
            let allocation = action
                .key
                .len()
                .checked_add(2 * std::mem::size_of::<usize>())
                .and_then(|size| size.checked_next_multiple_of(std::mem::align_of::<usize>()))
                .and_then(|size| u64::try_from(size).ok())
                .ok_or_else(overflow)?;
            bytes = bytes.checked_add(allocation).ok_or_else(overflow)?;
        }
        meter.retain_code(bytes).map_err(|_| {
            FusedPrepareError::Preparation(NativeModelPreparationError::Compile(
                super::NativeKernelCompileError::PreparationStopped,
            ))
        })?;
        Ok(true)
    }

    /// Prepare before starting search. None retains ordinary expansion.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_plan(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Box<dyn NativeScalarPlan + '_>>, super::ModelKeyExpansionError> {
        let Some(plan) = self.prepare_scalar_plan(root, invariant, ctx, false)? else {
            return Ok(None);
        };
        if !supports_complete_scalar_plan(plan.as_ref(), ctx)? {
            return Ok(None);
        }
        Ok(Some(plan))
    }

    pub(super) fn prepare_scalar_plan(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
        allow_arithmetic_effects: bool,
    ) -> Result<Option<Box<dyn NativeScalarPlan + '_>>, super::ModelKeyExpansionError> {
        let Some(kernel) = self.native_successors.get() else {
            return Ok(None);
        };
        let Some((clause, _)) = self.scalar_invariant(invariant) else {
            return Ok(None);
        };
        if !self.input().permits_untimed_native_invariant() {
            return Ok(None);
        }
        let selected = self
            .native_scalar_invariant_index(&kernel.model, invariant)
            .ok_or_else(|| super::walk::stop(super::BROKEN))?;
        // A legacy ActionKernel loan can be expanded under different value
        // limits later. It cannot issue the checked-default arithmetic plan.
        if !allow_arithmetic_effects
            && !legacy_scalar_clauses_without_arithmetic(&kernel.model, selected)
        {
            return Ok(None);
        }
        self.check_package_context_population_bound(root, clause, ctx)?;
        let Some(layout) = self.packed_layout(ctx)? else {
            return Ok(None);
        };
        let Some(word) = layout.scalar_root(root.state(), ctx.bounds(), ctx.builder())? else {
            return Ok(None);
        };
        let Some(inner) = kernel.scalar_plan(self, word, invariant, ctx)? else {
            return Ok(None);
        };
        if inner.root() != word {
            return Err(super::walk::stop(super::BROKEN).into());
        }
        if let Some(probe) = self.input().native_probe() {
            probe.scalar_ready(inner.action_count(), inner.key_bits());
            return Ok(Some(Box::new(Observed { inner, probe })));
        }
        Ok(Some(inner))
    }

    pub(super) fn prepare_fixed_position_plan(
        &self,
        root: &ModelSimState,
        bytes: &[u8],
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Box<dyn NativeScalarPlan + '_>>, super::ModelKeyExpansionError> {
        let Some(kernel) = self.native_successors.get() else {
            return Ok(None);
        };
        let Some((clause, _)) = self.scalar_invariant(invariant) else {
            return Ok(None);
        };
        self.check_package_context_population_bound(root, clause, ctx)?;
        let Some(inner) = kernel.fixed_position_plan(self, bytes, invariant, ctx)? else {
            return Ok(None);
        };
        if inner.fixed_root() != Some(bytes) {
            return Err(super::walk::stop(super::BROKEN).into());
        }
        if let Some(probe) = self.input().native_probe() {
            probe.scalar_ready(inner.action_count(), inner.key_bits());
            return Ok(Some(Box::new(Observed { inner, probe })));
        }
        Ok(Some(inner))
    }

    /// Project a selected witness row from this system's plan. Membership
    /// compares whole words directly and never needs this conversion.
    ///
    /// # Errors
    /// Returns the ordinary decoding, value-size or identity refusal.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_state_key(
        &self,
        word: u64,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<crate::simulation::StateKey>, super::ModelKeyExpansionError> {
        self.native_fixed_state_key(&word.to_le_bytes(), ctx)
    }

    /// Project a complete fixed-stride row at preparation time to verify the
    /// provider's maximum key size under the ordinary model identity policy.
    #[implements("FR-1070-AC-1")]
    pub fn native_fixed_state_key(
        &self,
        row: &[u8],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<crate::simulation::StateKey>, super::ModelKeyExpansionError> {
        use super::{ModelKeyError, ModelKeyExpansionError};
        use crate::simulation::{ExpansionFailure, StateKeyError};
        let Some(layout) = self.packed_layout(ctx)? else {
            return Ok(None);
        };
        if layout.packed_row_bytes() != row.len() {
            return Ok(None);
        }
        let Some(state) = layout
            .unpack_bytes(row, ctx.bounds(), ctx.builder())
            .map_err(ModelKeyExpansionError::from)?
        else {
            return Ok(None);
        };
        self.encode_state_key(&state, self.identity_limits(), ctx)
            .map(Some)
            .map_err(|error| match error {
                StateKeyError::Stopped(stop) => {
                    ModelKeyExpansionError::from(ExpansionFailure::Stopped(stop))
                }
                StateKeyError::Encoding(refusal) => ModelKeyError::Encoding(refusal).into(),
                StateKeyError::NotAStop(stop) => ModelKeyError::KernelFailure(stop).into(),
            })
    }

    /// Cross-check the immutable export against the admitted application
    /// table before trusting ordinal-only witness labels.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_matches(&self, ir: &NativeModelIr) -> bool {
        self.native_actions_match(ir)
    }

    /// Find the exact exported predicate for one selected checked invariant.
    /// Other claim sites have their own selection and settlement.
    #[implements("FR-1070-AC-1", "FR-1097-AC-10")]
    pub fn native_scalar_invariant_index(
        &self,
        ir: &NativeModelIr,
        invariant: &str,
    ) -> Option<usize> {
        let (_, selected) = self.scalar_invariant(invariant)?;
        let mut matches = ir.invariants.iter().enumerate().filter(|(_, clause)| {
            clause.name == selected.name && clause.identity == selected.identity
        });
        let (index, _) = matches.next()?;
        matches.next().is_none().then_some(index)
    }

    pub(super) fn scalar_invariant(
        &self,
        invariant: &str,
    ) -> Option<(&super::ClauseInfo, &super::StateClauseEntry)> {
        let mut matches = self.clauses.invariants.iter().filter_map(|clause| {
            let entry = self.input.state_clauses.get(clause.source_index)?;
            (clause.name == invariant
                && entry.name == invariant
                && entry.invariant
                && entry.operation.is_none()
                && entry.observation == filament_checked::model::observation::Observation::Current
                && clause.identity == entry.identity)
                .then_some((clause, entry))
        });
        let selected = matches.next()?;
        matches.next().is_none().then_some(selected)
    }

    fn native_actions_match(&self, ir: &NativeModelIr) -> bool {
        let Some(object) = ir.layout.objects.first() else {
            return false;
        };
        let [variant] = object.variants.as_slice() else {
            return false;
        };
        let Some(effective) = variant.effective.as_ref() else {
            return false;
        };
        let apps = self
            .applications
            .get(effective)
            .map(|v| v.as_slice())
            .unwrap_or_default();
        if apps.len() != ir.operations.len() {
            return false;
        }
        let Some(actions) = self.bound_actions(effective) else {
            return false;
        };
        apps.iter().zip(actions).all(|(app, action)| {
            let Some(op) = ir.operations.iter().find(|op| op.declaration == app.key) else {
                return false;
            };
            if app.declaration.parameters().len() != op.parameters.len()
                || app.declaration.result().is_some()
                || !app
                    .declaration
                    .parameters()
                    .iter()
                    .zip(&op.parameters)
                    .all(|((name, _), parameter)| parameter.name.as_ref() == Some(name))
                || op.operation_text != app.text
                || action.operation() != &op.declaration
                || action.requires().len() != 0
                || action.ensures().len() != 0
            {
                return false;
            }
            action
                .preconditions()
                .map(|entry| (&entry.identity, &entry.name))
                .eq(op
                    .preconditions
                    .iter()
                    .map(|clause| (&clause.identity, &clause.name)))
                && action
                    .postconditions()
                    .map(|entry| (&entry.identity, &entry.name))
                    .eq(op
                        .postconditions
                        .iter()
                        .map(|clause| (&clause.identity, &clause.name)))
                && super::native_export::native_operation_frame(app, &ir.layout, &mut || {
                    Ok::<(), std::convert::Infallible>(())
                })
                .is_ok_and(|frame| frame == op.frame)
        })
    }

    /// Prepare a validated zero-argument label for a checked live receiver.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_action(
        &self,
        ir: &NativeModelIr,
        index: usize,
        receiver_index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<NativeScalarAction, super::ModelKeyExpansionError> {
        let transition =
            self.scalar_action_transition(ir, index, receiver_index, Vec::new(), ctx)?;
        let key = self.shared_transition_key(&transition)?;
        Ok(NativeScalarAction { key, transition })
    }

    /// Shared label construction for a checked operation and its typed arguments.
    /// This does not search, run a guard, or re-enumerate any frame.
    pub(super) fn scalar_action_transition(
        &self,
        ir: &NativeModelIr,
        index: usize,
        receiver_index: usize,
        arguments: Vec<String>,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelTransition, super::ModelKeyExpansionError> {
        use super::ModelKeyError;
        let malformed = || ModelKeyError::Unsupported("malformed scalar action binding");
        let op = ir.operations.get(index).ok_or_else(malformed)?;
        if op.parameters.len() != arguments.len() {
            return Err(malformed().into());
        }
        let receiver = self.scalar_receiver_text(ir, receiver_index, ctx)?;
        ModelTransition::new(
            op.operation_text.clone(),
            Some(receiver),
            arguments,
            frames::text_limits(),
        )
        .map_err(|error| ModelKeyError::Transition(error).into())
    }

    pub(super) fn scalar_receiver_text(
        &self,
        ir: &NativeModelIr,
        receiver_index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<String, ModelKeyExpansionError> {
        use super::ModelKeyError;
        let malformed = || ModelKeyError::Unsupported("malformed scalar action binding");
        let object = ir
            .layout
            .objects
            .get(receiver_index)
            .ok_or_else(malformed)?;
        let reference = &ir
            .layout
            .references
            .iter()
            .find(|reference| object.contains_reference(reference))
            .ok_or_else(malformed)?
            .reference;
        Ok(encode::bounded::reference_text(
            reference,
            self.identity_limits(),
            ctx,
        )?)
    }
}

pub(super) fn check_fused_preparation(
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<(), FusedPrepareError> {
    meter.check_reuse().map_err(|_| {
        FusedPrepareError::Preparation(NativeModelPreparationError::Compile(
            super::NativeKernelCompileError::PreparationStopped,
        ))
    })
}

// The fused execution has no earlier contract-finding pass. Keep arithmetic
// on the ordinary route until preparation proves every intermediate total.
fn fused_predicates_without_arithmetic(model: &NativeModelIr, selected: usize) -> bool {
    std::iter::once(&model.invariants[selected])
        .chain(
            model
                .operations
                .iter()
                .flat_map(|operation| &operation.preconditions),
        )
        .all(scalar_clause_without_arithmetic)
}

fn legacy_scalar_clauses_without_arithmetic(model: &NativeModelIr, selected: usize) -> bool {
    fused_predicates_without_arithmetic(model, selected)
        && model
            .operations
            .iter()
            .flat_map(|operation| &operation.postconditions)
            .all(scalar_clause_without_arithmetic)
}

fn scalar_clause_without_arithmetic(clause: &super::native_ir::NativeClause) -> bool {
    clause.nodes.iter().all(|node| {
        !matches!(
            node.expression,
            NativeExpression::IntegerAdd(..)
                | NativeExpression::IntegerSubtract(..)
                | NativeExpression::IntegerMultiply(..)
                | NativeExpression::IntegerModulo(..)
                | NativeExpression::IntegerQuotient(..)
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::sampled::world::{Model, Operation, World, BOOLEAN};
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-1070-AC-1", "FR-1097-AC-10")]
    fn scalar_selection_binds_each_claim_independently() {
        let fixture = World::new(&Model {
            package: "test/scalar-claims",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![],
            fields: vec![("ready", BOOLEAN.to_owned())],
            operations: vec![Operation {
                name: "advance",
                parameters: vec![],
                modifies: vec!["ready"],
            }],
            body: "invariant Second using v on M::Cell at current { self.ready }\n\
                   invariant First using v on M::Cell at current { not self.ready }\n\
                   post Advance using v on M::Cell::advance { self.ready = true }"
                .to_owned(),
            initial: json!({"ready": {"boolean": false}}),
        });
        let system = fixture.system();
        crate::simulation::test_route::with_ctx(|ctx| {
            let mut ir = system
                .native_model_ir(ctx, &mut || Ok::<(), std::convert::Infallible>(()))
                .unwrap()
                .unwrap();
            let first = system.native_scalar_invariant_index(&ir, "First").unwrap();
            let second = system.native_scalar_invariant_index(&ir, "Second").unwrap();
            assert_ne!(first, second);
            assert_eq!(
                ir.invariants[first].identity,
                system.scalar_invariant("First").unwrap().1.identity
            );
            assert_eq!(
                ir.invariants[second].identity,
                system.scalar_invariant("Second").unwrap().1.identity
            );
            ir.invariants[second].nodes[0].expression = NativeExpression::IntegerAdd(0, 0);
            assert!(fused_predicates_without_arithmetic(&ir, first));
            assert!(!fused_predicates_without_arithmetic(&ir, second));
            assert!(legacy_scalar_clauses_without_arithmetic(&ir, first));
            ir.operations[0].postconditions[0].nodes[0].expression =
                NativeExpression::IntegerAdd(0, 0);
            assert!(fused_predicates_without_arithmetic(&ir, first));
            assert!(!legacy_scalar_clauses_without_arithmetic(&ir, first));
            ir.invariants[second].identity = ir.invariants[first].identity.clone();
            assert_eq!(system.native_scalar_invariant_index(&ir, "Second"), None);
            assert_eq!(
                system.native_scalar_invariant_index(&ir, "First"),
                Some(first)
            );
        });
    }
}
