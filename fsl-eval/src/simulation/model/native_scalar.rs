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

/// Only feed back the root and successors from this same prepared plan.
/// The full padded little-endian row is the exact state identity.
pub trait NativeScalarPlan: Send + Sync {
    /// Initial packed state validated at admission.
    fn root(&self) -> u64;
    /// Variable field bits, excluding fixed membership and variant.
    fn key_bits(&self) -> u32;
    /// Exact variable bits. Narrow only after checking the dense table width.
    fn scalar_key(&self, row: u64) -> u64;
    /// Number of prepared, distinct canonical labels.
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
    /// Visit each position in order, with None for a disabled action. Stop
    /// before evaluating the next guard when the visitor returns false.
    fn visit_positions(
        &self,
        parent: u64,
        emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
    ) -> Result<u32, super::NativeKernelProviderFailure>;
    /// Evaluate once on discovery. None indicates a provider failure.
    fn holds(&self, state: u64) -> Option<bool>;
    /// Recover an emitted action for the selected witness.
    fn action(&self, index: u32) -> Option<&NativeScalarAction>;
    /// Checked operation, physical receiver and finite argument tuple ordinals.
    /// Plans without these bindings cannot issue fused packed successors.
    fn action_binding(&self, _index: u32) -> Option<(usize, usize, usize)> {
        None
    }
    /// Bytes retained by the plan and its immutable tables, excluding code
    /// and IR already owned by the provider, and shared action key buffers.
    /// An unreported allocation cannot be admitted to fused preparation.
    fn retained_fused_bytes(&self) -> Option<u64> {
        None
    }
}

// Optional measurement is outside the production action loop.
struct Observed<'a> {
    inner: Box<dyn NativeScalarPlan + 'a>,
    probe: &'a dyn super::NativeExecutionProbe,
}

impl NativeScalarPlan for Observed<'_> {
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
        let [clause] = self.clauses.invariants.as_slice() else {
            return Ok(None);
        };
        let entry = &self.input.state_clauses[clause.source_index];
        if !root.admitted_by(&self.observation_owner)
            || !self.input().permits_untimed_native_invariant()
            || !self
                .input()
                .matches_native_invariant(invariant, &entry.identity, &entry.claim)
            || self.initial_domain
            || self.initial_base.len() != 1
            || !self.initial_stages.is_empty()
            || !self.member_bounds.is_empty()
            || !self.native_fixed_population_preflight()
            || *ctx.bounds().limits() != fsl_foundation::setting::default_value_limits()
            || self.identity_limits() != Default::default()
        {
            return Ok(None);
        }
        let anchor = root
            .required_anchor()
            .map_err(|error| FusedPrepareError::Binding(error.into()))?;
        if anchor.kind != super::AnchorKind::Initialization {
            return Ok(None);
        }
        let Some(layout) = self
            .packed_layout(ctx)
            .map_err(|error| FusedPrepareError::Binding(error.into()))?
        else {
            return Ok(None);
        };
        if layout.packed_row_bytes() != 8 {
            return Ok(None);
        }
        let check = |meter: &mut dyn NativeKernelPreparationMeter| {
            meter.check_reuse().map_err(|_| {
                FusedPrepareError::Preparation(NativeModelPreparationError::Compile(
                    super::NativeKernelCompileError::PreparationStopped,
                ))
            })
        };
        if self.native_successors.get().is_none() {
            if self.input().native_kernel_compiler().is_none() {
                return Ok(None);
            }
            check(preparation)?;
            let prepared = self.prepare_native_successors(ctx, preparation);
            check(preparation)?;
            match prepared {
                Ok(true) => {}
                Ok(false)
                | Err(NativeModelPreparationError::Export(
                    NativeIrExportError::Unsupported { .. }
                    | NativeIrExportError::UnrepresentableLayout,
                )) => return Ok(None),
                Err(error) => return Err(FusedPrepareError::Preparation(error)),
            }
        }
        check(preparation)?;
        let installed = self
            .native_successors
            .get()
            .ok_or_else(|| FusedPrepareError::Binding(super::walk::stop(super::BROKEN).into()))?;
        let arithmetic_free = fused_predicates_without_arithmetic(&installed.model);
        check(preparation)?;
        if !arithmetic_free {
            return Ok(None);
        }
        let relation = self.native_scalar_relation_ordered(root, invariant, ctx);
        check(preparation)?;
        let Some(relation) = relation.map_err(FusedPrepareError::Binding)? else {
            return Ok(None);
        };
        if !self.retain_fused_plan(relation.plan(), preparation)? {
            return Ok(None);
        }
        check(preparation)?;
        Ok(Some(relation))
    }

    #[implements("FR-1070-AC-7")]
    pub(super) fn retain_fused_plan(
        &self,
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
            // Each canonical label is unique. Its byte buffer is already
            // retained if the original model cache holds the same Arc.
            let cached = self
                .transition_keys
                .lock()
                .expect("transition key cache lock")
                .entries
                .get(&action.transition)
                .is_some_and(|key| Arc::ptr_eq(key, &action.key));
            if cached {
                continue;
            }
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
        let Some(kernel) = self.native_successors.get() else {
            return Ok(None);
        };
        let [clause] = self.clauses.invariants.as_slice() else {
            return Ok(None);
        };
        if clause.name != invariant || !self.input().permits_untimed_native_invariant() {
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
        use super::{ModelKeyError, ModelKeyExpansionError};
        use crate::simulation::{ExpansionFailure, StateKeyError};
        let Some(layout) = self.packed_layout(ctx)? else {
            return Ok(None);
        };
        if layout.packed_row_bytes() != 8 {
            return Ok(None);
        }
        let Some(state) = layout
            .unpack_bytes(&word.to_le_bytes(), ctx.bounds(), ctx.builder())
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
        let [property] = ir.invariants.as_slice() else {
            return false;
        };
        let [selected] = self.clauses.invariants.as_slice() else {
            return false;
        };
        if selected.identity != property.identity || selected.name != property.name {
            return false;
        }
        self.native_actions_match(ir)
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
        self.bound_action_label(ir, index, receiver_index, Vec::new(), ctx)
    }

    /// Shared label construction for a checked operation and its typed arguments.
    /// This does not search, run a guard, or re-enumerate any frame.
    pub(super) fn bound_action_label(
        &self,
        ir: &NativeModelIr,
        index: usize,
        receiver_index: usize,
        arguments: Vec<String>,
        ctx: &EvalContext<'_>,
    ) -> Result<NativeScalarAction, super::ModelKeyExpansionError> {
        use super::ModelKeyError;
        let malformed = || ModelKeyError::Unsupported("malformed scalar action binding");
        let op = ir.operations.get(index).ok_or_else(malformed)?;
        if op.parameters.len() != arguments.len() {
            return Err(malformed().into());
        }
        let receiver = self.scalar_receiver_text(ir, receiver_index, ctx)?;
        let transition = ModelTransition::new(
            op.operation_text.clone(),
            Some(receiver),
            arguments,
            frames::text_limits(),
        )
        .map_err(ModelKeyError::Transition)?;
        let key = self.shared_transition_key(&transition)?;
        Ok(NativeScalarAction { key, transition })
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

// The fused execution has no earlier contract-finding pass. Keep arithmetic
// on the ordinary route until preparation proves every intermediate total.
fn fused_predicates_without_arithmetic(model: &NativeModelIr) -> bool {
    model
        .invariants
        .iter()
        .chain(
            model
                .operations
                .iter()
                .flat_map(|operation| &operation.preconditions),
        )
        .flat_map(|clause| &clause.nodes)
        .all(|node| {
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
