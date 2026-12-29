// SPDX-License-Identifier: AGPL-3.0-or-later
//! One-word state specialization for a pure invariant search.

use super::{
    encode, frames, native_ir::NativeModelIr, ModelSimState, ModelSystem, ModelTransition,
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

/// Only feed back the root and successors from this same prepared plan.
/// The full padded little-endian row is the exact state identity.
pub trait NativeScalarPlan: Send + Sync {
    /// Initial packed state validated at admission.
    fn root(&self) -> u64;
    /// Number of prepared, distinct canonical labels.
    fn action_count(&self) -> u32;
    /// Emit (action index, post-state) in canonical order until false.
    /// Return the number of guard positions actually reached.
    fn expand(&self, parent: u64, emit: &mut dyn FnMut(u32, u64) -> bool) -> u32;
    /// Evaluate once on discovery. None indicates a provider failure.
    fn holds(&self, state: u64) -> Option<bool>;
    /// Recover an emitted action for the selected witness.
    fn action(&self, index: u32) -> Option<&NativeScalarAction>;
}

// Optional measurement is outside the production action loop.
struct Observed<'a> {
    inner: Box<dyn NativeScalarPlan + 'a>,
    probe: &'a dyn super::NativeExecutionProbe,
}

impl NativeScalarPlan for Observed<'_> {
    fn root(&self) -> u64 {
        self.inner.root()
    }

    fn action_count(&self) -> u32 {
        self.inner.action_count()
    }

    fn expand(&self, parent: u64, emit: &mut dyn FnMut(u32, u64) -> bool) -> u32 {
        let mut successors = 0;
        let positions = self.inner.expand(parent, &mut |index, row| {
            successors += 1;
            emit(index, row)
        });
        self.probe.scalar_expanded(successors);
        self.probe.scalar_attempts(positions);
        positions
    }

    fn holds(&self, state: u64) -> Option<bool> {
        let holds = self.inner.holds(state)?;
        self.probe.scalar_observed();
        Some(holds)
    }

    fn action(&self, index: u32) -> Option<&NativeScalarAction> {
        self.inner.action(index)
    }
}

impl ModelSystem<'_> {
    /// Prepare before starting search. None retains ordinary expansion.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_plan(
        &self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Box<dyn NativeScalarPlan + '_>> {
        let kernel = self.native_successors.get()?;
        if !self.input().permits_untimed_native_invariant() {
            return None;
        }
        let clause = self
            .clauses
            .invariants
            .iter()
            .find(|c| c.name == invariant)?;
        self.check_package_context_population_bound(root, clause, ctx)
            .ok()?;
        let row = self.pack_state(root, ctx).ok()??;
        let word = row
            .with_row_bytes(|bytes| bytes.try_into().ok().map(u64::from_le_bytes))
            .ok()??;
        let inner = kernel.scalar_plan(self, word, invariant, ctx)?;
        match self.input().native_probe() {
            Some(probe) => {
                probe.scalar_ready(inner.action_count());
                Some(Box::new(Observed { inner, probe }))
            }
            None => Some(inner),
        }
    }

    /// Check the state with the longest decimal fields through the ordinary codec.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_key_fits(&self, largest: u64, ctx: &EvalContext<'_>) -> bool {
        matches!(self.native_scalar_state_key(largest, ctx), Ok(Some(_)))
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

    /// Prepare a zero-argument label for the sole live receiver.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_action(
        &self,
        ir: &NativeModelIr,
        index: usize,
    ) -> Option<NativeScalarAction> {
        let [object] = ir.layout.objects.as_slice() else {
            return None;
        };
        let reference = &ir
            .layout
            .references
            .iter()
            .find(|r| object.contains_reference(r))?
            .reference;
        let op = ir.operations.get(index)?;
        let application = self
            .applications
            .get(reference.object_type())?
            .iter()
            .find(|a| a.key == op.declaration)?;
        if !application.declaration.parameters().is_empty() || !op.parameters.is_empty() {
            return None;
        }
        let receiver = encode::reference_enc(reference)
            .canonical_text(frames::text_limits())
            .ok()?;
        let transition = ModelTransition::new(
            application.text.clone(),
            Some(receiver),
            Vec::new(),
            frames::text_limits(),
        )
        .ok()?;
        let key = self.shared_transition_key(&transition).ok()?;
        Some(NativeScalarAction { key, transition })
    }
}
