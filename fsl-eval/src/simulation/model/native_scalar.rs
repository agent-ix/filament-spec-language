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
    /// Emit (action index, post-state) in canonical order until false.
    fn expand(&self, parent: u64, emit: &mut dyn FnMut(u32, u64) -> bool);
    /// Evaluate once on discovery. None indicates a provider failure.
    fn holds(&self, state: u64) -> Option<bool>;
    /// Recover an emitted action for the selected witness.
    fn action(&self, index: u32) -> Option<&NativeScalarAction>;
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
        kernel.scalar_plan(self, word, invariant, ctx)
    }

    /// Check the state with the longest decimal fields through the ordinary codec.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_key_fits(&self, largest: u64, ctx: &EvalContext<'_>) -> bool {
        let Ok(Some(layout)) = self.packed_layout(ctx) else {
            return false;
        };
        let Ok(Some(state)) =
            layout.unpack_bytes(&largest.to_le_bytes(), ctx.bounds(), ctx.builder())
        else {
            return false;
        };
        self.encode_state_key(&state, self.identity_limits(), ctx)
            .is_ok()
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
