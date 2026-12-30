// SPDX-License-Identifier: AGPL-3.0-or-later
//! One-word state specialization for a pure invariant search.

use super::{
    encode, frames,
    native_ir::{NativeModelIr, NativeParentOrdinal, NativeRowOrdinal},
    ModelSimState, ModelSystem, ModelTransition,
};
use crate::context::EvalContext;
use crate::simulation::runtime_contract::ActionOccurrence;
use ix_trace_rs::implements;
use std::sync::Arc;

/// Immutable action metadata, shared across all discoveries.
pub struct NativeScalarAction {
    /// Exact FR-101 sort key.
    pub key: Arc<[u8]>,
    /// Original label for witness lifting.
    pub transition: ModelTransition,
}

/// The complete action relation of a fixed, one-word model layout.
/// Roots must be packed by the admitted model. Successors can feed back
/// into this same relation without decoding or re-encoding a value.
pub trait NativeScalarRelation: Send + Sync {
    /// Emit checked successors in canonical action order until the sink stops,
    /// returning the number of guard positions reached.
    fn expand(&self, parent: u64, emit: &mut dyn FnMut(u32, u64) -> bool) -> u32;

    /// Lift an emitted action to its canonical concrete transition.
    fn action(&self, index: u32) -> Option<&NativeScalarAction>;
}

/// A compiled scalar relation bound to the admitted model that issues its
/// enabled action occurrences.
pub struct BoundNativeScalarRelation {
    plan: Box<dyn NativeScalarRelation>,
    binding: u64,
}

impl BoundNativeScalarRelation {
    /// Visit this parent's complete canonical successor stream.
    #[implements("FR-1097-AC-9")]
    pub fn expand(
        &self,
        parent: NativeParentOrdinal,
        word: u64,
        emit: &mut dyn FnMut(ActionOccurrence, u64) -> bool,
    ) {
        self.plan.expand(word, &mut |action, successor| {
            let occurrence = ActionOccurrence::general(
                self.binding,
                parent,
                self.binding,
                NativeRowOrdinal(u128::from(action)),
            );
            emit(occurrence, successor)
        });
    }

    /// Recover a retained transition from an occurrence of the same relation and parent.
    pub fn action(
        &self,
        parent: NativeParentOrdinal,
        occurrence: ActionOccurrence,
    ) -> Option<&NativeScalarAction> {
        let index = occurrence.index_in(self.binding, parent)?;
        self.plan.action(u32::try_from(index).ok()?)
    }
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
    /// Bind the checked packed action relation independently of an invariant.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_relation(
        &self,
        root: u64,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<BoundNativeScalarRelation>, super::ModelKeyExpansionError> {
        let Some(kernel) = self.native_successors.get() else {
            return Ok(None);
        };
        let Some(plan) = kernel.scalar_relation(self, root, ctx)? else {
            return Ok(None);
        };
        let binding = super::borrowed_relation::next_relation_position().ok_or_else(|| {
            super::ModelKeyError::Unsupported("packed relation identity exhausted")
        })?;
        Ok(Some(BoundNativeScalarRelation { plan, binding }))
    }

    /// Pack a concrete state in this exact model's one-word layout.
    pub fn native_scalar_word(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u64>, crate::simulation::ExpansionFailure> {
        let Some(layout) = self.packed_layout(ctx)? else {
            return Ok(None);
        };
        layout
            .scalar_root(state.state(), ctx.bounds(), ctx.builder())
            .map_err(Into::into)
    }

    /// Lift a discovered scalar row for ordinary current-state predicate reads.
    pub fn native_scalar_state(
        &self,
        word: u64,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ModelSimState>, crate::simulation::ExpansionFailure> {
        let Some(layout) = self.packed_layout(ctx)? else {
            return Ok(None);
        };
        if layout.packed_row_bytes() != 8 {
            return Ok(None);
        }
        layout
            .unpack_bytes(&word.to_le_bytes(), ctx.bounds(), ctx.builder())
            .map(|state| state.map(ModelSimState::restored))
            .map_err(Into::into)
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
        selected.identity == property.identity
            && selected.name == property.name
            && self.scalar_actions_match(ir, false)
    }

    /// Check the packed action table against the admitted effective operations.
    #[implements("FR-1070-AC-1")]
    pub fn native_scalar_actions_match(&self, ir: &NativeModelIr) -> bool {
        self.scalar_actions_match(ir, true)
    }

    fn scalar_actions_match(&self, ir: &NativeModelIr, require_total_contracts: bool) -> bool {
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
        apps.iter().all(|app| {
            let Some(op) = ir.operations.iter().find(|op| op.declaration == app.key) else {
                return false;
            };
            if !app.declaration.parameters().is_empty()
                || app.declaration.result().is_some()
                || (require_total_contracts
                    && (!app.clauses.requires.is_empty() || !app.clauses.ensures.is_empty()))
                || op.operation_text != app.text
                || !op.parameters.is_empty()
                || !op.preconditions.is_empty()
            {
                return false;
            }
            let mut count = 0;
            for entry in self.input().state_clauses.iter().filter(|entry| {
                entry
                    .operation
                    .as_ref()
                    .is_some_and(|(owner, name)| owner == &app.declaring && name == &app.name)
            }) {
                if entry.observation != super::Observation::Post
                    || !op
                        .postconditions
                        .iter()
                        .any(|c| c.identity == entry.identity && c.name == entry.name)
                {
                    return false;
                }
                count += 1;
            }
            count == op.postconditions.len()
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
        self.zero_argument_label(ir, index, receiver_index, ctx)
    }

    /// Shared label construction for a checked operation with no arguments.
    /// This does not search, run a guard, or re-enumerate any frame.
    pub(super) fn zero_argument_label(
        &self,
        ir: &NativeModelIr,
        index: usize,
        receiver_index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<NativeScalarAction, super::ModelKeyExpansionError> {
        use super::ModelKeyError;
        let malformed = || ModelKeyError::Unsupported("malformed scalar action binding");
        let Some(object) = ir.layout.objects.get(receiver_index) else {
            return Err(malformed().into());
        };
        let reference = &ir
            .layout
            .references
            .iter()
            .find(|r| object.contains_reference(r))
            .ok_or_else(malformed)?
            .reference;
        let op = ir.operations.get(index).ok_or_else(malformed)?;
        let receiver = encode::bounded::reference_text(reference, self.identity_limits(), ctx)?;
        let transition = ModelTransition::new(
            op.operation_text.clone(),
            Some(receiver),
            Vec::new(),
            frames::text_limits(),
        )
        .map_err(ModelKeyError::Transition)?;
        let key = self.shared_transition_key(&transition)?;
        Ok(NativeScalarAction { key, transition })
    }
}
