// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live packed successor events and their EN-1 materialization adapter.

use super::native_ir::{
    NativeCandidateResult, NativeCandidateWrite, NativeInvariantOutcome, NativeModelIr,
};
use super::{ModelFinding, ModelSimState, ModelSystem, NativeSuccessorKernel, BROKEN};
use crate::context::EvalContext;
use crate::simulation::{Expansion, ExpansionFailure};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

/// Zero-based occurrence in one live parent expansion's charge order.
/// Invocation charges and rejected frame candidates consume positions without
/// yielding a successor event.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeExpansionOrdinal(pub u64);

/// Parent of a live expansion in the provider's admitted model.
pub enum NativeExpansionParent<'a> {
    /// An initial or materialized model state to pack before enumeration.
    State(&'a ModelSimState),
    /// A packed successor emitted by this same prepared provider.
    Packed(&'a [u8]),
}

/// One accepted candidate before decoding its state or transition.
pub struct NativeExpansionCandidate<'a> {
    /// The candidate's position in the parent expansion.
    pub ordinal: NativeExpansionOrdinal,
    /// The admitted model that owns the layout and operation indices.
    pub model: &'a NativeModelIr,
    /// Index into the admitted model's operations.
    pub operation: u32,
    /// Receiver slot in the packed layout.
    pub receiver: u32,
    /// Finite argument ranks in checked parameter order.
    pub argument_ranks: &'a [u128],
    /// Packed parent bytes in the admitted layout.
    pub predecessor: &'a [u8],
    /// Packed successor bytes in the same layout.
    pub post_state: Vec<u8>,
    /// Explicit writes, including writes of the original value.
    pub writes: Vec<NativeCandidateWrite>,
    /// Invariant outcomes in checked clause and receiver order.
    pub invariants: Vec<NativeInvariantOutcome>,
}

/// First failure of a live parent expansion. Events already delivered form
/// its exact accepted prefix. The caller owns whether to retain that prefix.
#[derive(Debug, Eq, PartialEq)]
pub struct NativeExpansionStop {
    /// The failing invocation or candidate, or the next charge position when
    /// enumeration stops before reaching it.
    pub ordinal: NativeExpansionOrdinal,
    /// The original expansion or visitor failure.
    pub failure: ExpansionFailure,
}

/// Synchronous consumer of one accepted event. The provider waits for its
/// result before enumerating the next candidate. The context is the same one
/// used for native enumeration and charges.
pub type NativeExpansionVisitor<'a> = dyn FnMut(NativeExpansionCandidate<'_>, &mut EvalContext<'_>) -> Result<(), ExpansionFailure>
    + 'a;

impl ModelSystem<'_> {
    /// Visit a prepared provider's packed successors directly. Returns the
    /// total argument vector and frame candidate charges on completion.
    /// The option is absent when the installed provider lacks live expansion.
    #[implements("FR-1070-AC-1")]
    pub fn native_expand_live(
        &self,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativeExpansionVisitor<'_>,
    ) -> Option<Result<u64, NativeExpansionStop>> {
        self.native_successors
            .get()?
            .expand_live(self, parent, ctx, visit)
    }

    fn append_native_candidate(
        &self,
        predecessor: &ModelSimState,
        candidate: NativeExpansionCandidate<'_>,
        expansion: &mut Expansion<ModelTransition, ModelSimState, ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let model = candidate.model;
        let operation = model
            .operations
            .get(candidate.operation as usize)
            .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
        let (transition, arguments) = self.native_transition_for_candidate(
            operation,
            &model.layout,
            candidate.receiver,
            candidate.argument_ranks,
            ctx,
        )?;

        let mut created = Vec::new();
        let mut deleted = Vec::new();
        for (index, object) in model.layout.objects.iter().enumerate() {
            let before = presence(candidate.predecessor, object.presence_bit)?;
            let after = presence(&candidate.post_state, object.presence_bit)?;
            let index = || u32::try_from(index).map_err(|_| ExpansionFailure::fault(BROKEN));
            match (before, after) {
                (false, true) => created.push(index()?),
                (true, false) => deleted.push(index()?),
                _ => {}
            }
        }

        let result = NativeCandidateResult {
            operation: candidate.operation,
            operation_text: operation.operation_text.clone(),
            transition,
            receiver: candidate.receiver,
            arguments,
            result: None,
            post_state: candidate.post_state,
            writes: candidate.writes,
            created,
            deleted,
            invariants: Vec::new(),
            charged_candidates: candidate
                .ordinal
                .0
                .checked_add(1)
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?,
        };
        let (transition, reached) =
            self.native_materialize_candidate(predecessor, &model.layout, result, ctx)?;
        let candidate_findings = self.native_materialize_invariant_findings(
            &reached,
            &model.layout,
            &model.invariants,
            &candidate.invariants,
            ctx,
        )?;
        expansion.successors.push((transition, reached));
        expansion.findings.extend(candidate_findings);
        Ok(())
    }
}

fn presence(row: &[u8], bit: usize) -> Result<bool, ExpansionFailure> {
    let byte = row
        .get(bit / 8)
        .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
    Ok(byte & (1 << (bit % 8)) != 0)
}

pub(super) fn collect<K: NativeSuccessorKernel + ?Sized>(
    kernel: &K,
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionFailure> {
    let mut expansion = Expansion {
        successors: Vec::new(),
        findings: Vec::new(),
    };
    kernel
        .expand_live(
            system,
            NativeExpansionParent::State(state),
            ctx,
            &mut |candidate, ctx| {
                system.append_native_candidate(state, candidate, &mut expansion, ctx)
            },
        )
        .ok_or_else(|| ExpansionFailure::fault(BROKEN))?
        .map_err(|stop| stop.failure)?;
    Ok(expansion)
}
