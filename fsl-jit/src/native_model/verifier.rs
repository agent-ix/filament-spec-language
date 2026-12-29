// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only evaluation of the same packed input used by the CPU relation.

use super::{CompileError, PreparedNativeModel};
use fsl_eval::simulation::{
    NativeCandidateBindingError, NativeCandidatePhase, NativeCandidatePhaseDisposition,
    NativeCandidatePhaseOutcome, NativeCandidatePhaseReply, NativeCandidatePhaseVerifier,
    NativeCandidateVerifierBinding, NativeCandidateVerifierError, NativePackedLayoutViewError,
    NativePreparedCandidateBatch,
};
use std::sync::Arc;

/// Operational failure of a compiled candidate verifier.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeModelProviderError {
    /// Packed layout cannot be represented by the shared row contract.
    Layout(NativePackedLayoutViewError),
    /// The batch or operation did not match the prepared model.
    Binding(NativeCandidateBindingError),
    /// The batch requested a phase this verifier does not expose.
    UnsupportedPhase(NativeCandidatePhase),
    /// A row did not identify a valid clause or packed input.
    InvalidRow,
    /// The compiled entry was unavailable or its ABI rejected the call.
    EntryUnavailable,
    /// The provider could not allocate the complete reply.
    Allocation,
}

impl From<CompileError> for NativeModelProviderError {
    fn from(error: CompileError) -> Self {
        match error {
            CompileError::Allocation => Self::Allocation,
            _ => Self::EntryUnavailable,
        }
    }
}

/// A compiled CPU postcondition verifier tied to one prepared operation.
pub struct NativeModelVerifier<'a> {
    prepared: &'a PreparedNativeModel,
    binding: NativeCandidateVerifierBinding,
    operation: usize,
}

impl PreparedNativeModel {
    /// Borrow the compiled postconditions for an operation of this model.
    ///
    /// The binding owns the checked context used to decode its input rows.
    ///
    /// # Errors
    /// The operation does not exist or its packed layout cannot be represented.
    pub fn postcondition_verifier(
        &self,
        operation: u32,
    ) -> Result<NativeModelVerifier<'_>, NativeModelProviderError> {
        let layout = self
            .ir
            .layout
            .packed_view()
            .map_err(NativeModelProviderError::Layout)?;
        let binding = NativeCandidateVerifierBinding::new(Arc::clone(&self.ir), layout, operation)
            .map_err(NativeModelProviderError::Binding)?;
        let operation = usize::try_from(operation).map_err(|_| {
            NativeModelProviderError::Binding(NativeCandidateBindingError::UnknownOperation)
        })?;
        Ok(NativeModelVerifier {
            prepared: self,
            binding,
            operation,
        })
    }
}

impl NativeCandidatePhaseVerifier for NativeModelVerifier<'_> {
    type ProviderError = NativeModelProviderError;

    fn binding(&self) -> &NativeCandidateVerifierBinding {
        &self.binding
    }

    fn verify(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeCandidateVerifierError<Self::ProviderError>> {
        self.evaluate_batch(batch)
            .map_err(NativeCandidateVerifierError::Provider)
    }
}

impl NativeModelVerifier<'_> {
    fn evaluate_batch(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeModelProviderError> {
        let phase = batch.phase();
        if phase != NativeCandidatePhase::Postcondition {
            return Err(NativeModelProviderError::UnsupportedPhase(phase));
        }
        self.binding
            .validate_batch(batch)
            .map_err(NativeModelProviderError::Binding)?;
        let entries = self
            .prepared
            .clauses
            .postcondition_indices(self.operation)
            .ok_or(NativeModelProviderError::EntryUnavailable)?;
        let logical_bits = self.binding.layout().bit_len;
        let mut outcomes = Vec::new();
        outcomes
            .try_reserve_exact(batch.rows().len())
            .map_err(|_| NativeModelProviderError::Allocation)?;
        for row in batch.rows() {
            let (Some(identity), Some(post)) = (row.postcondition, &row.candidate_state) else {
                return Err(NativeModelProviderError::InvalidRow);
            };
            if has_nonzero_padding(&row.predecessor_state, logical_bits)
                || has_nonzero_padding(post, logical_bits)
            {
                return Err(NativeModelProviderError::InvalidRow);
            }
            let index = usize::try_from(identity.index)
                .ok()
                .and_then(|index| entries.get(index))
                .ok_or(NativeModelProviderError::InvalidRow)?;
            let accepted = self.prepared.clauses.evaluate(
                *index,
                &row.predecessor_state,
                post,
                &row.bound_locals,
                u64::from(row.receiver),
            )?;
            outcomes.push(NativeCandidatePhaseOutcome {
                parent: row.parent,
                ordinal: row.ordinal,
                disposition: if accepted {
                    NativeCandidatePhaseDisposition::Accepted
                } else {
                    NativeCandidatePhaseDisposition::Rejected
                },
            });
        }
        Ok(NativeCandidatePhaseReply { phase, outcomes })
    }
}

pub(super) fn has_nonzero_padding(bytes: &[u8], logical_bits: usize) -> bool {
    let used = logical_bits % 8;
    used != 0 && bytes.last().is_some_and(|last| last >> used != 0)
}
