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
    /// Borrow the compiled precondition/postcondition phase verifier for one
    /// operation of this model.
    ///
    /// The binding owns the checked context used to decode its input rows.
    ///
    /// # Errors
    /// The operation does not exist or its packed layout cannot be represented.
    pub fn candidate_phase_verifier(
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

    /// Compatibility name for callers that only use postcondition rows.
    pub fn postcondition_verifier(
        &self,
        operation: u32,
    ) -> Result<NativeModelVerifier<'_>, NativeModelProviderError> {
        self.candidate_phase_verifier(operation)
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

impl fsl_eval::simulation::NativeCandidatePhaseObserver for NativeModelVerifier<'_> {
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        (self.binding.operation_index() == operation).then_some(&self.binding)
    }

    fn verify(
        &mut self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, fsl_eval::simulation::NativeKernelProviderFailure> {
        match <Self as NativeCandidatePhaseVerifier>::verify(self, batch) {
            Ok(reply) => Ok(reply),
            Err(NativeCandidateVerifierError::SemanticStop(_)) => {
                Err(fsl_eval::simulation::NativeKernelProviderFailure::MalformedOutput)
            }
            Err(NativeCandidateVerifierError::Provider(error)) => Err(match error {
                NativeModelProviderError::Allocation => {
                    fsl_eval::simulation::NativeKernelProviderFailure::Allocation
                }
                _ => fsl_eval::simulation::NativeKernelProviderFailure::Backend,
            }),
        }
    }
}

impl NativeModelVerifier<'_> {
    fn evaluate_batch(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeModelProviderError> {
        let phase = batch.phase();
        if !matches!(
            phase,
            NativeCandidatePhase::Precondition | NativeCandidatePhase::Postcondition
        ) {
            return Err(NativeModelProviderError::UnsupportedPhase(phase));
        }
        self.binding
            .validate_batch(batch)
            .map_err(NativeModelProviderError::Binding)?;
        let entries = match phase {
            NativeCandidatePhase::Precondition => {
                self.prepared.clauses.precondition_indices(self.operation)
            }
            NativeCandidatePhase::Postcondition => {
                self.prepared.clauses.postcondition_indices(self.operation)
            }
            NativeCandidatePhase::FrameMembership
            | NativeCandidatePhase::FieldValues
            | NativeCandidatePhase::Invariant => None,
        }
        .ok_or(NativeModelProviderError::EntryUnavailable)?;
        let logical_bits = self.binding.layout().bit_len;
        let mut outcomes = Vec::new();
        outcomes
            .try_reserve_exact(batch.rows().len())
            .map_err(|_| NativeModelProviderError::Allocation)?;
        for row in batch.rows() {
            let post = match phase {
                NativeCandidatePhase::Precondition => {
                    if row.postcondition.is_some() || row.candidate_state.is_some() {
                        return Err(NativeModelProviderError::InvalidRow);
                    }
                    None
                }
                NativeCandidatePhase::Postcondition => {
                    let Some(identity) = row.postcondition else {
                        return Err(NativeModelProviderError::InvalidRow);
                    };
                    if identity.index as usize >= entries.len() {
                        return Err(NativeModelProviderError::InvalidRow);
                    }
                    row.candidate_state
                        .as_deref()
                        .ok_or(NativeModelProviderError::InvalidRow)
                        .map(Some)?
                }
                NativeCandidatePhase::FrameMembership
                | NativeCandidatePhase::FieldValues
                | NativeCandidatePhase::Invariant => unreachable!("phase was checked above"),
            };
            if has_nonzero_padding(&row.predecessor_state, logical_bits)
                || post.is_some_and(|post| has_nonzero_padding(post, logical_bits))
            {
                return Err(NativeModelProviderError::InvalidRow);
            }
            let receiver = u64::from(row.receiver);
            let accepted = match phase {
                NativeCandidatePhase::Precondition => {
                    let identity = row
                        .precondition
                        .ok_or(NativeModelProviderError::InvalidRow)?;
                    let index = usize::try_from(identity.index)
                        .ok()
                        .and_then(|index| entries.get(index))
                        .ok_or(NativeModelProviderError::InvalidRow)?;
                    self.prepared.clauses.evaluate(
                        *index,
                        &row.predecessor_state,
                        &row.predecessor_state,
                        &row.bound_locals,
                        receiver,
                    )?
                }
                NativeCandidatePhase::Postcondition => {
                    let identity = row
                        .postcondition
                        .ok_or(NativeModelProviderError::InvalidRow)?;
                    let index = usize::try_from(identity.index)
                        .ok()
                        .and_then(|index| entries.get(index))
                        .ok_or(NativeModelProviderError::InvalidRow)?;
                    self.prepared.clauses.evaluate(
                        *index,
                        &row.predecessor_state,
                        post.ok_or(NativeModelProviderError::InvalidRow)?,
                        &row.bound_locals,
                        receiver,
                    )?
                }
                NativeCandidatePhase::FrameMembership
                | NativeCandidatePhase::FieldValues
                | NativeCandidatePhase::Invariant => {
                    unreachable!("phase was checked above")
                }
            };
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
