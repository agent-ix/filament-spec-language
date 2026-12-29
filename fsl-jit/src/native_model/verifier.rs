// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only evaluation of the same packed input used by the CPU relation.

use super::{CompileError, PreparedNativeModel};
use fsl_eval::simulation::{
    NativeCandidateBindingError, NativeCandidateBindingProjectionError, NativeCandidatePhase,
    NativeCandidatePhaseDisposition, NativeCandidatePhaseOutcome, NativeCandidatePhaseReply,
    NativeCandidatePhaseVerifier, NativeCandidateVerifierBinding, NativeCandidateVerifierError,
    NativeKernelPreparationMeter, NativePackedLayoutViewError, NativePreparedCandidateBatch,
};
use ix_trace_rs::implements;

struct VerifierBindingBuildGuard<'a> {
    cache: &'a std::sync::Mutex<super::provider::VerifierBindingCache>,
    armed: bool,
}

impl<'a> VerifierBindingBuildGuard<'a> {
    fn new(cache: &'a std::sync::Mutex<super::provider::VerifierBindingCache>) -> Self {
        Self { cache, armed: true }
    }

    fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for VerifierBindingBuildGuard<'_> {
    fn drop(&mut self) {
        if !self.armed {
            return;
        }
        if let Ok(mut state) = self.cache.lock() {
            if matches!(*state, super::provider::VerifierBindingCache::Building) {
                *state = super::provider::VerifierBindingCache::Empty;
            }
        }
    }
}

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
    /// The caller-owned verifier-projection meter stopped before allocation.
    PreparationStopped,
    /// Another call is currently constructing the one cached verifier binding.
    /// Retry after the in-progress construction returns.
    VerifierBindingBusy,
}

impl From<CompileError> for NativeModelProviderError {
    fn from(error: CompileError) -> Self {
        match error {
            CompileError::Allocation => Self::Allocation,
            _ => Self::EntryUnavailable,
        }
    }
}

fn verifier_projection_failure(
    error: NativeCandidateBindingProjectionError<
        fsl_eval::simulation::NativeKernelPreparationStopped,
    >,
) -> NativeModelProviderError {
    match error {
        NativeCandidateBindingProjectionError::Meter(_) => {
            NativeModelProviderError::PreparationStopped
        }
        NativeCandidateBindingProjectionError::Allocation => NativeModelProviderError::Allocation,
        NativeCandidateBindingProjectionError::Binding(error) => {
            NativeModelProviderError::Binding(error)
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
    /// The first explicit verifier request projects and caches the checked
    /// packed layout under `meter`. CPU-only prepared models do not allocate
    /// or retain this optional verifier view.
    ///
    /// # Errors
    /// The operation does not exist, projection allocation fails, the caller's
    /// preparation meter stops, or the packed layout cannot be represented.
    #[implements("FR-1070-AC-16")]
    pub fn candidate_phase_verifier(
        &self,
        operation: u32,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<NativeModelVerifier<'_>, NativeModelProviderError> {
        let operation_index = usize::try_from(operation).map_err(|_| {
            NativeModelProviderError::Binding(NativeCandidateBindingError::UnknownOperation)
        })?;
        if self.ir.operations.get(operation_index).is_none() {
            return Err(NativeModelProviderError::Binding(
                NativeCandidateBindingError::UnknownOperation,
            ));
        }
        let request_owner = meter.reuse_capability();
        let cached = {
            let mut state = self
                .verifier_binding
                .lock()
                .map_err(|_| NativeModelProviderError::EntryUnavailable)?;
            match &*state {
                super::provider::VerifierBindingCache::Ready { binding, owner } => {
                    let same_owner = owner
                        .as_ref()
                        .zip(request_owner.as_ref())
                        .is_some_and(|(cached, requested)| cached.same_owner(requested));
                    Some((binding.clone(), same_owner))
                }
                super::provider::VerifierBindingCache::Building => {
                    return Err(NativeModelProviderError::VerifierBindingBusy);
                }
                super::provider::VerifierBindingCache::Empty => {
                    *state = super::provider::VerifierBindingCache::Building;
                    None
                }
            }
        };
        let binding = if let Some((binding, same_owner)) = cached {
            if same_owner {
                meter
                    .check_reuse()
                    .map_err(|_| NativeModelProviderError::PreparationStopped)?;
            } else {
                // A different caller must fit the full current work/byte
                // limits even though the immutable projection is already
                // cached. Admission walks metadata only and allocates nothing.
                let meter = std::cell::RefCell::new(meter);
                binding
                    .admit_reuse_metered(&mut || meter.borrow_mut().visit(), &mut |bytes| {
                        meter.borrow_mut().retain_code(bytes)
                    })
                    .map_err(verifier_projection_failure)?;
            }
            binding
        } else {
            let mut build_guard = VerifierBindingBuildGuard::new(&self.verifier_binding);
            // Meter callbacks run without the mutex. Reentrant or concurrent
            // cold requests see Building and return the typed busy result.
            let meter = std::cell::RefCell::new(meter);
            let projected = NativeCandidateVerifierBinding::from_model_layout_metered(
                std::sync::Arc::clone(&self.ir),
                0,
                &mut || meter.borrow_mut().visit(),
                &mut |bytes| meter.borrow_mut().retain_code(bytes),
            )
            .map_err(verifier_projection_failure);
            let mut state = self
                .verifier_binding
                .lock()
                .map_err(|_| NativeModelProviderError::EntryUnavailable)?;
            match projected {
                Ok(binding) => {
                    *state = super::provider::VerifierBindingCache::Ready {
                        binding: binding.clone(),
                        owner: request_owner,
                    };
                    build_guard.disarm();
                    binding
                }
                Err(error) => {
                    *state = super::provider::VerifierBindingCache::Empty;
                    build_guard.disarm();
                    return Err(error);
                }
            }
        };
        let binding = binding
            .for_operation(operation)
            .map_err(NativeModelProviderError::Binding)?;
        Ok(NativeModelVerifier {
            prepared: self,
            binding,
            operation: operation_index,
        })
    }

    /// Compatibility name for callers that only use postcondition rows.
    pub fn postcondition_verifier(
        &self,
        operation: u32,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<NativeModelVerifier<'_>, NativeModelProviderError> {
        self.candidate_phase_verifier(operation, meter)
    }
}

impl NativeCandidatePhaseVerifier for NativeModelVerifier<'_> {
    type ProviderError = NativeModelProviderError;

    fn binding(&self) -> &NativeCandidateVerifierBinding {
        &self.binding
    }

    #[implements("FR-1070-AC-16")]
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

#[cfg(test)]
mod projection_failure_tests {
    use super::{verifier_projection_failure, NativeModelProviderError};
    use fsl_eval::simulation::{
        NativeCandidateBindingProjectionError, NativeKernelPreparationStopped,
    };

    #[test]
    fn verifier_projection_allocation_failure_remains_operational() {
        assert_eq!(
            verifier_projection_failure(
                NativeCandidateBindingProjectionError::<NativeKernelPreparationStopped>::Allocation,
            ),
            NativeModelProviderError::Allocation
        );
    }

    #[test]
    fn verifier_projection_meter_failure_remains_typed() {
        assert_eq!(
            verifier_projection_failure(NativeCandidateBindingProjectionError::Meter(
                NativeKernelPreparationStopped
            ),),
            NativeModelProviderError::PreparationStopped
        );
    }
}
