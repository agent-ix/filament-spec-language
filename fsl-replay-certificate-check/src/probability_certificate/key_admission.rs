// SPDX-License-Identifier: AGPL-3.0-or-later
//! One borrowed caller scope for model identity work, storage and representation.

use super::{ProbabilityCheck, ProbabilityDocumentError};
use filament_canonical::ReservationDenied;
use filament_exact::{Bounds, Cancel, Integer, StorageBudget};
use filament_semantic_value::model_transition::TransitionCause;
use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::setting::Setting;
use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;
use ix_trace_rs::implements;

/// A cumulative storage count taken from one admission view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StorageMark(u64);

impl StorageMark {
    /// The mark that keeps `bytes` of the storage reserved after it.
    pub(super) fn retaining(self, bytes: usize) -> Self {
        Self(
            self.0
                .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX)),
        )
    }
}

/// Admission borrowed from an existing caller meter and cumulative storage count.
/// Recreating the view never resets either counter or changes the cancellation
/// handle. Identity byte limits remain the owner operation's separate argument.
/// Transient working storage may be refunded back to a `StorageMark` taken from
/// this view; a refund never raises the count or refunds earlier reservations.
pub struct ProbabilityKeyAdmission<'a, 'c> {
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    storage_bound: u64,
    cancel: &'a Cancel,
    stopped: Option<ProbabilityDocumentError>,
}

impl<'a, 'c> ProbabilityKeyAdmission<'a, 'c> {
    /// Borrow the real accounting state for one or more qualified key operations.
    pub fn new(
        meter: &'a ProbabilityCheck<'c>,
        storage: &'a mut u64,
        storage_bound: u64,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            meter,
            storage,
            storage_bound,
            cancel,
            stopped: None,
        }
    }

    /// The check this admission counts against, and its evaluation context.
    pub fn meter(&self) -> &'a ProbabilityCheck<'c> {
        self.meter
    }

    /// The kernel bounds and working storage of the check.
    pub fn bounds(&self) -> (&'a Bounds, &'a StorageBudget) {
        (self.meter.bounds(), self.meter.storage())
    }

    /// The refusal an admission denial recorded, if one was, taken once.
    pub fn take_stop(&mut self) -> Option<ProbabilityDocumentError> {
        self.stopped.take()
    }

    /// The refusal an admission denial recorded, or `KeyDenied` when none was
    /// recorded.
    pub fn denied(&mut self) -> ProbabilityDocumentError {
        self.stopped
            .take()
            .unwrap_or(ProbabilityDocumentError::KeyDenied)
    }

    /// A kernel stop as the error that carries its record.
    pub fn stop_error(&self, stop: filament_exact::Stop) -> ProbabilityDocumentError {
        self.meter.stop_error(stop)
    }

    /// The original cancellation handle used by every operation in this view.
    pub fn cancel(&self) -> &'a Cancel {
        self.cancel
    }

    /// Check a pending allocation against this original cumulative prefix.
    /// A successful check does not reserve or refund storage.
    #[implements("FR-204-AC-45")]
    pub fn check_storage(&mut self, bytes: u64) -> Result<(), ReservationDenied> {
        self.poll()?;
        let Some(actual) = self.storage.checked_add(bytes) else {
            return Err(self.deny(ProbabilityDocumentError::KeySizeOverflow));
        };
        if actual > self.storage_bound {
            return Err(self.deny(ProbabilityDocumentError::Limit {
                limit: super::ProbabilityDocumentLimit::StorageBytes,
                bound: self.storage_bound,
                actual,
            }));
        }
        Ok(())
    }

    /// The cumulative storage count now, to release transient working storage to.
    pub(super) fn storage_mark(&self) -> StorageMark {
        StorageMark(*self.storage)
    }

    /// Refund transient working storage back to an earlier mark. Never raises
    /// the count, so a refund cannot hide storage reserved before the mark.
    #[implements("FR-204-AC-45")]
    pub(super) fn release_to(&mut self, mark: StorageMark) {
        *self.storage = (*self.storage).min(mark.0);
    }

    /// Reserve working storage in the same prefix as model identity storage.
    #[implements("FR-204-AC-45")]
    pub fn reserve_storage(&mut self, bytes: u64) -> Result<(), ReservationDenied> {
        self.check_storage(bytes)?;
        *self.storage += bytes;
        Ok(())
    }

    /// Encode borrowed identity events through the existing canonical owner.
    /// Work, writer storage and output all consume this original admission.
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    pub fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        super::ModelKeyScope::new(identity, self.meter.bounds(), self.meter.storage()).encode(value)
    }

    /// Read canonical identity bytes under this same cumulative admission.
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    pub fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<filament_canonical::Document, ModelKeyError> {
        super::ModelKeyScope::new(identity, self.meter.bounds(), self.meter.storage()).read(bytes)
    }

    /// Resolve a key refusal, using the original caller cause on admission denial.
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    pub fn refusal(&mut self, error: ModelKeyError) -> ProbabilityDocumentError {
        self.meter.key_refusal(error)
    }

    /// Resolve expansion failures without discarding the model owner's key cause.
    pub fn expansion_refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyExpansionError,
    ) -> ProbabilityDocumentError {
        match error {
            fsl_eval::simulation::model::ModelKeyExpansionError::Key(error) => self.refusal(error),
            fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(stop) => match stop {
                fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                    self.meter.stop_record_error(record)
                }
                stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
                | fsl_eval::simulation::ExpansionFailure::Fault(_)
                | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                    ProbabilityDocumentError::Build(Box::new(
                        crate::ExactProbBuildIssue::Expansion(stop),
                    ))
                }
            },
        }
    }

    fn deny(&mut self, error: ProbabilityDocumentError) -> ReservationDenied {
        if self.stopped.is_none() {
            self.stopped = Some(error);
        }
        ReservationDenied
    }

    fn poll(&mut self) -> Result<(), ReservationDenied> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.deny(ProbabilityDocumentError::Cancelled(cause)));
        }
        Ok(())
    }

    fn visit_edges(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.poll()?;
        let edges = usize::try_from(units).unwrap_or(usize::MAX);
        self.meter
            .visit_edges(edges)
            .map_err(|stop| self.deny(stop))
    }
}

impl ProbabilityKeyAdmission<'_, '_> {
    /// Reserve `bytes` of working storage in this admission's prefix.
    #[implements("FR-204-AC-45")]
    pub fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let bytes = u64::try_from(bytes)
            .map_err(|_| self.deny(ProbabilityDocumentError::KeySizeOverflow))?;
        self.reserve_storage(bytes)
    }

    /// Count `units` of work as state and edge visits.
    pub fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.visit_edges(units)
    }

    /// A buffer the caller keeps. Its bytes stay in this admission's prefix,
    /// and the check's storage owner must have room for it too. A
    /// `ModelKeyScope` alone holds its reservation only while the scope lives.
    #[implements("FR-204-AC-45")]
    pub(super) fn vector<T>(
        &mut self,
        capacity: usize,
    ) -> Result<Vec<T>, ProbabilityDocumentError> {
        let bytes = capacity
            .checked_mul(std::mem::size_of::<T>())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        let before = self.storage_mark();
        self.reserve(bytes).map_err(|_| self.denied())?;
        let (bounds, storage) = self.bounds();
        let result = super::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            bounds,
            storage,
        )
        .vector(capacity);
        result.map_err(|error| {
            // No buffer was made, so its bytes are not kept.
            self.release_to(before);
            self.refusal(error)
        })
    }

    /// A copy the caller keeps, its input walk counted before it is made.
    #[implements("FR-204-AC-45")]
    pub(super) fn copy_slice<T: Copy>(
        &mut self,
        source: &[T],
    ) -> Result<Vec<T>, ProbabilityDocumentError> {
        let units =
            u64::try_from(source.len()).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
        self.work(units).map_err(|_| self.denied())?;
        let mut output = self.vector(source.len())?;
        output.extend_from_slice(source);
        Ok(output)
    }

    /// Apply the check's integer bound before inspecting a constructed scalar.
    pub fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.poll()?;
        let bits = value.magnitude_bits();
        let bound = self.meter.bounds().limits().integer_bits;
        if bits > bound {
            return Err(self.deny(ProbabilityDocumentError::Limit {
                limit: super::ProbabilityDocumentLimit::RationalBits,
                bound,
                actual: bits,
            }));
        }
        Ok(())
    }
}

impl filament_canonical::Reservation for ProbabilityKeyAdmission<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        ProbabilityKeyAdmission::reserve(self, bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::ProbabilityBounds;
    use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-45")]
    #[test]
    fn release_to_refunds_to_an_earlier_mark_and_never_raises_the_count() {
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1000,
            storage_bytes: 1000,
            states: 10,
            edges: 10,
            scalar_bits: 64,
            state_edge_visits: 1000,
        };
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&bounds);
        let mut storage = 0;
        let mut admission = ProbabilityKeyAdmission::new(&meter, &mut storage, 1000, &cancel);
        admission.reserve_storage(100).unwrap();
        let low = admission.storage_mark();
        admission.reserve_storage(50).unwrap();
        let high = admission.storage_mark();
        admission.reserve_storage(25).unwrap();
        admission.release_to(low.retaining(10));
        assert_eq!(admission.storage_mark(), low.retaining(10));
        admission.release_to(high);
        assert_eq!(
            admission.storage_mark(),
            low.retaining(10),
            "a mark above the current count leaves it unchanged"
        );
        admission.release_to(low);
        assert_eq!(*admission.storage, 100);
    }
}

impl ProbabilityCheck<'_> {
    /// A model key refusal as the document error: a kernel stop keeps its
    /// stop record, every other refusal its own cause.
    #[must_use]
    pub fn key_refusal(&self, error: ModelKeyError) -> ProbabilityDocumentError {
        use ReferenceOriginProjectionError as OriginError;

        let allocation = |requested| {
            ProbabilityDocumentError::KeyEncoding(EncodingRefusal::Allocation { requested })
        };
        let input_bytes = |bound, required| {
            ProbabilityDocumentError::KeyEncoding(EncodingRefusal::Limit(LimitExceeded::new(
                Setting::IdentityInputBytes,
                bound,
                u128::from(required),
            )))
        };
        match error {
            ModelKeyError::Stopped(stop) => self.stop_record_error(stop),
            ModelKeyError::KernelFailure(failure) => {
                ProbabilityDocumentError::Kernel(Box::new(failure.0))
            }
            ModelKeyError::Origins(OriginError::Stopped(stop)) => self.stop_error(stop),
            ModelKeyError::Encoding(error) => ProbabilityDocumentError::KeyEncoding(error),
            ModelKeyError::Unsupported(_) => ProbabilityDocumentError::Unsupported,
            ModelKeyError::Fault(_) => ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::BrokenInvariant,
            )),
            ModelKeyError::SizeOverflow | ModelKeyError::Origins(OriginError::SizeOverflow) => {
                ProbabilityDocumentError::KeySizeOverflow
            }
            ModelKeyError::Origins(OriginError::Allocation { requested }) => allocation(requested),
            ModelKeyError::Origins(OriginError::Unavailable { .. }) => {
                ProbabilityDocumentError::Graph(super::ExactProbabilityGraphError::ExpansionRefused)
            }
            ModelKeyError::Origins(OriginError::InvalidPrefix { .. }) => {
                ProbabilityDocumentError::Build(Box::new(
                    crate::ExactProbBuildIssue::BrokenInvariant,
                ))
            }
            ModelKeyError::Transition(error) => match *error.cause() {
                TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver => {
                    ProbabilityDocumentError::Malformed
                }
                TransitionCause::InputBytes { bound, required } => input_bytes(bound, required),
                TransitionCause::Allocation { requested } => allocation(requested),
            },
            ModelKeyError::TransitionIdentity(error) => match error {
                IdentityRefusal::NonCanonical => ProbabilityDocumentError::Malformed,
                IdentityRefusal::InputBytes { bound, required } => input_bytes(bound, required),
                IdentityRefusal::Allocation { requested } => allocation(requested),
            },
        }
    }
}
