// SPDX-License-Identifier: AGPL-3.0-or-later
//! One borrowed caller scope for model identity work, storage and representation.

use super::ProbabilityDocumentError;
use filament_exact::{
    Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, LimitKind, Meter, Reservation,
    ReservationDenied,
};
use filament_semantic_value::model_transition::TransitionCause;
use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError};
use fsl_eval::simulation::EncodingRefusal;
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::setting::Setting;
use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;
use ix_trace_rs::implements;

/// Admission borrowed from an existing caller meter and cumulative storage count.
/// Recreating the view never resets either counter or changes the cancellation
/// handle. Identity byte limits remain the owner operation's separate argument.
pub struct ProbabilityKeyAdmission<'a> {
    meter: &'a mut Meter,
    storage: &'a mut u64,
    storage_bound: u64,
    cancel: &'a Cancel,
    stopped: Option<ProbabilityDocumentError>,
}

impl<'a> ProbabilityKeyAdmission<'a> {
    /// Borrow the real accounting state for one or more qualified key operations.
    pub fn new(
        meter: &'a mut Meter,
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
        let cancel = self.cancel;
        super::ModelKeyScope::new(identity, self, cancel).encode(value)
    }

    /// Read canonical identity bytes under this same cumulative admission.
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    pub fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<filament_canonical::Document, ModelKeyError> {
        let cancel = self.cancel;
        super::ModelKeyScope::new(identity, self, cancel).read(bytes)
    }

    /// Resolve a key refusal, using the original caller cause on admission denial.
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    pub fn refusal(&mut self, error: ModelKeyError) -> ProbabilityDocumentError {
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
            ModelKeyError::Denied | ModelKeyError::Origins(OriginError::Denied) => self
                .stopped
                .take()
                .unwrap_or(ProbabilityDocumentError::KeyDenied),
            ModelKeyError::Cancelled(cause) => ProbabilityDocumentError::Cancelled(cause),
            ModelKeyError::Encoding(error) => ProbabilityDocumentError::KeyEncoding(error),
            ModelKeyError::Unsupported(_) => ProbabilityDocumentError::Unsupported,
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

    /// Resolve expansion failures without discarding the model owner's key cause.
    pub fn expansion_refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyExpansionError,
    ) -> ProbabilityDocumentError {
        match error {
            fsl_eval::simulation::model::ModelKeyExpansionError::Key(error) => self.refusal(error),
            fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(stop) => {
                match self.cancel.tripped() {
                    Some(cause) => ProbabilityDocumentError::Cancelled(cause),
                    None => ProbabilityDocumentError::Build(Box::new(
                        crate::ExactProbBuildIssue::Expansion(stop),
                    )),
                }
            }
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

    fn charge(&mut self, charge: Charge) -> Result<(), ReservationDenied> {
        self.poll()?;
        self.meter.charge(charge).map_err(|error| {
            let error = match self.cancel.tripped() {
                Some(cause) => ProbabilityDocumentError::Cancelled(cause),
                None => ProbabilityDocumentError::Accounting(Box::new(error)),
            };
            self.deny(error)
        })
    }
}

impl Reservation for ProbabilityKeyAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let bytes = u64::try_from(bytes)
            .map_err(|_| self.deny(ProbabilityDocumentError::KeySizeOverflow))?;
        self.reserve_storage(bytes)
    }
}
impl filament_canonical::Reservation for ProbabilityKeyAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        Reservation::reserve(self, bytes).map_err(|_| filament_canonical::ReservationDenied)
    }
}

impl IntegerDecimalBudget for ProbabilityKeyAdmission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
    }
}
impl ModelKeyBudget for ProbabilityKeyAdmission<'_> {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        )
    }
}

impl fsl_eval::simulation::model::ModelRestoreBudget for ProbabilityKeyAdmission<'_> {
    fn meter(&mut self) -> &mut filament_exact::Meter {
        self.meter
    }
}
