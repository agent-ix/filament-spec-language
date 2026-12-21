// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native identity operations borrowing the caller-owned probability fixture.
use filament_exact::{Integer, LimitKind, ObjectReference, Stop, StorageLease};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::TransitionCause;
use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_engine_probabilistic::exact_probabilistic::{route::FundingDenied, ItemExec};
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
use fsl_replay::{
    ExactProbBuildIssue, ExactProbabilityGraphError, NativeGeneralLongRunControl, NativeRegionKey,
    ProbabilityDocumentError,
};
use fsl_replay_base::product_action::key_scope::ModelKeyScope;
use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;
use ix_trace_rs::implements;

/// Native fixture operations borrowing the producer's original item.
#[derive(Clone, Copy)]
pub(crate) struct NativeProbabilityOperations;

impl fsl_analyze::exact_probabilistic::route::ProbabilityOperations
    for NativeProbabilityOperations
{
    type Admission<'borrow, 'ctx> = NativeProbabilityAdmission<'borrow, 'ctx>
    where
        'ctx: 'borrow;

    #[implements("FR-204-AC-45")]
    fn admission<'borrow, 'ctx>(
        &self,
        item: &'borrow mut ItemExec<'ctx>,
    ) -> Self::Admission<'borrow, 'ctx>
    where
        'ctx: 'borrow,
    {
        NativeProbabilityAdmission::new(item)
    }
}

/// Native operations holding live storage reservations against the original item.
pub(crate) struct NativeProbabilityAdmission<'borrow, 'ctx> {
    item: &'borrow mut ItemExec<'ctx>,
    leases: Vec<StorageLease>,
    stopped: Option<ProbabilityDocumentError>,
}

impl<'borrow, 'ctx> NativeProbabilityAdmission<'borrow, 'ctx> {
    #[implements("FR-204-AC-45")]
    pub(crate) fn new(item: &'borrow mut ItemExec<'ctx>) -> Self {
        Self {
            item,
            leases: Vec::new(),
            stopped: None,
        }
    }

    fn deny(&mut self, error: ProbabilityDocumentError) -> FundingDenied {
        self.stopped.get_or_insert(error);
        FundingDenied
    }

    fn stop_error(&self, stop: Stop) -> ProbabilityDocumentError {
        match self.item.stop_record(stop) {
            Ok(record) => ProbabilityDocumentError::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                ProbabilityDocumentError::Kernel(Box::new(stop))
            }
        }
    }

    fn key_error(&self, error: ModelKeyError) -> ProbabilityDocumentError {
        use ReferenceOriginProjectionError as OriginError;

        let allocation = |requested| {
            ProbabilityDocumentError::KeyEncoding(EncodingRefusal::Allocation { requested })
        };
        let input_bytes = |bound, required| {
            ProbabilityDocumentError::KeyEncoding(EncodingRefusal::Limit(LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                bound,
                u128::from(required),
            )))
        };
        match error {
            ModelKeyError::Stopped(stop) | ModelKeyError::Origins(OriginError::Stopped(stop)) => {
                self.stop_error(stop)
            }
            ModelKeyError::Encoding(error) => ProbabilityDocumentError::KeyEncoding(error),
            ModelKeyError::Unsupported(_) => ProbabilityDocumentError::Unsupported,
            ModelKeyError::Fault(_) | ModelKeyError::Origins(OriginError::InvalidPrefix { .. }) => {
                ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::BrokenInvariant))
            }
            ModelKeyError::SizeOverflow | ModelKeyError::Origins(OriginError::SizeOverflow) => {
                ProbabilityDocumentError::KeySizeOverflow
            }
            ModelKeyError::Origins(OriginError::Allocation { requested }) => allocation(requested),
            ModelKeyError::Origins(OriginError::Unavailable { .. }) => {
                ProbabilityDocumentError::Graph(ExactProbabilityGraphError::ExpansionRefused)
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

impl filament_canonical::Reservation for NativeProbabilityAdmission<'_, '_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        fsl_analyze::exact_probabilistic::route::ProbabilityFunding::reserve(self, bytes)
            .map_err(|_| filament_canonical::ReservationDenied)
    }
}

impl<'borrow, 'ctx> fsl_analyze::exact_probabilistic::route::ProbabilityFunding<'ctx>
    for NativeProbabilityAdmission<'borrow, 'ctx>
where
    'ctx: 'borrow,
{
    fn item(&self) -> &ItemExec<'ctx> {
        self.item
    }

    fn item_mut(&mut self) -> &mut ItemExec<'ctx> {
        self.item
    }

    #[implements("FR-204-AC-45")]
    fn visit(&mut self) -> Result<(), FundingDenied> {
        self.item
            .visit()
            .map_err(|record| self.deny(ProbabilityDocumentError::Stopped(record)))
    }

    fn poll(&mut self) -> Result<(), FundingDenied> {
        self.item
            .poll()
            .map_err(|record| self.deny(ProbabilityDocumentError::Stopped(record)))
    }

    #[implements("FR-204-AC-45")]
    fn check_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> {
        self.poll()?;
        self.item
            .storage()
            .reserve(bytes)
            .map(|_| ())
            .map_err(|stop| self.deny(self.stop_error(stop)))
    }

    #[implements("FR-204-AC-45")]
    fn reserve_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> {
        self.poll()?;
        let lease = self
            .item
            .storage()
            .reserve(bytes)
            .map_err(|stop| self.deny(self.stop_error(stop)))?;
        self.leases.push(lease);
        Ok(())
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), FundingDenied> {
        let bytes = u64::try_from(bytes)
            .map_err(|_| self.deny(ProbabilityDocumentError::KeySizeOverflow))?;
        self.reserve_storage(bytes)
    }

    fn integer(&mut self, value: &Integer) -> Result<(), FundingDenied> {
        self.poll()?;
        self.item
            .bounds()
            .check(LimitKind::IntegerBits, value.magnitude_bits())
            .map_err(|stop| self.deny(self.stop_error(stop)))
    }

    #[implements("FR-204-AC-45")]
    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: IdentityLimits,
    ) -> Result<filament_canonical::Document, ModelKeyError> {
        ModelKeyScope::new(identity, self.item.bounds(), self.item.storage()).read(bytes)
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn ordinary_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
        _cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, ModelKeyError> {
        key.encode_from_canonical_with_budget(
            model,
            clocks,
            binding,
            unit,
            identity,
            &self.item.ctx(),
        )
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn pending_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        pending: &[u8],
        identity: IdentityLimits,
        _cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, ModelKeyError> {
        fsl_replay::pending_product_key_with_budget(key, pending, identity, &self.item.ctx())
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn activated_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        instance: &ObjectReference,
        phase: fsl_replay::ActivationPhase,
        identity: IdentityLimits,
        _cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, ModelKeyError> {
        fsl_replay::activated_product_key_with_budget(
            key,
            instance,
            phase,
            identity,
            &self.item.ctx(),
        )
    }

    fn denied(&mut self) -> ProbabilityDocumentError {
        self.stopped
            .take()
            .unwrap_or(ProbabilityDocumentError::KeyDenied)
    }

    #[implements("FR-204-AC-45")]
    fn refusal(
        &mut self,
        error: ModelKeyError,
    ) -> ProbabilityDocumentError {
        self.stopped.take().unwrap_or_else(|| self.key_error(error))
    }

    #[implements("FR-204-AC-45")]
    fn expansion_refusal(
        &mut self,
        error: ModelKeyExpansionError,
    ) -> ProbabilityDocumentError {
        if let Some(error) = self.stopped.take() {
            return error;
        }
        match error {
            ModelKeyExpansionError::Key(error) => self.key_error(error),
            ModelKeyExpansionError::Expansion(stop) => match stop.kernel {
                Some(kernel) => self.stop_error(*kernel),
                None => {
                    ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(stop)))
                }
            },
        }
    }
}

impl<'borrow, 'ctx> fsl_analyze::exact_probabilistic::route::FundedProbability<'ctx>
    for NativeProbabilityAdmission<'borrow, 'ctx>
where
    'ctx: 'borrow,
{
    #[implements("FR-204-AC-45")]
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        ModelKeyScope::new(identity, self.item.bounds(), self.item.storage()).encode(value)
    }

    #[implements("FR-204-AC-45")]
    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &filament_exact::Rational,
        total_sum: &filament_exact::Rational,
        identity: IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, ModelKeyError> {
        fsl_replay::digital_probability_product_key_with_delay(
            input,
            unit,
            true_sum,
            total_sum,
            identity,
            &self.item.ctx(),
        )
    }

    #[implements("FR-204-AC-45")]
    fn general_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        control: &fsl_replay::GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, ModelKeyError> {
        key.encode_general_from_canonical_with_budget(
            control,
            pending,
            model,
            clocks,
            binding,
            unit,
            identity,
            &self.item.ctx(),
        )
    }

    #[implements("FR-204-AC-45")]
    fn clone_general_control(
        &mut self,
        control: &fsl_replay::GeneralLongRunControl,
        identity: IdentityLimits,
    ) -> Result<fsl_replay::GeneralLongRunControl, ModelKeyError> {
        control.clone_with_budget(identity, &self.item.ctx())
    }
}
