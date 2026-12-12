// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native accounting views for caller-owned probability fixtures.
use fsl_replay::{NativeGeneralLongRunControl, NativeRegionKey};
use ix_trace_rs::implements;

/// Native fixture operations borrowing the producer's original accounting scope.
#[derive(Clone, Copy)]
pub(crate) struct NativeProbabilityOperations;

impl fsl_analyze::exact_probabilistic::route::ProbabilityOperations
    for NativeProbabilityOperations
{
    type Admission<'a> = NativeProbabilityAdmission<'a>;

    #[implements("FR-204-AC-45")]
    fn admission<'a>(
        &self,
        meter: &'a mut filament_exact::Meter,
        storage: &'a mut u64,
        storage_bound: u64,
        cancel: &'a filament_exact::Cancel,
    ) -> Self::Admission<'a> {
        NativeProbabilityAdmission::new(fsl_replay::ProbabilityKeyAdmission::new(
            meter,
            storage,
            storage_bound,
            cancel,
        ))
    }
}

/// Native operations on an existing probability admission. This adapter owns
/// neither a replacement meter nor a replacement cumulative storage count.
pub(crate) struct NativeProbabilityAdmission<'a>(fsl_replay::ProbabilityKeyAdmission<'a>);

impl<'a> NativeProbabilityAdmission<'a> {
    #[implements("FR-204-AC-45")]
    pub(crate) fn new(admission: fsl_replay::ProbabilityKeyAdmission<'a>) -> Self {
        Self(admission)
    }
}

impl filament_exact::Reservation for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_canonical::Reservation for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        filament_canonical::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_exact::IntegerDecimalBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::IntegerDecimalBudget::work(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelKeyBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn permit_key_allocation(
        &mut self,
        requested: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::permit_key_allocation(&mut self.0, requested)
    }

    #[implements("FR-204-AC-45")]
    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::initialize_key_storage(
            &mut self.0,
            initialized_bytes,
        )
    }

    #[implements("FR-204-AC-45")]
    fn preserve_key_failure(
        &mut self,
        original: fsl_eval::simulation::model::ModelKeyError,
    ) -> fsl_eval::simulation::model::ModelKeyError {
        fsl_eval::simulation::model::ModelKeyBudget::preserve_key_failure(&mut self.0, original)
    }

    #[implements("FR-204-AC-45")]
    fn integer(
        &mut self,
        value: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::integer(&mut self.0, value)
    }

    #[implements("FR-204-AC-45")]
    fn owned_storage(
        &mut self,
        units: u128,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        fsl_eval::simulation::model::ModelKeyBudget::owned_storage(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelRestoreBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn meter(&mut self) -> &mut filament_exact::Meter {
        fsl_eval::simulation::model::ModelRestoreBudget::meter(&mut self.0)
    }
}

impl<'a> fsl_analyze::exact_probabilistic::route::ProbabilityFunding<'a>
    for NativeProbabilityAdmission<'a>
{
    #[implements("FR-204-AC-45")]
    fn cancel(&self) -> &'a filament_exact::Cancel {
        self.0.cancel()
    }

    #[implements("FR-204-AC-45")]
    fn check_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.check_storage(bytes)
    }

    #[implements("FR-204-AC-45")]
    fn reserve_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.reserve_storage(bytes)
    }

    #[implements("FR-204-AC-45")]
    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<filament_canonical::Document, fsl_eval::simulation::model::ModelKeyError> {
        self.0.read_identity(bytes, identity)
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn ordinary_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        key.encode_from_canonical_with_budget(
            model,
            clocks,
            binding,
            unit,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn pending_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        pending: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        fsl_replay::pending_product_key_with_budget(key, pending, identity, &mut self.0, cancel)
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn activated_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        instance: &filament_exact::ObjectReference,
        phase: fsl_replay_base::product_action::ActivationPhase,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        fsl_replay::activated_product_key_with_budget(
            key,
            instance,
            phase,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-204-AC-45")]
    fn refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyError,
    ) -> fsl_replay::ProbabilityDocumentError {
        self.0.refusal(error)
    }

    #[implements("FR-204-AC-45")]
    fn expansion_refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyExpansionError,
    ) -> fsl_replay::ProbabilityDocumentError {
        self.0.expansion_refusal(error)
    }
}

impl<'a> fsl_analyze::exact_probabilistic::route::FundedProbability<'a>
    for NativeProbabilityAdmission<'a>
{
    #[implements("FR-204-AC-45")]
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
        self.0.encode_identity(value, identity)
    }

    #[implements("FR-204-AC-45")]
    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &filament_exact::Rational,
        total_sum: &filament_exact::Rational,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        fsl_replay::digital_probability_product_key_with_delay(
            input,
            unit,
            true_sum,
            total_sum,
            identity,
            &mut self.0,
            cancel,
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
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        key.encode_general_from_canonical_with_budget(
            control,
            pending,
            model,
            clocks,
            binding,
            unit,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-204-AC-45")]
    fn clone_general_control(
        &mut self,
        control: &fsl_replay::GeneralLongRunControl,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::GeneralLongRunControl, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        control.clone_with_budget(identity, &mut self.0, cancel)
    }
}
