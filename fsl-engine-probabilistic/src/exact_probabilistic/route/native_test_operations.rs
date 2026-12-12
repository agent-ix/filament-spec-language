// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native setup for private producer algorithms under their real funding.

use super::{FundedProbability, ProbabilityFunding, ProbabilityOperations};
use filament_exact::{Cancel, Meter, NodeKey, ObjectReference, Rational, ReservationDenied};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_replay::{
    DigitalProductKeyInput, GeneralLongRunControl, ProbabilityDocumentError,
    ProbabilityKeyAdmission, ProbabilityProductKey, RegionKey,
};

#[derive(Clone, Copy)]
pub(in crate::exact_probabilistic) struct TestProbabilityOperations;

impl ProbabilityOperations for TestProbabilityOperations {
    type Admission<'a> = ProbabilityKeyAdmission<'a>;

    fn admission<'a>(
        &self,
        meter: &'a mut Meter,
        storage: &'a mut u64,
        storage_bound: u64,
        cancel: &'a Cancel,
    ) -> Self::Admission<'a> {
        ProbabilityKeyAdmission::new(meter, storage, storage_bound, cancel)
    }
}

impl<'a> ProbabilityFunding<'a> for ProbabilityKeyAdmission<'a> {
    fn cancel(&self) -> &'a Cancel {
        ProbabilityKeyAdmission::cancel(self)
    }

    fn check_storage(&mut self, bytes: u64) -> Result<(), ReservationDenied> {
        ProbabilityKeyAdmission::check_storage(self, bytes)
    }

    fn reserve_storage(&mut self, bytes: u64) -> Result<(), ReservationDenied> {
        ProbabilityKeyAdmission::reserve_storage(self, bytes)
    }

    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: IdentityLimits,
    ) -> Result<filament_canonical::Document, ModelKeyError> {
        ProbabilityKeyAdmission::read_identity(self, bytes, identity)
    }

    fn refusal(&mut self, error: ModelKeyError) -> ProbabilityDocumentError {
        ProbabilityKeyAdmission::refusal(self, error)
    }

    fn expansion_refusal(&mut self, error: ModelKeyExpansionError) -> ProbabilityDocumentError {
        ProbabilityKeyAdmission::expansion_refusal(self, error)
    }
}

impl<'a> FundedProbability<'a> for ProbabilityKeyAdmission<'a> {
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        ProbabilityKeyAdmission::encode_identity(self, value, identity)
    }

    fn digital_key_with_delay(
        &mut self,
        input: DigitalProductKeyInput,
        unit: &NodeKey,
        true_sum: &Rational,
        total_sum: &Rational,
        identity: IdentityLimits,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        let cancel = ProbabilityKeyAdmission::cancel(self);
        fsl_replay::digital_probability_product_key_with_delay(
            input, unit, true_sum, total_sum, identity, self, cancel,
        )
    }

    fn general_region_key(
        &mut self,
        key: &RegionKey,
        control: &GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&ObjectReference>,
        unit: &NodeKey,
        identity: IdentityLimits,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        let cancel = ProbabilityKeyAdmission::cancel(self);
        key.encode_general_from_canonical_with_budget(
            control, pending, model, clocks, binding, unit, identity, self, cancel,
        )
    }

    fn clone_general_control(
        &mut self,
        control: &GeneralLongRunControl,
        identity: IdentityLimits,
    ) -> Result<GeneralLongRunControl, ModelKeyError> {
        let cancel = ProbabilityKeyAdmission::cancel(self);
        control.clone_with_budget(identity, self, cancel)
    }
}
