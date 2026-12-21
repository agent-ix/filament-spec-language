// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native fixture operations borrowing the producer's item execution scope.

use filament_exact::{Cancel, Stop, StorageLease};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::exact_probabilistic::{
    route::{FundedProbability, FundingDenied, ProbabilityFunding, ProbabilityOperations},
    ItemExec,
};
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_replay::{GeneralLongRunControl, ProbabilityDocumentError, RegionKey};
use fsl_replay_base::product_action::key_scope::ModelKeyScope;
use ix_trace_rs::implements;

#[derive(Clone, Copy)]
pub(crate) struct NativeProbabilityOperations;

impl ProbabilityOperations for NativeProbabilityOperations {
    type Admission<'a> = NativeProbabilityAdmission<'a>;

    #[implements("FR-204-AC-45")]
    fn admission<'a>(&self, item: &'a ItemExec<'a>) -> Self::Admission<'a> {
        NativeProbabilityAdmission {
            item,
            leases: Vec::new(),
            stopped: None,
        }
    }
}

pub(crate) struct NativeProbabilityAdmission<'a> {
    item: &'a ItemExec<'a>,
    leases: Vec<StorageLease>,
    stopped: Option<ProbabilityDocumentError>,
}

impl NativeProbabilityAdmission<'_> {
    fn deny(&mut self, error: ProbabilityDocumentError) -> FundingDenied {
        self.stopped.get_or_insert(error);
        FundingDenied
    }

    fn poll_item(&mut self) -> Result<(), FundingDenied> {
        self.item
            .poll()
            .map_err(|record| self.deny(ProbabilityDocumentError::Stopped(record)))
    }

    fn reserve_bytes(&mut self, bytes: usize) -> Result<(), FundingDenied> {
        let bytes = u64::try_from(bytes)
            .map_err(|_| self.deny(ProbabilityDocumentError::KeySizeOverflow))?;
        self.poll_item()?;
        let lease = self.item.storage().reserve(bytes).map_err(|stop| {
            let error = stop_error(self.item, stop);
            self.deny(error)
        })?;
        self.leases.push(lease);
        Ok(())
    }

    fn take_denial(&mut self) -> Option<ProbabilityDocumentError> {
        self.stopped.take()
    }
}

fn stop_error(item: &ItemExec<'_>, stop: Stop) -> ProbabilityDocumentError {
    match item.stop_record(stop) {
        Ok(record) => ProbabilityDocumentError::Stopped(record),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            ProbabilityDocumentError::Kernel(Box::new(stop))
        }
    }
}

impl<'a> ProbabilityFunding<'a> for NativeProbabilityAdmission<'a> {
    fn item(&self) -> &'a ItemExec<'a> {
        self.item
    }

    fn cancel(&self) -> &'a Cancel {
        self.item.cancel()
    }

    fn visit(&mut self) -> Result<(), FundingDenied> {
        self.item
            .visit()
            .map_err(|record| self.deny(ProbabilityDocumentError::Stopped(record)))
    }

    fn poll(&mut self) -> Result<(), FundingDenied> {
        self.poll_item()
    }

    fn check_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> {
        self.poll_item()?;
        match self.item.storage().reserve(bytes) {
            Ok(_lease) => Ok(()),
            Err(stop) => Err(self.deny(stop_error(self.item, stop))),
        }
    }

    fn reserve_storage(&mut self, bytes: u64) -> Result<(), FundingDenied> {
        self.poll_item()?;
        let lease = self
            .item
            .storage()
            .reserve(bytes)
            .map_err(|stop| self.deny(stop_error(self.item, stop)))?;
        self.leases.push(lease);
        Ok(())
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), FundingDenied> {
        self.reserve_bytes(bytes)
    }

    fn integer(&mut self, value: &filament_exact::Integer) -> Result<(), FundingDenied> {
        self.poll_item()?;
        self.item
            .bounds()
            .check(
                filament_exact::LimitKind::IntegerBits,
                value.magnitude_bits(),
            )
            .map_err(|stop| self.deny(stop_error(self.item, stop)))
    }

    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: IdentityLimits,
    ) -> Result<filament_canonical::Document, ModelKeyError> {
        ModelKeyScope::new(identity, self.item.bounds(), self.item.storage()).read(bytes)
    }

    fn ordinary_region_key(
        &mut self,
        key: &RegionKey,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
        _cancel: &Cancel,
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

    fn pending_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        pending: &[u8],
        identity: IdentityLimits,
        _cancel: &Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, ModelKeyError> {
        fsl_replay::pending_product_key_with_budget(key, pending, identity, &self.item.ctx())
    }

    fn activated_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        instance: &filament_exact::ObjectReference,
        phase: fsl_replay::ActivationPhase,
        identity: IdentityLimits,
        _cancel: &Cancel,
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
        self.take_denial()
            .unwrap_or(ProbabilityDocumentError::KeyDenied)
    }

    fn refusal(&mut self, error: ModelKeyError) -> ProbabilityDocumentError {
        if let Some(error) = self.take_denial() {
            return error;
        }
        fsl_analyze::exact_probabilistic::route::key_refusal(
            self,
            fsl_analyze::exact_probabilistic::route::KeyFailure::Key(error),
        )
    }

    fn expansion_refusal(&mut self, error: ModelKeyExpansionError) -> ProbabilityDocumentError {
        if let Some(error) = self.take_denial() {
            return error;
        }
        match error {
            ModelKeyExpansionError::Key(error) => self.refusal(error),
            ModelKeyExpansionError::Expansion(stop) => match stop.kernel {
                Some(kernel) => stop_error(self.item, *kernel),
                None => ProbabilityDocumentError::Build(Box::new(
                    fsl_replay_base::exact_probabilistic::ExactProbBuildIssue::Expansion(stop),
                )),
            },
        }
    }
}

impl<'a> FundedProbability<'a> for NativeProbabilityAdmission<'a> {
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        ModelKeyScope::new(identity, self.item.bounds(), self.item.storage()).encode(value)
    }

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

    fn general_region_key(
        &mut self,
        key: &RegionKey,
        control: &GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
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

    fn clone_general_control(
        &mut self,
        control: &GeneralLongRunControl,
        identity: IdentityLimits,
    ) -> Result<GeneralLongRunControl, ModelKeyError> {
        control.clone_with_budget(identity, &self.item.ctx())
    }
}
