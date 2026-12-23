// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native fixture operations borrowing the producer's item execution scope.

use filament_exact::{Cancel, Stop, StorageLease};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::exact_probabilistic::{
    route::{FundedProbability, FundingDenied, ProbabilityFunding, ProbabilityOperations},
    ItemExec,
};
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_replay::{
    GeneralLongRunControl, NativeGeneralLongRunControl, NativeRegionKey, ProbabilityDocumentError,
    RegionKey,
};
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

fn key_refusal(item: &ItemExec<'_>, error: ModelKeyError) -> ProbabilityDocumentError {
    use fsl_semantics::model::object_environment::ReferenceOriginProjectionError as OriginError;

    let allocation = |requested| {
        ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        )
    };
    let input_bytes = |bound, required| {
        ProbabilityDocumentError::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                bound,
                u128::from(required),
            ),
        ))
    };

    match error {
        ModelKeyError::Stopped(record) => {
            ProbabilityDocumentError::Stopped(Box::new(record))
        }
        ModelKeyError::Origins(OriginError::Stopped(stop)) => stop_error(item, stop),
        ModelKeyError::Encoding(error) => ProbabilityDocumentError::KeyEncoding(error),
        ModelKeyError::Unsupported(_) => ProbabilityDocumentError::Unsupported,
        ModelKeyError::KernelFailure(_) => ProbabilityDocumentError::Build(Box::new(
            fsl_replay_base::exact_probabilistic::ExactProbBuildIssue::BrokenInvariant,
        )),
        ModelKeyError::Fault(_) => ProbabilityDocumentError::Build(Box::new(
            fsl_replay_base::exact_probabilistic::ExactProbBuildIssue::BrokenInvariant,
        )),
        ModelKeyError::SizeOverflow | ModelKeyError::Origins(OriginError::SizeOverflow) => {
            ProbabilityDocumentError::KeySizeOverflow
        }
        ModelKeyError::Origins(OriginError::Allocation { requested }) => allocation(requested),
        ModelKeyError::Origins(OriginError::Unavailable { .. }) => ProbabilityDocumentError::Graph(
            fsl_replay::ExactProbabilityGraphError::ExpansionRefused,
        ),
        ModelKeyError::Origins(OriginError::InvalidPrefix { .. }) => {
            ProbabilityDocumentError::Build(Box::new(
                fsl_replay_base::exact_probabilistic::ExactProbBuildIssue::BrokenInvariant,
            ))
        }
        ModelKeyError::Transition(error) => match *error.cause() {
            filament_semantic_value::model_transition::TransitionCause::NotCanonicalJson
            | filament_semantic_value::model_transition::TransitionCause::NullReceiver => {
                ProbabilityDocumentError::Malformed
            }
            filament_semantic_value::model_transition::TransitionCause::InputBytes {
                bound,
                required,
            } => input_bytes(bound, required),
            filament_semantic_value::model_transition::TransitionCause::Allocation {
                requested,
            } => allocation(requested),
        },
        ModelKeyError::TransitionIdentity(error) => match error {
            filament_semantic_value::semantic_node::IdentityRefusal::NonCanonical => {
                ProbabilityDocumentError::Malformed
            }
            filament_semantic_value::semantic_node::IdentityRefusal::InputBytes {
                bound,
                required,
            } => input_bytes(bound, required),
            filament_semantic_value::semantic_node::IdentityRefusal::Allocation { requested } => {
                allocation(requested)
            }
        },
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
        key_refusal(self.item, error)
    }

    fn expansion_refusal(&mut self, error: ModelKeyExpansionError) -> ProbabilityDocumentError {
        if let Some(error) = self.take_denial() {
            return error;
        }
        match error {
            ModelKeyExpansionError::Key(error) => self.refusal(error),
            ModelKeyExpansionError::Expansion(stop) => match stop {
                fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                    ProbabilityDocumentError::Stopped(Box::new(record))
                }
                stop => ProbabilityDocumentError::Build(Box::new(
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
