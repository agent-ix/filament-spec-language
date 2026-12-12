// SPDX-License-Identifier: AGPL-3.0-or-later
//! The argument groups the recording assessment stages hand to each other.

use fsl_eval::model_subject::CapacityBinding;
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_eval::simulation::protocol::{MemoryModel, ProtocolSystem};

use super::super::recording_request::{ActivatedRolePopulation, RecordingCompensationLimits};
use super::super::recording_workflow_bindings::RecordingWorkflowBindings;
use super::{ObservationEvidence, RecordingRefusal};

/// What the invocation selected to assess a recording under, besides the
/// protocol and the recording bytes.
#[derive(Clone, Copy)]
pub struct RecordingSelection<'s> {
    /// Run the genuine higher temporal monitor over the original source samples.
    pub monitor_requirement: fn(
        &fsl_package::CheckedPackage,
        &str,
        filament_exact::ValueType,
        &[filament_exact::Value],
        bool,
    )
        -> Option<(super::RecordingVerdict, Option<super::RecordingCause>)>,
    pub population: Option<&'s [ActivatedRolePopulation]>,
    pub capacities: &'s [CapacityBinding],
    pub compensation_limits: &'s RecordingCompensationLimits,
    pub execution_instance:
        Option<&'s fsl_foundation::WorkflowInstanceKey>,
    pub workflow_bindings: Option<&'s RecordingWorkflowBindings>,
}

/// The original native protocol subject, with the allowance, cancellation and
/// locus that every native charge against it names.
pub struct NativeSubject<'s, 'a, M: MemoryModel> {
    pub system: &'s ProtocolSystem<'a, M>,
    pub original: &'s ReferenceBudget,
    pub cancel: &'s filament_exact::Cancel,
    pub locus: filament_contract_model::NativeJoinLocus,
}

impl<M: MemoryModel> Clone for NativeSubject<'_, '_, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: MemoryModel> Copy for NativeSubject<'_, '_, M> {}

type Charge<'s> = dyn FnMut(filament_contract_model::NativeJoinChargeKind, u128) -> Result<(), RecordingRefusal>
    + 's;

/// The funding and definition-reading callbacks of one raw assessment.
pub(super) struct RecordingCharges<'s, 'c> {
    pub(super) charge: &'s mut Charge<'s>,
    pub(super) definition: &'s mut (dyn FnMut(&ObservationEvidence) -> Result<filament_exact::NodeKey, RecordingRefusal>
                 + 's),
    pub(super) clock_charge: Option<&'c mut Charge<'c>>,
}
