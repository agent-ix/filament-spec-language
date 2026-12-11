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
pub(in crate::protocol_analysis) struct RecordingSelection<'s> {
    pub(in crate::protocol_analysis) population: Option<&'s [ActivatedRolePopulation]>,
    pub(in crate::protocol_analysis) capacities: &'s [CapacityBinding],
    pub(in crate::protocol_analysis) compensation_limits: &'s RecordingCompensationLimits,
    pub(in crate::protocol_analysis) execution_instance:
        Option<&'s fsl_foundation::WorkflowInstanceKey>,
    pub(in crate::protocol_analysis) workflow_bindings: Option<&'s RecordingWorkflowBindings>,
}

/// The original native protocol subject, with the allowance, cancellation and
/// locus that every native charge against it names.
pub(in crate::protocol_analysis) struct NativeSubject<'s, 'a, M: MemoryModel> {
    pub(in crate::protocol_analysis) system: &'s ProtocolSystem<'a, M>,
    pub(in crate::protocol_analysis) original: &'s ReferenceBudget,
    pub(in crate::protocol_analysis) cancel: &'s filament_exact::Cancel,
    pub(in crate::protocol_analysis) locus: filament_contract_model::NativeJoinLocus,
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
