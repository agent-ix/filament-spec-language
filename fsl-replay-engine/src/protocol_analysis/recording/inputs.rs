// SPDX-License-Identifier: AGPL-3.0-or-later
//! The argument groups the recording assessment stages hand to each other.

use fsl_eval::model_subject::CapacityBinding;
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_eval::simulation::protocol::{MemoryModel, ProtocolSystem};

use super::super::recording_request::{ActivatedRolePopulation, RecordingCompensationLimits};
use super::super::recording_workflow_bindings::RecordingWorkflowBindings;
use super::{ObservationEvidence, RecordingCause, RecordingRefusal, RecordingVerdict};

/// The route-specific form of the clause a requirement obligation reads.
pub enum RequirementRoute<'r, 'p> {
    /// The checked source package and the record samples read from the
    /// recording.
    Source {
        /// The source package that owns the clause.
        package: &'r fsl_package::CheckedPackage,
        /// The samples, in the recording's causal order.
        samples: Vec<filament_exact::Value>,
    },
    /// The admitted package's own clause, and the records as canonical text.
    Package {
        /// The package model input that resolved the clause.
        owner: &'r fsl_eval::simulation::model::PackageModelInput<'p>,
        /// The clause's package form.
        clause: &'r filament_checked::model::temporal::CheckedTemporalClause,
        /// The clause node's key.
        key: &'r filament_exact::NodeKey,
        /// The records, as canonical JSON object text, in causal order.
        records: Vec<String>,
        /// The input's original native-join allowance, which the run charges.
        budget: Option<std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>>,
    },
}

/// One `requires temporal` clause to read over the recording's records: the
/// caller's cancellation and accounting limits travel with it.
pub struct RequirementRun<'r, 'p> {
    /// The route form of the clause and its samples.
    pub route: RequirementRoute<'r, 'p>,
    /// The clause's declared name.
    pub name: &'r str,
    /// The clause's `over` subject type.
    pub subject: filament_exact::ValueType,
    /// Whether the recording's closure record is `closed`.
    pub closed: bool,
    /// The caller's cancellation handle.
    pub cancel: &'r filament_exact::Cancel,
    /// The caller's accounting limits.
    pub accounting: filament_exact::ValueLimits,
}

/// The verdict a requirement clause gives over a recording, or `None` when the
/// clause gives none (the recording's closure then decides).
pub type RequirementVerdict = Option<(RecordingVerdict, Option<RecordingCause>)>;

/// Runs one requirement clause: the genuine temporal monitor on the source
/// route, the package evaluator on the package route.
///
/// # Errors
/// A [`RecordingRefusal`] when the caller cancelled the run.
pub type RequirementMonitor =
    for<'r, 'p> fn(RequirementRun<'r, 'p>) -> Result<RequirementVerdict, RecordingRefusal>;

/// What the invocation selected to assess a recording under, besides the
/// protocol and the recording bytes.
#[derive(Clone, Copy)]
pub struct RecordingSelection<'s> {
    /// Run the genuine higher temporal monitor over the original samples.
    pub monitor_requirement: RequirementMonitor,
    /// Selected activated role populations, when supplied.
    pub population: Option<&'s [ActivatedRolePopulation]>,
    /// Selected channel capacity bindings.
    pub capacities: &'s [CapacityBinding],
    /// Compensation accounting limits.
    pub compensation_limits: &'s RecordingCompensationLimits,
    /// Workflow execution instance associated with this selection.
    pub execution_instance:
        Option<&'s fsl_foundation::WorkflowInstanceKey>,
    /// Workflow bindings associated with this selection.
    pub workflow_bindings: Option<&'s RecordingWorkflowBindings>,
    /// The caller's cancellation handle, which a requirement clause's execution context carries.
    pub cancel: &'s filament_exact::Cancel,
    /// The accounting limits a requirement clause's execution context carries.
    pub accounting: filament_exact::ValueLimits,
}

/// The original native protocol subject, with the allowance, cancellation and
/// locus that every native charge against it names.
pub struct NativeSubject<'s, 'a, M: MemoryModel> {
    /// Original native protocol system.
    pub system: &'s ProtocolSystem<'a, M>,
    /// Original reference budget and limits.
    pub original: &'s ReferenceBudget,
    /// Original cancellation handle.
    pub cancel: &'s filament_exact::Cancel,
    /// Locus named by native charges.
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


/// The monitor a requirement obligation runs and the caller's cancellation and
/// accounting limits it runs under.
#[derive(Clone, Copy)]
pub(super) struct RequirementEnv<'s> {
    pub(super) monitor: RequirementMonitor,
    pub(super) cancel: &'s filament_exact::Cancel,
    pub(super) accounting: filament_exact::ValueLimits,
    /// Whether the admitted closure record is `closed`, read once at admission.
    pub(super) closed: bool,
}

/// The published accounting limits (FR-100), for an entry that has no caller
/// limits.
pub fn published_accounting() -> filament_exact::ValueLimits {
    fsl_replay_base::limits::AccountingLimits::default().0
}
