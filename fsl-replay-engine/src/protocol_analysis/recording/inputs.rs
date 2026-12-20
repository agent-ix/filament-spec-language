// SPDX-License-Identifier: AGPL-3.0-or-later
//! The argument groups the recording assessment stages hand to each other.

use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::CapacityBinding;
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_eval::simulation::protocol::{MemoryModel, ProtocolSystem};

use super::super::recording_request::{ActivatedRolePopulation, RecordingCompensationLimits};
use super::super::recording_workflow_bindings::RecordingWorkflowBindings;
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;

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
/// caller's route travels with it.
pub struct RequirementRun<'r, 'p, 'b> {
    /// The route form of the clause and its samples.
    pub route: RequirementRoute<'r, 'p>,
    /// The clause's declared name.
    pub name: &'r str,
    /// The clause's `over` subject type.
    pub subject: filament_exact::ValueType,
    /// Whether the recording's closure record is `closed`.
    pub closed: bool,
    /// The caller's route: its bounds carry the cancellation and deadline
    /// the run observes, and the run evaluates under it.
    pub ctx: &'r mut EvalContext<'b>,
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
    for<'r, 'p, 'b> fn(RequirementRun<'r, 'p, 'b>) -> Result<RequirementVerdict, RecordingRefusal>;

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
    pub execution_instance: Option<&'s fsl_foundation::WorkflowInstanceKey>,
    /// Workflow bindings associated with this selection.
    pub workflow_bindings: Option<&'s RecordingWorkflowBindings>,
}

/// The original native protocol subject, with the allowance, route bounds and
/// locus that every native admission against it names.
pub struct NativeSubject<'s, 'a, M: MemoryModel> {
    /// Original native protocol system.
    pub system: &'s ProtocolSystem<'a, M>,
    /// Original reference budget and limits.
    pub original: &'s ReferenceBudget,
    /// The caller's route bounds, under the original ledger's cancellation
    /// handle.
    pub bounds: &'s filament_exact::Bounds,
    /// The caller's route builder storage, which the kernel's own bounded
    /// arithmetic within a stage leases from.
    pub storage: &'s filament_exact::StorageBudget,
    /// Locus named by native admissions.
    pub locus: filament_contract_model::NativeJoinLocus,
}

impl<M: MemoryModel> Clone for NativeSubject<'_, '_, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: MemoryModel> Copy for NativeSubject<'_, '_, M> {}

/// What one recording stage spends: the route's cancellation and deadline,
/// observed at each unit of work, and the bytes it retains, leased before
/// they are allocated. The leases live as long as the funds.
pub(crate) trait RecordingFunds {
    /// Observe the route's stop before the next unit of work.
    ///
    /// # Errors
    /// The route's stop, carried.
    fn poll(&mut self) -> Result<(), RecordingRefusal>;
    /// Lease `bytes` more before they are allocated.
    ///
    /// # Errors
    /// The storage owner's stop, carried.
    fn reserve(&mut self, bytes: u128) -> Result<(), RecordingRefusal>;
    /// The route's bounds and builder storage, for the kernel's own bounded
    /// arithmetic within the stage.
    fn route(&self) -> (&filament_exact::Bounds, &filament_exact::StorageBudget);
}

fn unrepresentable() -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Stopped {
        stop: filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        }),
        locus: None,
    })
}

/// Grow `held` by `bytes`, or lease them fresh through `first`.
fn grow(
    held: &mut Option<filament_exact::StorageLease>,
    bytes: u128,
    first: impl FnOnce(u64) -> Result<filament_exact::StorageLease, RecordingRefusal>,
    stopped: impl FnOnce(filament_exact::Stop) -> RecordingRefusal,
) -> Result<(), RecordingRefusal> {
    let bytes = u64::try_from(bytes).map_err(|_| unrepresentable())?;
    match held.as_mut() {
        Some(lease) => {
            let total = lease
                .bytes()
                .checked_add(bytes)
                .ok_or_else(unrepresentable)?;
            lease.resize(total).map_err(stopped)
        }
        None => {
            *held = Some(first(bytes)?);
            Ok(())
        }
    }
}

/// The funds of a stage without a native subject: the caller's route bounds
/// and builder storage.
pub(crate) struct RouteFunds<'c> {
    bounds: &'c filament_exact::Bounds,
    storage: filament_exact::StorageBudget,
    held: Option<filament_exact::StorageLease>,
}

impl<'c> RouteFunds<'c> {
    /// The funds of `ctx`'s route. They hold the route's bounds and a handle
    /// on its builder storage, not the context itself.
    pub(crate) fn new(ctx: &EvalContext<'c>) -> Self {
        Self {
            bounds: ctx.bounds(),
            storage: ctx.builder().clone(),
            held: None,
        }
    }
}

fn route_stop(stop: filament_exact::Stop) -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Stopped {
        stop,
        locus: None,
    })
}

impl RecordingFunds for RouteFunds<'_> {
    fn route(&self) -> (&filament_exact::Bounds, &filament_exact::StorageBudget) {
        (self.bounds, &self.storage)
    }

    fn poll(&mut self) -> Result<(), RecordingRefusal> {
        self.bounds.poll().map_err(route_stop)
    }

    fn reserve(&mut self, bytes: u128) -> Result<(), RecordingRefusal> {
        self.poll()?;
        let storage = &self.storage;
        grow(
            &mut self.held,
            bytes,
            |bytes| storage.reserve(bytes).map_err(route_stop),
            route_stop,
        )
    }
}

/// The funds of a stage over an original native subject: its visit latch and
/// route, and the original ledger's storage.
pub(crate) struct NativeFunds<'o, 's, 'a, M: MemoryModel> {
    operations: &'o super::NativeRecordingOperations<M>,
    native: NativeSubject<'s, 'a, M>,
    held: Option<filament_exact::StorageLease>,
}

impl<'o, 's, 'a, M: MemoryModel> NativeFunds<'o, 's, 'a, M> {
    /// The funds of `native` through the caller's `operations`.
    pub(crate) fn new(
        operations: &'o super::NativeRecordingOperations<M>,
        native: NativeSubject<'s, 'a, M>,
    ) -> Self {
        Self {
            operations,
            native,
            held: None,
        }
    }

    /// The lease of every byte these funds reserved, for the owner that keeps
    /// those bytes live.
    pub(crate) fn into_lease(self) -> Option<filament_exact::StorageLease> {
        self.held
    }
}

impl<M: MemoryModel> RecordingFunds for NativeFunds<'_, '_, '_, M> {
    fn route(&self) -> (&filament_exact::Bounds, &filament_exact::StorageBudget) {
        (self.native.bounds, self.native.storage)
    }

    fn poll(&mut self) -> Result<(), RecordingRefusal> {
        (self.operations.poll)(self.native).map_err(RecordingRefusal::native_prefix_failure)
    }

    fn reserve(&mut self, bytes: u128) -> Result<(), RecordingRefusal> {
        self.poll()?;
        let (operations, native, locus) = (self.operations, self.native, self.native.locus);
        grow(
            &mut self.held,
            bytes,
            |bytes| {
                let bytes = usize::try_from(bytes).map_err(|_| unrepresentable())?;
                (operations.reserve)(native, bytes).map_err(RecordingRefusal::native_prefix_failure)
            },
            |stop| {
                RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Stopped {
                    stop,
                    locus: Some(locus),
                })
            },
        )
    }
}

/// The funding and definition-reading callbacks of one raw assessment.
pub(super) struct RecordingCharges<'s> {
    pub(super) funds: &'s mut dyn RecordingFunds,
    pub(super) definition: &'s mut (dyn FnMut(
        &ObservationEvidence,
        &EvalContext<'_>,
    ) -> Result<filament_exact::NodeKey, RecordingRefusal>
                 + 's),
}

/// The monitor a requirement obligation runs. The caller's route it runs
/// under travels beside it.
#[derive(Clone, Copy)]
pub(super) struct RequirementEnv {
    pub(super) monitor: RequirementMonitor,
    /// Whether the admitted closure record is `closed`, read once at admission.
    pub(super) closed: bool,
}
