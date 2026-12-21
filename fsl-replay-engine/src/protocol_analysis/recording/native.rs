// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-request recording execution and its nonconstructible completion.

use super::super::recording_input::Input;
use super::super::recording_request::{ActivatedRolePopulation, RecordingCompensationLimits};
use super::super::recording_workflow_bindings::RecordingWorkflowBindings;
use super::super::{AssessedRoot, AssessedRootDraft};
use super::{
    AdmittedRecording, NativeRecordingOperations, NativeSubject, RecordingAssessment,
    RecordingRefusal,
};
use filament_contract_model::NativeJoinLocus;
use fsl_eval::model_subject::CapacityBinding;
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_eval::simulation::protocol::{ProtocolSystem, Ra, Sc, Tso};
use fsl_foundation::{RequestIndex, WorkflowInstanceKey};
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;
use ix_trace_rs::implements;
use std::sync::Arc;

/// A borrowed system with one of the three existing concrete native memory owners.
#[derive(Clone, Copy)]
pub enum NativeRecordingSystem<'r, 'model> {
    /// Sequentially consistent native execution.
    Sc(&'r ProtocolSystem<'model, Sc>),
    /// The original bounded native TSO execution.
    Tso(&'r ProtocolSystem<'model, Tso>),
    /// The original bounded native release/acquire execution.
    Ra(&'r ProtocolSystem<'model, Ra>),
}

/// The immutable original selection retained from preflight through issuance.
/// No operations table, requirement callback or supplied assessment enters it.
pub struct NativeRecordingRequest<'r, 'model, 'input> {
    pub(super) index: RequestIndex,
    pub(super) input: &'r Input<'model, 'input>,
    pub(super) protocol: &'r str,
    pub(super) system: NativeRecordingSystem<'r, 'model>,
    pub(super) bytes: &'r [u8],
    pub(super) population: Option<&'r [ActivatedRolePopulation]>,
    pub(super) capacities: &'r [CapacityBinding],
    pub(super) compensation: &'r RecordingCompensationLimits,
    pub(super) execution: Option<&'r WorkflowInstanceKey>,
    pub(super) workflow: Option<&'r RecordingWorkflowBindings>,
    pub(super) original: &'r ReferenceBudget,
    pub(super) locus: NativeJoinLocus,
    pub(super) root: &'r AssessedRootDraft,
    pub(super) incremental: bool,
    pub(super) backend: &'r str,
}

impl<'r, 'model, 'input> NativeRecordingRequest<'r, 'model, 'input> {
    /// Bind the original owner and root at the existing pre-publication preflight.
    ///
    /// # Errors
    /// Returns the original native ownership/resource refusal or an invalid selection.
    #[allow(
        clippy::too_many_arguments,
        reason = "The original recording selection and resource owners are retained directly."
    )]
    #[implements("FR-289-AC-3", "FR-896-AC-12")]
    pub fn bind(
        index: RequestIndex,
        input: &'r Input<'model, 'input>,
        protocol: &'r str,
        system: NativeRecordingSystem<'r, 'model>,
        bytes: &'r [u8],
        population: Option<&'r [ActivatedRolePopulation]>,
        capacities: &'r [CapacityBinding],
        compensation: &'r RecordingCompensationLimits,
        execution: Option<&'r WorkflowInstanceKey>,
        workflow: Option<&'r RecordingWorkflowBindings>,
        original: &'r ReferenceBudget,
        ctx: &fsl_eval::context::EvalContext<'_>,
        locus: NativeJoinLocus,
        root: &'r AssessedRootDraft,
        incremental: bool,
        backend: &'r str,
    ) -> Result<Self, RecordingRefusal> {
        if root.observation.is_none() {
            return Err(RecordingRefusal::new(
                "missing-member",
                "the original assessed_root.observation is required",
                None,
            ));
        }
        let object = root.object.as_ref().ok_or_else(|| {
            RecordingRefusal::new(
                "missing-member",
                "the original recording root has an object",
                None,
            )
        })?;
        macro_rules! check {
            ($system:expr) => {{
                if !super::lifecycle::same_original_scope(input, protocol, $system) {
                    return Err(RecordingRefusal::new(
                        "invalid-value",
                        "the recording retains its original checked protocol owner",
                        None,
                    ));
                }
                super::super::native_protocol_recording_root_matches(
                    $system, original, ctx, object, locus,
                )
                .map_err(RecordingRefusal::native_prefix_failure)?
            }};
        }
        let belongs = match system {
            NativeRecordingSystem::Sc(system) => check!(system),
            NativeRecordingSystem::Tso(system) => check!(system),
            NativeRecordingSystem::Ra(system) => check!(system),
        };
        if !belongs {
            return Err(RecordingRefusal::new(
                "invalid-value",
                "the original recording root belongs to its native subject",
                None,
            ));
        }
        Ok(Self {
            index,
            input,
            protocol,
            system,
            bytes,
            population,
            capacities,
            compensation,
            execution,
            workflow,
            original,
            locus,
            root,
            incremental,
            backend,
        })
    }
}

enum CompletionSource<'r, 'model, 'input> {
    Full(NativeRecordingRequest<'r, 'model, 'input>),
    Stream(
        Arc<super::session::NativeSessionBinding<'r, 'model>>,
        Option<super::SessionLimit>,
    ),
}

/// The actual native execution, consumed once by settlement.
/// Observation APIs and publication hooks cannot construct or clone it.
///
/// ```compile_fail,E0599
/// use fsl_replay_engine::protocol_analysis::recording::NativeRecordingCompletion;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn fabricate() { let _ = NativeRecordingCompletion::new(); }
/// ```
///
/// ```compile_fail,E0599
/// use fsl_replay_engine::protocol_analysis::recording::NativeRecordingCompletion;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn duplicate(done: NativeRecordingCompletion<'_, '_, '_>) { let _ = done.clone(); }
/// ```
pub struct NativeRecordingCompletion<'r, 'model, 'input> {
    source: CompletionSource<'r, 'model, 'input>,
    assessment: Arc<RecordingAssessment>,
    prefixes: Option<Vec<Arc<RecordingAssessment>>>,
    counterexample: Option<Arc<super::CheckedRecordingCounterexample>>,
    backend: Option<fsl_foundation::BackendId>,
}

impl<'r, 'model, 'input> NativeRecordingCompletion<'r, 'model, 'input> {
    /// The exact original request index, never a caller-supplied replacement.
    pub fn request_index(&self) -> RequestIndex {
        match &self.source {
            CompletionSource::Full(request) => request.index,
            CompletionSource::Stream(binding, _) => binding.index,
        }
    }
    /// The backend retained by the original native invocation.
    pub fn backend(&self) -> &str {
        match &self.source {
            CompletionSource::Full(request) => request.backend,
            CompletionSource::Stream(..) => "protocol-analysis",
        }
    }
    /// Consume only the already funded stream backend; full publishers retain theirs.
    pub fn take_stream_backend(&mut self) -> Option<fsl_foundation::BackendId> {
        self.backend.take()
    }
    /// Whether the actual admitted stream step supplied only prefix standing.
    pub fn is_stream_prefix(&self) -> bool {
        matches!(self.source, CompletionSource::Stream(..))
    }
    /// The actual original assessment, without a result setter.
    pub fn assessment(&self) -> &RecordingAssessment {
        &self.assessment
    }
    /// The same admitted assessment owner, without copying the observations.
    pub fn assessment_handle(&self) -> &Arc<RecordingAssessment> {
        &self.assessment
    }
    /// The original retained stream limit, if that admitted transition reached one.
    pub fn stream_limit(&self) -> Option<&super::SessionLimit> {
        match &self.source {
            CompletionSource::Stream(_, limit) => limit.as_ref(),
            _ => None,
        }
    }
    /// Whether this actual full refutation retains its issuer-checked counterexample.
    pub fn has_checked_refutation(&self) -> bool {
        self.counterexample.is_some()
    }
    /// Consume standing into observations; no issuer accepts those data back.
    #[implements("FR-289-AC-3")]
    pub fn into_observations(self) -> super::RecordingObservations {
        (self.assessment, self.prefixes, self.counterexample)
    }
    #[implements("FR-289-AC-3")]
    pub(super) fn stream(
        binding: Arc<super::session::NativeSessionBinding<'r, 'model>>,
        assessment: Arc<RecordingAssessment>,
        limit: Option<super::SessionLimit>,
        backend: fsl_foundation::BackendId,
    ) -> Self {
        Self {
            source: CompletionSource::Stream(binding, limit),
            assessment,
            prefixes: None,
            counterexample: None,
            backend: Some(backend),
        }
    }
}

fn projected<
    M: fsl_eval::simulation::protocol::MemoryModel,
    T: filament_canonical::FixedShape + ?Sized,
>(
    native: NativeSubject<'_, '_, M>,
    ctx: &fsl_eval::context::EvalContext<'_>,
    value: &T,
) -> Result<
    serde_json::Value,
    fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal,
> {
    fsl_replay_certificate_check::model_check::replay::native_wire::project_native_protocol_output(
        native.system,
        native.original,
        ctx,
        value,
        native.locus,
    )
}

fn operations<M: fsl_eval::simulation::protocol::MemoryModel>() -> NativeRecordingOperations<M> {
    NativeRecordingOperations {
        poll: |native| {
            super::super::admit_native_protocol_work(
                native.system,
                native.original,
                native.bounds,
                native.locus,
            )
        },
        reserve: |native, bytes| {
            super::super::reserve_native_protocol_storage(
                native.system,
                native.original,
                native.bounds,
                bytes,
                native.locus,
            )
        },
        json_ownership: |native, ctx, value| {
            super::super::admit_native_protocol_json_ownership(
                native.system,
                native.original,
                ctx,
                value,
                native.locus,
            )
        },
        project_workflow_instance: projected::<M, WorkflowInstanceKey>,
        project_role_instance: projected::<M, super::RecordingRoleInstance>,
        project_occurrence_ordinal: projected::<M, u64>,
        project_premises: projected::<M, [super::RecordingPremise]>,
        project_compact_index: projected::<M, usize>,
    }
}

/// Execute the original recording with private concrete native operations,
/// under the caller's route. The publication hook cannot replace the
/// mandatory one-shot check or its error.
///
/// # Errors
/// Returns the original selection, ownership, publication or native resource
/// refusal, or the route's stop.
#[implements("FR-289-AC-3", "FR-895-AC-56", "FR-895-AC-61")]
pub fn assess_recording_native<'r, 'model, 'input>(
    request: NativeRecordingRequest<'r, 'model, 'input>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
    mut before_prefix: impl FnMut(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
        &mut fsl_eval::context::EvalContext<'_>,
        &mut dyn FnMut(&mut fsl_eval::context::EvalContext<'_>) -> bool,
    ) -> Result<
        Result<
            Arc<fsl_replay_base::outcome::recording_vocabulary::RecordingConformanceOutput>,
            RecordingRefusal,
        >,
        filament_exact::Stop,
    >,
) -> Result<NativeRecordingCompletion<'r, 'model, 'input>, RecordingRefusal> {
    let (assessment, prefixes, counterexample) = match request.system {
        NativeRecordingSystem::Sc(system) => execute(&request, system, ctx, &mut before_prefix)?,
        NativeRecordingSystem::Tso(system) => execute(&request, system, ctx, &mut before_prefix)?,
        NativeRecordingSystem::Ra(system) => execute(&request, system, ctx, &mut before_prefix)?,
    };
    Ok(NativeRecordingCompletion {
        source: CompletionSource::Full(request),
        assessment,
        prefixes,
        counterexample,
        backend: None,
    })
}

/// What native execution assesses: the whole recording, each prefix when
/// asked for, and the counterexample when the recording does not conform.
type Executed = (
    Arc<RecordingAssessment>,
    Option<Vec<Arc<RecordingAssessment>>>,
    Option<Arc<super::CheckedRecordingCounterexample>>,
);

#[implements("FR-289-AC-3", "FR-895-AC-56", "FR-895-AC-61")]
fn execute<M: fsl_eval::simulation::protocol::MemoryModel + 'static>(
    request: &NativeRecordingRequest<'_, '_, '_>,
    system: &ProtocolSystem<'_, M>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
    before_prefix: &mut impl FnMut(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
        &mut fsl_eval::context::EvalContext<'_>,
        &mut dyn FnMut(&mut fsl_eval::context::EvalContext<'_>) -> bool,
    ) -> Result<
        Result<
            Arc<fsl_replay_base::outcome::recording_vocabulary::RecordingConformanceOutput>,
            RecordingRefusal,
        >,
        filament_exact::Stop,
    >,
) -> Result<Executed, RecordingRefusal> {
    let operations = operations::<M>();
    let selection = super::RecordingSelection {
        monitor_requirement: super::monitor_requirement,
        population: request.population,
        capacities: request.capacities,
        compensation_limits: request.compensation,
        execution_instance: request.execution,
        workflow_bindings: request.workflow,
    };
    let bounds = ctx.bounds();
    let storage = ctx.builder().clone();
    let native = NativeSubject {
        system,
        original: request.original,
        bounds,
        storage: &storage,
        locus: request.locus,
    };
    // This copy remains after the caller's original header preparation and
    // before the original recording admission, exactly once. Its lease lives
    // as long as the copied root does.
    let (root, _root_storage) = super::super::copy_assessed_root_funded(
        request.root,
        system,
        request.original,
        bounds,
        request.locus,
    )
    .map_err(RecordingRefusal::native_prefix_failure)?;
    let mut root = Some(AssessedRoot::new(Some(root)).map_err(|_| {
        RecordingRefusal::fault(
            "recording-original-root",
            "the admitted original root has every member",
        )
    })?);
    let mut first = true;
    let mut counterexample = None;
    let mut publication = |assessment: &RecordingAssessment,
                           admitted: &AdmittedRecording,
                           deciding: Option<&filament_exact::NodeKey>,
                           ctx: &mut fsl_eval::context::EvalContext<'_>| {
        let full = first;
        first = false;
        let required = full && assessment.global().label == "refuted";
        let mut checked = None;
        let mut check = |context: &mut fsl_eval::context::EvalContext<'_>| {
            if !required {
                return true;
            }
            if checked.is_none() {
                checked = Some(match root.take() {
                    Some(root) => super::refutation::prepare_recording_counterexample(
                        &operations,
                        (assessment, admitted),
                        deciding,
                        root,
                        selection,
                        native,
                        context,
                    ),
                    None => Err(RecordingRefusal::fault(
                        "recording-original-root",
                        "one full refutation owns its original root",
                    )),
                });
            }
            if let Some(Ok(original)) = checked.as_ref() {
                let _ = assessment.checked_counterexample.set(Arc::clone(original));
                true
            } else {
                false
            }
        };
        let published = match before_prefix(assessment, admitted, deciding, ctx, &mut check) {
            Ok(published) => published,
            Err(stop) => Err(RecordingRefusal::native_prefix_failure(
                NativeProtocolPrefixRefusal::Stopped {
                    stop,
                    locus: Some(request.locus),
                },
            )),
        };
        if published.is_ok() {
            // A hook cannot bypass the mandatory check by simply returning output.
            let _continue_publication = check(ctx);
        }
        drop(check);
        match checked {
            Some(Ok(original)) => {
                counterexample = Some(original);
                published
            }
            Some(Err(original)) => {
                // The check's original error precedes any subsequent hook error.
                let safe = match published {
                    Ok(raw) => Some(raw),
                    Err(mut later) => later.take_safe_output(),
                };
                Err(match safe {
                    Some(raw) => original.with_safe_output(raw),
                    None => original,
                })
            }
            None => published,
        }
    };
    let (assessment, prefixes) = if request.incremental {
        super::assess_selected_recording_native_prefixes(
            &operations,
            request.input,
            (request.protocol, request.bytes),
            selection,
            native,
            ctx,
            &mut publication,
        )?
    } else {
        (
            super::assess_selected_recording_native(
                &operations,
                request.input,
                super::SelectedRecording {
                    selected_protocol: request.protocol,
                    bytes: request.bytes,
                    selection,
                    original_indices: None,
                },
                native,
                ctx,
                &mut publication,
            )?,
            None,
        )
    };
    drop(publication);
    Ok((assessment, prefixes, counterexample))
}
