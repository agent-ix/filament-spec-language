// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer facade for protocol recording services.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

pub use fsl_engine_protocol::protocol_analysis::recording::*;

use super::recording_workflow_bindings::RecordingWorkflowBindings;
use fsl_engine_protocol::protocol_analysis::recording as producer;
use fsl_engine_protocol::protocol_analysis::recording_input::Input as CheckedPackage;
use fsl_engine_protocol::protocol_analysis::recording_request::ActivatedRolePopulation;
#[cfg(feature = "test-support")]
use fsl_engine_protocol::protocol_analysis::recording_request::RecordingCompensationLimits;
use ix_trace_rs::implements;
use std::sync::Arc;

pub(super) type AssessedPrefixes = (
    Arc<RecordingAssessment>,
    Option<Vec<Arc<RecordingAssessment>>>,
);
type RetainedCounterexample = (Vec<u8>, serde_json::Value, Vec<usize>, Option<usize>);

/// Assess through the original engine and genuine temporal monitor binding.
///
/// # Errors
/// Preserves the original recording admission and resource refusals.
pub fn assess_recording(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
) -> Result<RecordingAssessment, RecordingRefusal> {
    producer::assess_recording(
        package,
        bytes,
        selected_execution_instance,
        selected_workflow_bindings,
        monitor_requirement,
    )
}

/// Assess through the original engine and genuine temporal monitor binding.
///
/// # Errors
/// Preserves the original recording admission and resource refusals.
pub fn assess_recording_incrementally(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
) -> Result<Vec<RecordingAssessment>, PrefixRefusal> {
    producer::assess_recording_incrementally(
        package,
        bytes,
        selected_execution_instance,
        selected_workflow_bindings,
        monitor_requirement,
    )
}

/// Assess through the original engine and genuine temporal monitor binding.
///
/// # Errors
/// Preserves the original recording admission and resource refusals.
pub fn assess_recording_with_population(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    population: Option<&[ActivatedRolePopulation]>,
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
) -> Result<RecordingAssessment, RecordingRefusal> {
    producer::assess_recording_with_population(
        package,
        bytes,
        population,
        selected_execution_instance,
        selected_workflow_bindings,
        monitor_requirement,
    )
}

/// Assess through the original engine and genuine temporal monitor binding.
///
/// # Errors
/// Preserves the original recording admission and resource refusals.
#[cfg(feature = "test-support")]
pub fn recording_assessment_package(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    compensation_limits: &RecordingCompensationLimits,
) -> Result<RecordingAssessment, RecordingRefusal> {
    recording_assessment_package_cancellable(
        input,
        selected_protocol,
        bytes,
        selected_execution_instance,
        selected_workflow_bindings,
        compensation_limits,
        &filament_exact::Cancel::new(),
    )
}

/// [`recording_assessment_package`] under the caller's cancellation handle.
///
/// # Errors
/// A cancelled refusal when `cancel` fired; otherwise as the uncancellable entry.
#[cfg(feature = "test-support")]
pub fn recording_assessment_package_cancellable(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    compensation_limits: &RecordingCompensationLimits,
    cancel: &filament_exact::Cancel,
) -> Result<RecordingAssessment, RecordingRefusal> {
    producer::recording_assessment_package(
        input,
        selected_protocol,
        bytes,
        producer::RecordingPackageSelection {
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
            compensation_limits,
        },
        cancel,
        monitor_requirement,
    )
}

/// The assessment of each causal-order prefix of a package-route recording.
///
/// # Errors
/// The first refused prefix.
#[cfg(feature = "test-support")]
pub fn recording_prefixes_package(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    compensation_limits: &RecordingCompensationLimits,
) -> Result<Vec<RecordingAssessment>, PrefixRefusal> {
    let cancel = filament_exact::Cancel::new();
    producer::assess_selected_prefixes(
        &CheckedPackage::PackageBorrowed(input),
        selected_protocol,
        bytes,
        RecordingSelection {
            monitor_requirement,
            population: None,
            capacities: &[],
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: None,
            cancel: &cancel,
            accounting: published_accounting(),
        },
    )
}

/// Run the original temporal requirement monitor at the recording's call point.
///
/// The source route reads the checked source package's clause through the
/// genuine temporal monitor; the package route reads the admitted package's
/// own clause through the package evaluator. Both run under the caller's
/// cancellation and accounting limits.
///
/// # Errors
/// A requirement's trace refusal, evaluation failure, or cancellation.
#[implements("FR-895-AC-8", "FR-895-AC-68")]
pub fn monitor_requirement(
    run: RequirementRun<'_, '_>,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let RequirementRun {
        route,
        name,
        subject,
        closed,
        cancel,
        accounting,
    } = run;
    let verdict = match route {
        RequirementRoute::Source { package, samples } => {
            source_requirement(package, name, subject, &samples, closed, cancel, accounting)?
        }
        RequirementRoute::Package {
            owner,
            clause,
            key,
            records,
            budget,
        } => package_requirement(
            (owner, clause, key),
            &records,
            budget,
            name,
            closed,
            cancel,
            accounting,
        )?,
    };
    match cancel.cause() {
        Some(cause) => Err(cancelled(cause)),
        None => Ok(verdict),
    }
}

fn cancelled(cause: filament_exact::CancelCause) -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(
        cause,
    ))
}

#[implements("FR-895-AC-67")]
#[implements("FR-895-AC-72", "FR-895-AC-73")]
fn source_requirement(
    package: &fsl_package::CheckedPackage,
    clause_name: &str,
    subject: filament_exact::ValueType,
    samples: &[filament_exact::Value],
    closed: bool,
    cancel: &filament_exact::Cancel,
    accounting: filament_exact::ScalarLimits,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    let sources = [];
    let request = fsl_monitor::monitor::MonitorRequest {
        clauses: vec![fsl_monitor::monitor::MonitorClause {
            name: clause_name.to_owned(),
            over: None,
        }],
        trace: fsl_monitor::monitor::MonitorTrace::Samples { subject, samples },
        snapshots: &snapshots,
        packages: &packages,
        sources: &sources,
        temporal_selections: &[],
    };
    let limits = fsl_monitor::monitor::MonitorLimits {
        clause: fsl_replay::spine::CarriedClauseLimits {
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            model: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            accounting,
            max_window_values: fsl_monitor::monitor::DEFAULT_MAX_WINDOW_VALUES,
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        },
        retained_positions: fsl_monitor::monitor::DEFAULT_RETAINED_POSITIONS,
        retained_identities: fsl_monitor::monitor::DEFAULT_RETAINED_IDENTITIES,
    };
    let outcome = fsl_monitor::monitor::monitor(package, &request, &limits, cancel)
        .map_err(|failure| monitor_failure(clause_name, failure))?
        .into_value();
    let Some(record) = outcome.records.first() else {
        return Err(RecordingRefusal::fault(
            "requirement-evaluation",
            format!("requirement `{clause_name}` produced no record"),
        ));
    };
    temporal_verdict(clause_name, &record.report().disposition, closed, cancel)
}

#[implements("FR-283-AC-13", "FR-895-AC-68")]
fn monitor_failure(
    name: &str,
    failure: fsl_foundation::diagnostic::StageFailure<fsl_monitor::monitor::MonitorRefusal>,
) -> RecordingRefusal {
    use fsl_foundation::diagnostic::StageFailure;
    use fsl_monitor::monitor::MonitorRefusal;
    use fsl_semantics::model::observation::AdmissionFailure;

    if let StageFailure::Cancelled(cause) = &failure {
        return cancelled(*cause);
    }
    // The samples reader rejects an unsupported sample profile before it
    // evaluates a condition. Only its input diagnostic belongs to the recording.
    if let StageFailure::Refused(MonitorRefusal::ClauseRefused { clause, failure }) = &failure {
        if let AdmissionFailure::Refused(record) = failure.as_ref() {
            if record.catalog.code() == "invalid_runtime_input" {
                return RecordingRefusal::new(
                    record.catalog.cause(),
                    format!("requirement `{clause}` refused the recording samples"),
                    None,
                );
            }
        }
    }
    RecordingRefusal::fault(
        "requirement-evaluation",
        format!("requirement `{name}` could not be evaluated"),
    )
}

#[implements("FR-645-AC-3")]
fn trace_refusal(
    name: &str,
    disposition: &fsl_replay::spine::ClauseDisposition,
) -> RecordingRefusal {
    use fsl_replay::spine::ClauseDisposition;
    match disposition {
        ClauseDisposition::TraceRefused(refusal) => RecordingRefusal::new(
            "invalid-value",
            format!("requirement `{name}`: {}", refusal.message),
            None,
        ),
        ClauseDisposition::TemporalRefusal(refusal)
            if refusal.catalog_code().code() == "invalid_runtime_input" =>
        {
            RecordingRefusal::new(
                refusal.catalog_code().cause(),
                format!("requirement `{name}`: {refusal}"),
                None,
            )
        }
        other => RecordingRefusal::fault(
            "requirement-evaluation",
            format!("requirement `{name}` produced no temporal verdict: {other:?}"),
        ),
    }
}

#[implements("FR-895-AC-67")]
#[implements("FR-895-AC-72", "FR-895-AC-73")]
fn package_requirement(
    (owner, clause, key): (
        &fsl_eval::simulation::model::PackageModelInput<'_>,
        &filament_checked::model::temporal::CheckedTemporalClause,
        &filament_exact::NodeKey,
    ),
    records: &[String],
    budget: Option<std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>>,
    name: &str,
    closed: bool,
    cancel: &filament_exact::Cancel,
    accounting: filament_exact::ScalarLimits,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let bare = owner.package();
    let trace = fsl_replay::spine::TraceInput::Finite(
        records
            .iter()
            .map(|record| fsl_replay::spine::sample_position(record))
            .collect(),
    );
    let input = owner.input();
    let report =
        fsl_replay::spine::run_package_sampled(&fsl_replay::spine::PackageSampledRequest {
            package: bare,
            sources: &[],
            ledger: None,
            progress_capacity: fsl_replay::spine::SpineLimits::default()
                .progress
                .covered_positions,
            evaluator: bare.into(),
            name,
            clause: Some((clause, key)),
            types: input.types,
            trace: &trace,
            authenticated: None,
            native_join_budget: budget,
            cancel,
            accounting,
        });
    let report = report.map_err(|error| {
        if let Some(cause) = cancel.cause() {
            return cancelled(cause);
        }
        RecordingRefusal::fault(
            "requirement-evaluation",
            format!("requirement `{name}` could not be evaluated on the package route: {error:?}"),
        )
    })?;
    temporal_verdict(name, &report.disposition, closed, cancel)
}

/// Interpret the original clause report on both routes. The recording
/// engine applies closure to missing evidence after temporal evaluation.
#[implements(
    "FR-895-AC-8",
    "FR-895-AC-67",
    "FR-895-AC-68",
    "FR-895-AC-72",
    "FR-895-AC-73"
)]
fn temporal_verdict(
    name: &str,
    disposition: &fsl_replay::spine::ClauseDisposition,
    closed: bool,
    cancel: &filament_exact::Cancel,
) -> Result<RequirementVerdict, RecordingRefusal> {
    use fsl_replay::spine::{ClauseDisposition, TemporalUndefinedCause, TemporalVerdict as V};
    let ClauseDisposition::Temporal(verdict) = disposition else {
        return Err(trace_refusal(name, disposition));
    };
    // A tripped handle surfaces through the meter as a limit; it is the stop.
    if let Some(cause) = cancel.cause() {
        if !matches!(verdict, V::Holds | V::Violated { .. } | V::Inactive) {
            return Err(cancelled(cause));
        }
    }
    match verdict {
        V::Holds => Ok(Some((RecordingVerdict::Satisfied, None))),
        V::Undefined {
            cause: TemporalUndefinedCause::InsufficientData { .. },
            ..
        } => Ok(None),
        V::Violated { .. } | V::Undefined { .. } | V::SharedWindowUndefined(_) => Ok(Some((
            RecordingVerdict::Violated,
            Some(RecordingCause::Unexpected),
        ))),
        V::Inactive if closed => Ok(Some((RecordingVerdict::Satisfied, None))),
        V::Inactive => Ok(Some((RecordingVerdict::Pending, None))),
        V::Pending
        | V::PendingWindow { .. }
        | V::PendingNextEvent { .. }
        | V::Indeterminate { .. }
        | V::MissingFairnessPremise { .. } => Ok(None),
        V::Cancelled(cause) => Err(cancelled(*cause)),
        V::Incomplete(_)
        | V::ActivationIncomplete { .. }
        | V::WindowLimitReached { .. }
        | V::ProgressLimitReached(_)
        | V::ExpansionLimitReached(_) => Err(RecordingRefusal::limit(
            "requirement-evaluation",
            format!("requirement `{name}` stopped at an evaluation limit: {verdict:?}"),
        )),
        V::FamilyIncomplete(_)
        | V::SharedFamilyIncomplete(_)
        | V::SharedWindowFamilyIncomplete(_) => Err(RecordingRefusal::fault(
            "requirement-evaluation",
            undecided_requirement_detail(name),
        )),
    }
}

fn undecided_requirement_detail(name: &str) -> String {
    format!("requirement `{name}` could not be decided")
}

#[implements("FR-895-AC-56", "FR-895-AC-57")]
fn project_native_recording_value<
    M: fsl_eval::simulation::protocol::MemoryModel,
    T: filament_canonical::FixedShape + ?Sized,
>(
    native: NativeSubject<'_, '_, M>,
    value: &T,
) -> Result<serde_json::Value, fsl_replay::NativeProtocolPrefixRefusal> {
    fsl_replay::project_native_protocol_output(
        native.system,
        native.original,
        native.cancel,
        value,
        native.locus,
    )
}

fn native_recording_operations<M: fsl_eval::simulation::protocol::MemoryModel>(
) -> NativeRecordingOperations<M> {
    NativeRecordingOperations {
        charge: |native, kind, amount| {
            fsl_replay::protocol_analysis::admit_native_protocol_charge(
                native.system,
                native.original,
                native.cancel,
                kind,
                amount,
                native.locus,
            )
        },
        json_ownership: |native, value| {
            fsl_replay::protocol_analysis::admit_native_protocol_json_ownership(
                native.system,
                native.original,
                native.cancel,
                value,
                native.locus,
            )
        },
        project_workflow_instance: project_native_recording_value::<
            M,
            fsl_foundation::WorkflowInstanceKey,
        >,
        project_role_instance: project_native_recording_value::<M, RecordingRoleInstance>,
        project_occurrence_ordinal: project_native_recording_value::<M, u64>,
        project_premises: project_native_recording_value::<M, [RecordingPremise]>,
        project_compact_index: project_native_recording_value::<M, usize>,
    }
}

/// Assess the original native subject with its genuine admission operations.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
pub fn assess_selected_recording_native<
    'a,
    M: fsl_eval::simulation::protocol::MemoryModel + 'static,
>(
    input: &CheckedPackage<'a, '_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    original_indices: Option<(&[usize], usize)>,
    native: NativeSubject<'_, 'a, M>,
    before_prefix: impl FnOnce(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
    ) -> Result<
        Arc<fsl_replay::outcome::RecordingConformanceOutput>,
        RecordingRefusal,
    >,
) -> Result<Arc<RecordingAssessment>, RecordingRefusal> {
    producer::assess_selected_recording_native(
        &native_recording_operations(),
        input,
        producer::SelectedRecording {
            selected_protocol,
            bytes,
            selection,
            original_indices,
        },
        native,
        before_prefix,
    )
}

/// Retain and assess the original native prefixes using their original owner.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
pub fn assess_selected_recording_native_prefixes<
    'a,
    M: fsl_eval::simulation::protocol::MemoryModel + 'static,
>(
    input: &CheckedPackage<'a, '_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    native: NativeSubject<'_, 'a, M>,
    before_prefix: impl FnMut(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
    ) -> Result<
        Arc<fsl_replay::outcome::RecordingConformanceOutput>,
        RecordingRefusal,
    >,
) -> Result<AssessedPrefixes, RecordingRefusal> {
    producer::assess_selected_recording_native_prefixes(
        &native_recording_operations(),
        input,
        selected_protocol,
        bytes,
        selection,
        native,
        before_prefix,
    )
}

/// Retain a real causal counterexample against its original native budget.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
pub fn recording_counterexample_retained_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    deciding_key: Option<&filament_exact::NodeKey>,
    native: NativeSubject<'_, '_, M>,
    at_least: usize,
) -> Result<RetainedCounterexample, RecordingRefusal> {
    producer::recording_counterexample_retained_funded(
        &native_recording_operations(),
        assessment,
        admitted,
        deciding_key,
        native,
        at_least,
    )
}

/// Assess a raw recording with its original funded read operation.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
pub fn assess_selected_recording_against_decision(
    original: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    expected: &filament_exact::NodeKey,
    cancel: &filament_exact::Cancel,
) -> Result<(RecordingAssessment, bool), RecordingRefusal> {
    producer::assess_selected_recording_against_decision(
        fsl_replay::protocol_analysis::admit_recording_read_charge,
        original,
        selected_protocol,
        bytes,
        selection,
        expected,
        cancel,
    )
}

/// The original request selections used to assess a funded raw recording decision.
#[cfg(feature = "test-support")]
pub struct RecordingDecisionSelection<'population, 'capacities, 'limits, 'execution, 'bindings> {
    /// Activated roles supplied by the caller, when selected.
    pub population: Option<&'population [ActivatedRolePopulation]>,
    /// Original capacity bindings.
    pub capacities: &'capacities [fsl_eval::model_subject::CapacityBinding],
    /// Caller-owned compensation limits.
    pub compensation_limits: &'limits RecordingCompensationLimits,
    /// Original selected execution instance, when present.
    pub execution_instance: Option<&'execution fsl_foundation::WorkflowInstanceKey>,
    /// Original workflow bindings, when present.
    pub workflow_bindings: Option<&'bindings RecordingWorkflowBindings>,
}

/// Inspect the original raw recording decision through its funded caller.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
#[cfg(feature = "test-support")]
#[implements("FR-991-AC-4", "FSpec-FR-737-AC-14")]
pub fn recording_assessment_decision(
    original: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingDecisionSelection<'_, '_, '_, '_, '_>,
    expected: &filament_exact::NodeKey,
    cancel: &filament_exact::Cancel,
) -> Result<(RecordingAssessment, bool, bool), RecordingRefusal> {
    let RecordingDecisionSelection {
        population,
        capacities,
        compensation_limits,
        execution_instance: selected_execution_instance,
        workflow_bindings: selected_workflow_bindings,
    } = selection;
    let (assessment, matches) = assess_selected_recording_against_decision(
        original,
        selected_protocol,
        bytes,
        RecordingSelection {
            monitor_requirement,
            population,
            capacities,
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
            cancel,
            accounting: published_accounting(),
        },
        expected,
        cancel,
    )?;
    let eligible = assessment.absence_is_eligible();
    Ok((assessment, matches, eligible))
}

#[cfg(feature = "test-support")]
pub use super::recording_workflow_bindings::{
    recording_assessment_native, recording_assessment_native_prefixes,
};

#[cfg(test)]
mod tests {
    use super::{
        assess_selected_recording_native, native_recording_operations, CheckedPackage,
        NativeSubject, RecordingSelection,
    };
    use crate::counter::CounterStarts as _;
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use filament_exact::{Cancel, CancelCause};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::simulation::model::{ModelSystem, ReferenceBudget};
    use fsl_eval::simulation::protocol::{ProtocolSystem, Sc};
    use fsl_replay::NativeProtocolPrefixRefusal;
    use ix_trace_rs::trace;
    use std::sync::{Arc, Mutex};

    #[trace("FR-895-AC-67")]
    #[test]
    fn monitor_failure_detail_omits_debug_variant_payload() {
        let failure = fsl_foundation::diagnostic::StageFailure::Refused(
            fsl_monitor::monitor::MonitorRefusal::UnknownClause {
                name: "Safety".to_owned(),
            },
        );
        let refusal = super::monitor_failure("Safety", failure);
        let detail = refusal.to_string();
        assert!(
            detail.contains("requirement `Safety` could not be evaluated"),
            "{detail}"
        );
        assert!(!detail.contains("UnknownClause"), "{detail}");
        assert!(!detail.contains('{') && !detail.contains('}'), "{detail}");
    }

    #[trace("FR-895-AC-67")]
    #[test]
    fn undecided_requirement_detail_has_no_temporal_variant_or_braces() {
        let detail = super::undecided_requirement_detail("Safety");
        assert_eq!(detail, "requirement `Safety` could not be decided");
        assert!(!detail.contains("FamilyIncomplete"), "{detail}");
        assert!(!detail.contains('{') && !detail.contains('}'), "{detail}");
    }

    fn with_original(
        work: u64,
        storage: u64,
        run: impl FnOnce(&ProtocolSystem<'_, Sc>, &ReferenceBudget, &Cancel),
    ) {
        let document = crate::counter::symmetric_document();
        let package = crate::counter::package_with_profiles(
            &document,
            "profile p = \"filament.protocol.finite-global/v1\";\n",
            "protocol Flow using p over (input: M::Counter) on origin {
                role R on M::Counter;
                run sequence Main { event Started by R as (started: Boolean) { true }; }
                finish End as (outcome: Boolean) { true };
            }",
        );
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("recording-operations", &[("a", 0)])];
        let model = crate::counter::subject(
            &package,
            &documents,
            initial,
            &["a"],
            crate::counter::UNLIMITED,
        );
        let mut subject = crate::protocol_analysis::protocol_subject_from_input(
            model,
            "Flow".to_owned(),
            crate::counter::instance("a"),
            vec![fsl_eval::model_subject::RoleBinding {
                role: "R".to_owned(),
                model: crate::counter::PACKAGE.to_owned(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .expect("genuine checked protocol subject");
        let original = (
            Arc::new(Mutex::new(NativeJoinBudget::new(work, storage))),
            IdentityLimits {
                input_bytes: 8_000_000,
            },
        );
        let cancel = Cancel::new();
        subject.model.simulation.input = subject
            .model
            .simulation
            .input
            .clone()
            .with_reference_budget(Arc::clone(&original.0), original.1);
        let model = ModelSystem::new(subject.model.simulation.clone()).expect("original model");
        model.cancel_plan_with(&cancel);
        let system = ProtocolSystem::new(model, &subject, Sc)
            .expect("original protocol")
            .with_identity_limits(original.1);
        run(&system, &original, &cancel);
    }

    fn assert_entry_keeps_first(
        native: NativeSubject<'_, '_, Sc>,
        first: &NativeProtocolPrefixRefusal,
    ) {
        let before = native.original.0.lock().unwrap().consumed();
        native.cancel.cancel(CancelCause::Requested);
        let later = NativeSubject {
            locus: NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(99),
                form: "later-recording-entry",
            },
            ..native
        };
        let limits = Default::default();
        let error = assess_selected_recording_native(
            &CheckedPackage::Source(
                native
                    .system
                    .model()
                    .input()
                    .source_package()
                    .expect("original source"),
            ),
            "Flow",
            b"{}",
            RecordingSelection {
                monitor_requirement: super::monitor_requirement,
                population: None,
                capacities: &[],
                compensation_limits: &limits,
                execution_instance: None,
                workflow_bindings: None,
                cancel: &filament_exact::Cancel::new(),
                accounting: super::published_accounting(),
            },
            None,
            later,
            |_, _, _| panic!("first denial must precede recording admission and publication"),
        )
        .expect_err("the actual engine entry preserves the original stop");
        assert_eq!(error.native_prefix(), Some(first));
        assert_eq!(native.original.0.lock().unwrap().consumed(), before);
    }

    #[test]
    #[trace("FR-895-AC-57")]
    fn native_recording_entry_preserves_bound_charge_first_denials_after_cancel() {
        for (work, storage, denied_kind, paid_kind) in [
            (
                0,
                1_000_000,
                NativeJoinChargeKind::Work,
                NativeJoinChargeKind::Storage,
            ),
            (
                1_000_000,
                0,
                NativeJoinChargeKind::Storage,
                NativeJoinChargeKind::Work,
            ),
        ] {
            with_original(work, storage, |system, original, cancel| {
                let operations = native_recording_operations();
                let locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(17),
                    form: "first-bound-recording-charge",
                };
                let native = NativeSubject {
                    system,
                    original,
                    cancel,
                    locus,
                };
                (operations.charge)(native, paid_kind, 3).expect("preconsumed original allowance");
                let first =
                    (operations.charge)(native, denied_kind, 1).expect_err("first unpaid charge");
                assert!(
                    matches!(&first, NativeProtocolPrefixRefusal::Budget { denied, locus: Some(actual), .. } if denied.kind == denied_kind && denied.amount == 1 && *actual == locus)
                );
                assert_entry_keeps_first(native, &first);
            });
        }
    }

    #[test]
    #[trace("FR-895-AC-57")]
    fn native_recording_entry_preserves_bound_json_first_denials_and_payload_owner() {
        let payload: serde_json::Value = serde_json::from_str(
            r#"{"record":[123456789012345678901234567890,"original owned text"]}"#,
        )
        .unwrap();
        let pointer = payload["record"][1].as_str().unwrap().as_ptr();
        with_original(1_000_000, 1_000_000, |system, original, cancel| {
            let native = NativeSubject {
                system,
                original,
                cancel,
                locus: NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(18),
                    form: "bound-json-owner",
                },
            };
            let before = original.0.lock().unwrap().consumed();
            (native_recording_operations().json_ownership)(native, &payload)
                .expect("genuine bound JSON ownership");
            let after = original.0.lock().unwrap().consumed();
            assert!(after.work > before.work && after.storage > before.storage);
            assert_eq!(payload["record"][1].as_str().unwrap().as_ptr(), pointer);
        });
        for (work, storage, denied_kind) in [
            (0, 1_000_000, NativeJoinChargeKind::Work),
            (1_000_000, 0, NativeJoinChargeKind::Storage),
        ] {
            with_original(work, storage, |system, original, cancel| {
                let native = NativeSubject {
                    system,
                    original,
                    cancel,
                    locus: NativeJoinLocus {
                        source: NativeJoinLocusSource::AdapterRow(19),
                        form: "first-bound-json-owner",
                    },
                };
                let first = (native_recording_operations().json_ownership)(native, &payload)
                    .expect_err("original ownership allowance");
                assert!(
                    matches!(&first, NativeProtocolPrefixRefusal::Budget { denied, locus: Some(actual), .. } if denied.kind == denied_kind && *actual == native.locus)
                );
                assert_eq!(payload["record"][1].as_str().unwrap().as_ptr(), pointer);
                assert_entry_keeps_first(native, &first);
            });
        }
    }

    #[test]
    #[trace("FR-895-AC-57")]
    fn native_recording_projection_operations_preserve_concrete_values() {
        with_original(1_000_000, 1_000_000, |system, original, cancel| {
            let native = NativeSubject {
                system,
                original,
                cancel,
                locus: NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(20),
                    form: "recording-projection-operations",
                },
            };
            let operations = native_recording_operations();
            let workflow_instance = fsl_foundation::WorkflowInstanceKey::try_new(
                "recording-test".to_owned(),
                vec![0, 255, 128],
            )
            .expect("valid workflow instance key");
            let role_instance = super::RecordingRoleInstance {
                authority: "recording-test".to_owned(),
                identity: "role-7".to_owned(),
            };
            let ordinal = 7_u64;
            let premises = [super::RecordingPremise {
                kind: super::RecordingPremiseKind::Branch,
                instance: Some(workflow_instance.clone()),
                node: "Flow::Main::Branch".to_owned(),
                role_instance: Some(role_instance.clone()),
            }];
            let compact_index = 3_usize;

            assert_eq!(
                (operations.project_workflow_instance)(native, &workflow_instance)
                    .expect("project workflow instance"),
                serde_json::to_value(&workflow_instance).expect("serialize workflow instance")
            );
            assert_eq!(
                (operations.project_role_instance)(native, &role_instance)
                    .expect("project role instance"),
                serde_json::to_value(&role_instance).expect("serialize role instance")
            );
            assert_eq!(
                (operations.project_occurrence_ordinal)(native, &ordinal)
                    .expect("project occurrence ordinal"),
                serde_json::to_value(ordinal).expect("serialize occurrence ordinal")
            );
            assert_eq!(
                (operations.project_premises)(native, premises.as_slice())
                    .expect("project closure premises"),
                serde_json::to_value(premises.as_slice()).expect("serialize closure premises")
            );
            assert_eq!(
                (operations.project_compact_index)(native, &compact_index)
                    .expect("project compact index"),
                serde_json::to_value(compact_index).expect("serialize compact index")
            );

            let spent = original.0.lock().unwrap().consumed();
            assert!(spent.work > 0 && spent.storage > 0);
            (operations.charge)(
                native,
                NativeJoinChargeKind::Work,
                u128::from(1_000_000 - spent.work),
            )
            .expect("consume the remaining original work allowance");
            let exhausted = original.0.lock().unwrap().consumed();
            assert_eq!(exhausted.work, 1_000_000);
            assert_eq!(exhausted.storage, spent.storage);

            let first = (operations.project_workflow_instance)(native, &workflow_instance)
                .expect_err("projection cannot replenish preconsumed original work");
            assert!(matches!(
                &first,
                NativeProtocolPrefixRefusal::Budget {
                    denied,
                    consumed,
                    limits,
                    locus: Some(actual),
                } if denied.kind == NativeJoinChargeKind::Work
                    && denied.amount == 1
                    && *consumed == exhausted
                    && limits.work == 1_000_000
                    && limits.storage == 1_000_000
                    && *actual == native.locus
            ));
            assert_eq!(original.0.lock().unwrap().consumed(), exhausted);

            let repeated = (operations.project_role_instance)(native, &role_instance)
                .expect_err("another typed projection retains the first original denial");
            assert_eq!(repeated, first);
            assert_eq!(original.0.lock().unwrap().consumed(), exhausted);

            cancel.cancel(CancelCause::Requested);
            let later = NativeSubject {
                locus: NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(21),
                    form: "later-recording-projection",
                },
                ..native
            };
            let after_cancel = (operations.project_workflow_instance)(later, &workflow_instance)
                .expect_err("cancellation cannot replace or resume the first unpaid projection");
            assert_eq!(after_cancel, first);
            assert_eq!(original.0.lock().unwrap().consumed(), exhausted);
        });
    }
}
