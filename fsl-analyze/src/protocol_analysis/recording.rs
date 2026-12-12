// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer facade for protocol recording services.

pub use fsl_engine_protocol::protocol_analysis::recording::*;

use fsl_engine_protocol::protocol_analysis::recording as producer;
use fsl_engine_protocol::protocol_analysis::recording_input::Input as CheckedPackage;
#[cfg(feature = "test-support")]
use ix_trace_rs::implements;
use std::sync::Arc;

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
        selected_protocol,
        bytes,
        selection,
        original_indices,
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
) -> Result<
    (
        Arc<RecordingAssessment>,
        Option<Vec<Arc<RecordingAssessment>>>,
    ),
    RecordingRefusal,
> {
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
) -> Result<(Vec<u8>, serde_json::Value, Vec<usize>, Option<usize>), RecordingRefusal> {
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
    population: Option<
        &[fsl_engine_protocol::protocol_analysis::recording_request::ActivatedRolePopulation],
    >,
    capacities: &[fsl_eval::model_subject::CapacityBinding],
    compensation_limits: &fsl_engine_protocol::protocol_analysis::recording_request::RecordingCompensationLimits,
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<
        &super::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
    expected: &filament_exact::NodeKey,
    cancel: &filament_exact::Cancel,
) -> Result<(RecordingAssessment, bool, bool), RecordingRefusal> {
    let (assessment, matches) = assess_selected_recording_against_decision(
        original,
        selected_protocol,
        bytes,
        RecordingSelection {
            population,
            capacities,
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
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
