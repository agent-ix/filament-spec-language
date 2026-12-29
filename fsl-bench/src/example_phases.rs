// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opt-in phase diagnostics for manifest-backed Analyze and Run requests.

use std::cell::RefCell;
use std::path::Path;
use std::time::Instant;

use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, AnalyzePhase, AnalyzePhaseObservation, CommandLimits, RunLimits};
use serde::Serialize;

use crate::external_examples::{self, CommandKind, Observation, RequestError, Supported};
use crate::run_record::{Metric, NativeInvocationReceipt, Phase, PhaseObservation};

/// One example phase diagnostic, kept outside the counter-free campaign.
#[derive(Debug, Serialize)]
pub struct Diagnostic {
    /// Example identity in system/case form.
    pub case: String,
    /// Command selected by the example manifest.
    pub command: &'static str,
    /// Native outcome or refusal, including its original canonical bytes.
    pub outcome: Metric<Observation>,
    /// Recorded phase intervals, in completion order.
    pub phases: Metric<Vec<PhaseObservation>>,
    /// Native Analyze adapter entries, in request order.
    pub native_invocations: Metric<Vec<NativeInvocationReceipt>>,
}

/// Resolve and observe one example through its command's native path.
///
/// Missing intervals stay absent. Evaluation covers native Analyze adapters
/// and snapshot-lasso Run clauses. Provider internals and standalone simulation
/// work remain outside these intervals.
///
/// # Errors
/// Returns an error on manifest resolution or canonical output encoding failure.
pub fn observe(root: &Path, system: &str, id: &str) -> Result<Diagnostic, String> {
    let resolved = external_examples::resolve(root, system, id)?;
    let case = format!("{system}/{id}");
    let command = match resolved.command {
        CommandKind::Analyze => "analyze",
        CommandKind::Run => "run",
    };

    let mut phases = RefCell::new(Vec::new());
    let observe_phase = |event: AnalyzePhaseObservation| {
        let phase = match event.phase {
            AnalyzePhase::Intake => Phase::Intake,
            AnalyzePhase::Preparation => Phase::Preparation,
            AnalyzePhase::Evaluation => Phase::Evaluation,
            AnalyzePhase::Settlement => Phase::Settlement,
        };
        phases.borrow_mut().push(PhaseObservation {
            phase,
            elapsed_ns: event.elapsed.as_nanos(),
            may_overlap: false,
        });
    };
    let mut invocations = Vec::new();
    let mut admitted = false;
    let start = Instant::now();
    let result = match resolved.command {
        CommandKind::Analyze => command::with_analyze_execution_observing_phases(
            &resolved.request,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut Supported,
            Vec::new(),
            &ProviderOptions::default(),
            &filament_exact::Cancel::new(),
            &observe_phase,
            |execution| {
                admitted = true;
                execution.execute_observing_native_and_phases(
                    &mut |invocation| {
                        invocations.push(NativeInvocationReceipt {
                            request_index: crate::widen(invocation.request_index.get()),
                            backend: invocation.backend.to_string(),
                        });
                    },
                    &observe_phase,
                )
            },
        )
        .and_then(std::convert::identity),
        CommandKind::Run => command::run_observing_phases(
            &mut command::RunRequest::new(&resolved.request, &mut Supported),
            &observe_phase,
        ),
    };

    let (encoded, serialization_ns) = match &result {
        Ok(outcome) => {
            let encoding = Instant::now();
            let encoded = outcome.value.to_bytes();
            (encoded, encoding.elapsed().as_nanos())
        }
        Err(error) => {
            let document = error.outcome_document();
            let encoding = Instant::now();
            let encoded = fsl_command::outcome_format::outcome_document_bytes(&document);
            (encoded, encoding.elapsed().as_nanos())
        }
    };
    let request_wall_ns = start.elapsed().as_nanos();
    phases.get_mut().push(PhaseObservation {
        phase: Phase::Serialization,
        elapsed_ns: serialization_ns,
        may_overlap: false,
    });
    let encoded = encoded.map_err(|error| format!("encode {case} native outcome: {error}"))?;
    let native_outcome_json = String::from_utf8(encoded)
        .map_err(|error| format!("encode {case} outcome as UTF-8 JSON: {error}"))?;
    let (returned_exit, request_error, typed_outcome_category) = match &result {
        Ok(outcome) => (
            outcome.exit_code,
            None,
            outcome
                .outcome
                .as_ref()
                .map(|document| document.category().as_str().to_owned()),
        ),
        Err(error) => {
            let category = error.category();
            (
                category.exit_code(),
                Some(RequestError {
                    category: category.as_str().to_owned(),
                    typed_cause: format!("{:?}", error.cause),
                }),
                Some(category.as_str().to_owned()),
            )
        }
    };
    let returned_exit = i32::from(returned_exit);
    Ok(Diagnostic {
        case: case.clone(),
        command,
        outcome: Metric::Observed {
            value: Observation {
                case,
                command: command.to_owned(),
                measurement_scope: format!(
                    "{command}_phase_diagnostic_through_canonical_serialization"
                ),
                request_wall_ns,
                returned_exit,
                expected_manifest_exit: resolved.expected_exit,
                native_outcome_json_bytes: native_outcome_json.len(),
                native_outcome_json,
                request_error,
                typed_outcome_category,
                matches_manifest: returned_exit == resolved.expected_exit,
            },
        },
        phases: Metric::Observed {
            value: phases.into_inner(),
        },
        native_invocations: if matches!(resolved.command, CommandKind::Run) {
            Metric::NotApplicable {
                reason: "native Analyze invocation receipts apply only to Analyze".to_owned(),
            }
        } else if admitted {
            Metric::Observed { value: invocations }
        } else {
            Metric::Unavailable {
                reason: "the command refused before admitting an Analyze execution".to_owned(),
            }
        },
    })
}
