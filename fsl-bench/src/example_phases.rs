// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opt-in phase diagnostics for manifest-backed Analyze and Run requests.

use std::cell::RefCell;
use std::path::Path;
use std::time::Instant;

use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{
    self, AnalyzePhase, AnalyzePhaseObservation, AnalyzeRouteStage, CommandLimits, RunLimits,
};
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
    /// The reached stages of the shared Analyze item runner.
    pub route_receipts: Metric<Vec<RouteReceipt>>,
    /// Counts for the observed shared runner only.
    pub shared_runner_counts: Metric<SharedRunnerCounts>,
    /// Request-wide counts cannot be inferred from partial route receipts.
    pub request_route_totals: Metric<SharedRunnerCounts>,
    /// Phase names for which no interval could be attested.
    pub unavailable_phases: Vec<UnavailablePhase>,
}

/// One route stage, with stable machine-readable names.
#[derive(Debug, Serialize)]
pub struct RouteReceipt {
    request_index: u64,
    backend: Option<String>,
    stage: RouteStage,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RouteStage {
    Attempted,
    Admitted,
    NativeEntry,
    NativeReturned { refused: bool },
}

/// Counts bounded to the reached shared-runner events.
#[derive(Debug, Default, Serialize)]
pub struct SharedRunnerCounts {
    attempted: u64,
    admitted: u64,
    native_entries: u64,
    native_returns: u64,
    native_refusals: u64,
}

/// A phase outside the reached timing seams.
#[derive(Debug, Serialize)]
pub struct UnavailablePhase {
    phase: Phase,
    reason: &'static str,
}

/// Resolve and observe one example through its command's native path.
///
/// Missing intervals stay absent. Preparation covers command admission and
/// negotiation after intake. Evaluation covers native Analyze adapters and
/// snapshot-lasso Run clauses. Native compilation is timed separately when
/// the state-graph path compiles a provider or lowers its scalar actions.
/// Packed graph exploration is a recorded subinterval of Evaluation.
///
/// # Errors
/// Returns an error on manifest resolution or canonical output encoding failure.
pub fn observe(root: &Path, system: &str, id: &str) -> Result<Diagnostic, String> {
    let resolved = external_examples::resolve(root, system, id)?;
    let case = format!("{system}/{id}");
    let command = match resolved.command {
        CommandKind::Compile => {
            return Err(format!("{case}: phase observations do not cover compile requests"));
        }
        CommandKind::Analyze => "analyze",
        CommandKind::Run => "run",
        CommandKind::Monitor => {
            return Err(format!("{case}: phase observations do not cover monitor requests"));
        }
    };

    let mut phases = RefCell::new(Vec::new());
    let observe_phase = |event: AnalyzePhaseObservation| {
        let phase = match event.phase {
            AnalyzePhase::Intake => Phase::Intake,
            AnalyzePhase::Preparation => Phase::Preparation,
            AnalyzePhase::NativeCompilation => Phase::NativeCompilation,
            AnalyzePhase::Evaluation => Phase::Evaluation,
            AnalyzePhase::PackedStateGraph => Phase::PackedStateGraph,
            AnalyzePhase::ExactProductConstruction => Phase::ExactProductConstruction,
            AnalyzePhase::SparseRepeatedMatrix => Phase::SparseRepeatedMatrix,
            AnalyzePhase::ExactRationalSolve => Phase::ExactRationalSolve,
            AnalyzePhase::ExactEvidence => Phase::ExactEvidence,
            AnalyzePhase::ExactValidation => Phase::ExactValidation,
            AnalyzePhase::Settlement => Phase::Settlement,
            AnalyzePhase::IndependentChecking => Phase::IndependentChecking,
        };
        phases.borrow_mut().push(PhaseObservation {
            phase,
            elapsed_ns: event.elapsed.as_nanos(),
            may_overlap: matches!(resolved.command, CommandKind::Analyze)
                && matches!(
                    phase,
                    Phase::Evaluation
                        | Phase::PackedStateGraph
                        | Phase::ExactProductConstruction
                        | Phase::SparseRepeatedMatrix
                        | Phase::ExactRationalSolve
                        | Phase::ExactEvidence
                        | Phase::ExactValidation
                        | Phase::IndependentChecking
                ),
        });
    };
    let mut invocations = Vec::new();
    let mut routes = Vec::new();
    let mut counts = SharedRunnerCounts::default();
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
                execution.execute_observing_routes_and_phases(
                    &mut |receipt| {
                        let request_index = crate::widen(receipt.request_index.get());
                        let backend = receipt.backend.map(ToString::to_string);
                        let stage = match receipt.stage {
                            AnalyzeRouteStage::Attempted => {
                                counts.attempted += 1;
                                RouteStage::Attempted
                            }
                            AnalyzeRouteStage::Admitted => {
                                counts.admitted += 1;
                                RouteStage::Admitted
                            }
                            AnalyzeRouteStage::NativeEntry => {
                                counts.native_entries += 1;
                                if let Some(backend) = &backend {
                                    invocations.push(NativeInvocationReceipt {
                                        request_index,
                                        backend: backend.clone(),
                                    });
                                }
                                RouteStage::NativeEntry
                            }
                            AnalyzeRouteStage::NativeReturned { refused } => {
                                counts.native_returns += 1;
                                if refused {
                                    counts.native_refusals += 1;
                                }
                                RouteStage::NativeReturned { refused }
                            }
                        };
                        routes.push(RouteReceipt {
                            request_index,
                            backend,
                            stage,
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
        CommandKind::Compile | CommandKind::Monitor => {
            return Err(format!("{case}: phase observations require analyze or run"));
        }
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
    let phases = phases.into_inner();
    let unavailable_phases = missing_phases(&phases);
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
        phases: Metric::Observed { value: phases },
        native_invocations: shared_runner_metric(resolved.command, admitted, invocations),
        route_receipts: shared_runner_metric(resolved.command, admitted, routes),
        shared_runner_counts: shared_runner_metric(resolved.command, admitted, counts),
        request_route_totals: Metric::Unavailable {
            reason: "the observations do not cover early refusals, specialized routes, or provider tools".to_owned(),
        },
        unavailable_phases,
    })
}

fn shared_runner_metric<T>(command: CommandKind, admitted: bool, value: T) -> Metric<T> {
    if matches!(command, CommandKind::Run) {
        Metric::NotApplicable {
            reason: "shared Analyze item receipts apply only to Analyze".to_owned(),
        }
    } else if admitted {
        Metric::Observed { value }
    } else {
        Metric::Unavailable {
            reason: "the command refused before admitting an Analyze execution".to_owned(),
        }
    }
}

fn missing_phases(phases: &[PhaseObservation]) -> Vec<UnavailablePhase> {
    use Phase::*;
    [
        (Intake, "the observed intake boundary was not reached"),
        (
            Preparation,
            "the observed preparation boundary was not reached",
        ),
        (
            NativeCompilation,
            "the state-graph native compiler did not run",
        ),
        (
            PackedStateGraph,
            "packed state-graph exploration did not run",
        ),
        (
            Enumeration,
            "no engine enumeration interval is exposed here",
        ),
        (
            Evaluation,
            "no observed native adapter or lasso evaluation was reached",
        ),
        (
            IdentityOrder,
            "no independent identity/order interval is exposed here",
        ),
        (Merge, "no engine merge interval is exposed here"),
        (Property, "no separate property interval is exposed here"),
        (
            ParentRetention,
            "no separate parent retention interval is exposed here",
        ),
        (
            Transfer,
            "no provider or device transfer interval is exposed here",
        ),
        (
            Settlement,
            "the observed settlement boundary was not reached",
        ),
        (Serialization, "the canonical encoder did not run"),
        (
            IndependentChecking,
            "no observed model witness or certificate check was reached",
        ),
        (
            SparseRepeatedMatrix,
            "the exact bounded solver did not evaluate sparse transition rows",
        ),
    ]
    .into_iter()
    .filter(|(phase, _)| !phases.iter().any(|observed| observed.phase == *phase))
    .map(|(phase, reason)| UnavailablePhase { phase, reason })
    .collect()
}
