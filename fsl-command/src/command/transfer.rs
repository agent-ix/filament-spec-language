// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1030: the native-run refinement-transfer route.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use fsl_foundation::Code;
use fsl_replay::spine::CheckedUnit;
use fsl_replay::{CallerLimits, CertificationPolicy};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use serde_json::{json, Map};

use super::{
    check_sources, intake_with_bytes, wire, FileCounts, FormalSource, NativeResult, Result,
    RunCause, RunResult, Settle,
};

/// The request and its program source, admitted without compiling or
/// evaluating. Execution compiles the checked package before resolving names.
pub struct PreparedTransfer {
    pub(super) directory: PathBuf,
    pub(super) dependent_bytes: usize,
    pub(super) request: wire::Request,
    pub(super) source: FormalSource,
    pub(super) integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    /// The run's effective limits.
    pub(super) limits: Box<CallerLimits>,
}

pub(super) fn execute(prepared: PreparedTransfer, settle: &Settle<'_>) -> Result<RunResult> {
    let PreparedTransfer {
        directory,
        dependent_bytes,
        request,
        source,
        integer_division,
        limits,
    } = prepared;
    let limits = *limits;
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, settle.cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let wire::Request {
        models,
        program,
        libraries,
        extensions,
        clocks,
        refinement_transfer,
        require_certified,
        ..
    } = request;
    let certification_override = super::analyze::read_certification_override(require_certified)?;
    let Some(member) = refinement_transfer else {
        return Err(invalid("refinement_transfer", "missing transfer member"));
    };
    let files = member.observations.values().collect::<BTreeSet<_>>();
    let mut intake = intake_with_bytes(
        &directory,
        FileCounts {
            programs: libraries.len().saturating_add(1),
            models: models.len(),
            observations: files.len(),
            extensions: extensions.len(),
        },
        dependent_bytes,
    )?
    .with_cancel(settle.cancel);
    let mut observation_bytes = BTreeMap::new();
    for file in files {
        let bytes = intake.file(
            file,
            usize::try_from(limits.observation.document_bytes).unwrap_or(usize::MAX),
        )?;
        observation_bytes.insert(file.clone(), bytes);
    }
    let libraries = libraries
        .into_iter()
        .map(|library| wire::Library {
            identity: library.identity,
            refinement_internals: library.refinement_internals,
            integer_division: library.integer_division,
            source: library.source,
        })
        .collect::<Vec<_>>();
    let program = program.ok_or_else(|| invalid("program", "missing program source"))?;
    let compile = wire::CompileRequest {
        deadline_ms: None,
        models: Some(models),
        program: wire::CompileProgram {
            sources: vec![program.source],
            extraction: false,
        },
        refinement_internals: None,
        libraries: Some(libraries),
        extensions,
        clocks: Some(clocks),
        output: None,
        handoff: None,
        integer_division: None,
        call_site: None,
        check_mode: filament_semantic_value::checking::CheckMode::Linked,
    };
    let sources = [source];
    check_sources(
        &compile,
        None,
        &mut intake,
        &sources,
        false,
        limits.spine,
        integer_division,
        None,
        super::SourceClockSelections::Complete,
        |_, checked, _, _, packages, _libraries, _, _, _, _, _| {
            Transfer {
                ctx: &ctx,
                member: &member,
                checked: &checked,
                packages: &packages,
                settle,
                certification_override,
                limits,
                observation_bytes: &observation_bytes,
            }
            .run()
        },
    )
}

/// One transfer request over its compiled package.
struct Transfer<'a> {
    ctx: &'a fsl_eval::context::EvalContext<'a>,
    member: &'a wire::RefinementTransfer,
    checked: &'a CheckedUnit,
    packages: &'a ModelPackageInput,
    settle: &'a Settle<'a>,
    certification_override: Option<CertificationPolicy>,
    limits: CallerLimits,
    observation_bytes: &'a BTreeMap<String, Vec<u8>>,
}

impl Transfer<'_> {
    #[implements("FR-1030-AC-1", "FR-1030-AC-13", "FSpec-FR-820-AC-3")]
    #[ix_trace_rs::string_edge]
    fn run(&self) -> Result<RunResult> {
        let bounds = fsl_replay_spine::route::route_bounds(self.limits.value, self.settle.cancel);
        let context =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let result = fsl_analyze::transfer_adapter::execute_transfer_route(
            fsl_analyze::transfer_adapter::TransferRouteInput::new(
                self.checked,
                self.packages,
                &self.member.observations,
                self.observation_bytes,
                &self.member.abstract_subject.initial,
                &self.member.concrete.initial,
                &self.member.abstract_subject.model,
                &self.member.concrete.model,
                &self.member.refinement,
                &self.member.clauses,
                self.member
                    .premises
                    .as_ref()
                    .and_then(|premises| premises.refinement.as_ref()),
                self.member
                    .premises
                    .as_ref()
                    .map(|premises| &premises.claims),
                self.member.limits.max_work,
                &self.limits,
                self.settle.engines,
                CertificationPolicy::for_profile_selected(
                    self.certification_override,
                    self.checked
                        .package()
                        .checker_record()
                        .assurance_profile_selected(),
                ),
                self.settle.negotiate,
                self.settle.cancel,
            ),
        )
        .map_err(|failure| match failure {
            fsl_analyze::transfer_adapter::TransferRouteFailure::Subjects(failure) => match failure
            {
                fsl_analyze::transfer_adapter::TransferSubjectsFailure::Observation {
                    member,
                    reason,
                } => invalid(member, reason),
                fsl_analyze::transfer_adapter::TransferSubjectsFailure::Subject(refusal) => {
                    invalid(refusal.member().to_owned(), refusal.reason())
                }
                fsl_analyze::transfer_adapter::TransferSubjectsFailure::Universe(error) => {
                    RunCause::AnalyzeUniverse(error)
                }
            },
            fsl_analyze::transfer_adapter::TransferRouteFailure::Execution(failure) => {
                match failure {
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::Selection(refusal) => {
                        RunCause::TransferSelection {
                            stage: refusal.stage(),
                            member: refusal.member().to_owned(),
                            cause: refusal.cause(),
                            code: refusal.code(),
                            message: refusal.message().to_owned(),
                            details: refusal.details().clone(),
                        }
                    }
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::SuppliedPremise(
                        refusal,
                    ) => admission(
                        refusal.member().to_owned(),
                        refusal.code(),
                        refusal.cause(),
                        refusal.message(),
                    ),
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::AnalyzeDocument(
                        error,
                    ) => super::analyze::analyze_document_cause(error),
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::Settlement(refusal) => {
                        match refusal {
                            fsl_replay::planner::TransferSettlementRefusal::Stopped(stop) => {
                                super::ctx_stop(self.ctx, stop)
                            }
                            fsl_replay::planner::TransferSettlementRefusal::Model { side, index, source } => match source {
                                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => RunCause::TransferSelection {
                                    stage: "admit", member: format!("/refinement_transfer/{side}/initial/{index}"),
                                    cause: record.catalog.cause(), code: Code::from_code(record.catalog.code()).unwrap_or(Code::InvalidRuntimeInput),
                                    message: format!("snapshot admission refused: {}/{}", record.catalog.code(), record.catalog.cause()),
                                    details: Map::new(),
                                },
                                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => RunCause::TransferSelection {
                                    stage: "admit", member: format!("/refinement_transfer/{side}/initial/{index}"),
                                    cause: "established-invariant-broken", code: Code::RuntimeInvariant,
                                    message: format!("{}: {}", fault.stage(), fault.invariant()), details: Map::new(),
                                },
                                fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                                    RunCause::NativeStop(stop)
                                }
                            },
                            fsl_replay::planner::TransferSettlementRefusal::SelectedUniverse { side, source } => RunCause::TransferSelection {
                                stage: "admit", member: format!("/refinement_transfer/{side}/universes"),
                                code: Code::InvalidRuntimeInput,
                                cause: match &source {
                                    fsl_replay::UniverseSelectionRefusal::Unprovisioned { .. } => "invalid-request",
                                    fsl_replay::UniverseSelectionRefusal::Incomplete { .. } => "incomplete_population",
                                },
                                message: source.to_string(), details: Map::new(),
                            },
                            fsl_replay::planner::TransferSettlementRefusal::Binding(reason) => RunCause::TransferSelection {
                                stage: "admit", member: "/refinement_transfer".to_owned(),
                                cause: "established-invariant-broken", code: Code::RuntimeInvariant,
                                message: format!("checked transfer binding refused {reason}"), details: Map::new(),
                            },
                            fsl_replay::planner::TransferSettlementRefusal::Stopped(stop) => {
                                RunCause::NativeStop(stop)
                            }
                            fsl_replay::planner::TransferSettlementRefusal::Key(_) => RunCause::AnalyzeFault,
                            fsl_replay::planner::TransferSettlementRefusal::Subject(source) => RunCause::Output(source),
                            fsl_replay::planner::TransferSettlementRefusal::Universe(source) => {
                                let message = source.to_string();
                                let (population, declarations) = fsl_replay::AmbiguousUniversePopulation::into_parts(source);
                                RunCause::TransferSelection {
                                    stage: "admit", member: "/refinement_transfer".to_owned(),
                                    cause: "ambiguous-name", code: Code::AmbiguousDeclaration,
                                    message,
                                    details: serde_json::Map::from_iter([
                                        ("population".to_owned(), json!(population)),
                                        ("declarations".to_owned(), json!(declarations.iter().map(|declaration| {
                                            json!({"package": declaration.package, "node": declaration.node})
                                        }).collect::<Vec<_>>())),
                                    ]),
                                }
                            }
                            fsl_replay::planner::TransferSettlementRefusal::Stopped(stop) => {
                                super::ctx_stop(&context, stop)
                            }
                        }
                    }
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::Stopped(stop) => {
                        super::ctx_stop(&context, stop)
                    }
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::Fault => {
                        RunCause::AnalyzeFault
                    }
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::Stopped(stop) => {
                        RunCause::NativeStop(stop)
                    }
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::InvalidSelection(
                        reason,
                    ) => invalid("refinement_transfer", reason),
                }
            }
        })?;
        let transfers = result
            .transfers()
            .iter()
            .map(
                |transfer: &fsl_analyze::transfer_adapter::TransferClauseResult| {
                    Ok(wire::refinement_transfer_result::Transfer {
                        clause: transfer.clause().to_owned(),
                        result: wire::refinement_transfer_result::PlannerResultValue::new(
                            transfer.result(),
                        )
                        .map_err(|_| RunCause::AnalyzeFault)?,
                    })
                },
            )
            .collect::<Result<Vec<_>>>()?;
        let document = wire::RefinementTransferDocument {
            format: fsl_replay::spine::Label::new(),
            refinement_transfer: wire::RefinementTransferRecord {
                refinement: wire::refinement_transfer_result::RefinementFact {
                    name: result.refinement_name().to_owned(),
                    node: fsl_foundation::node_wire::node_key_to_text(
                        result.refinement_node(),
                        context.bounds(),
                        context.builder(),
                    )
                    .map_err(|stop| super::ctx_stop(&context, stop))?
                    .as_str()
                    .to_owned(),
                    step_for_step: result.step_for_step().clone(),
                },
                transfers,
            },
        };
        Ok(RunResult {
            exit_code: result.exit_code(),
            value: NativeResult::transfer_document(&document).map_err(RunCause::Output)?,
            outcome: None,
            requirements: None,
            sources: super::super::Sources::default(),
        })
    }
}

fn invalid(member: impl Into<String>, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.into(),
        reason: reason.into(),
    }
}

/// An `admit`-stage refusal at `member` with FR-272's or FR-106's `code`.
fn admission(member: String, code: &str, cause: &'static str, message: &str) -> RunCause {
    RunCause::TransferSelection {
        stage: "admit",
        member,
        cause,
        code: Code::from_code(code).unwrap_or(Code::InvalidRuntimeInput),
        message: message.to_owned(),
        details: Map::new(),
    }
}
