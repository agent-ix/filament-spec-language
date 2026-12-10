// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1030: the native-run refinement-transfer route.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use fsl_analyze::analyze::document::{DocumentSelection, SubjectSelection};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_foundation::Code;
use fsl_replay::spine::CheckedUnit;
use fsl_replay::{CallerLimits, CertificationPolicy};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{document_reference, DocumentProvision, DocumentRef};
use ix_trace_rs::implements;
use serde_json::Map;

use super::{
    check_sources, intake_with_bytes, package_name, wire, FileCounts, FormalSource, NativeResult,
    Result, RunCause, RunResult, Settle,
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
    )?;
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
    member: &'a wire::RefinementTransfer,
    checked: &'a CheckedUnit,
    packages: &'a ModelPackageInput,
    settle: &'a Settle<'a>,
    certification_override: Option<CertificationPolicy>,
    limits: CallerLimits,
    observation_bytes: &'a BTreeMap<String, Vec<u8>>,
}

/// One subject's selection and the snapshots it reads.
struct Subjects {
    documents: DocumentProvision,
    abstract_subject: SubjectSelection,
    concrete: SubjectSelection,
}

impl Transfer<'_> {
    #[ix_trace_rs::string_edge]
    fn run(&self) -> Result<RunResult> {
        let subjects = self.subjects()?;
        let limits = self.analyze_limits();
        let result: fsl_analyze::transfer_adapter::TransferExecutionResult =
            fsl_analyze::transfer_adapter::execute_transfer(
                fsl_analyze::transfer_adapter::TransferExecutionInput::new(
                    &self.checked,
                    self.packages,
                    &subjects.documents,
                    &subjects.abstract_subject,
                    &subjects.concrete,
                    &self.member.abstract_subject.model,
                    &self.member.concrete.model,
                    &self.member.concrete.initial,
                    &package_name(self.checked.source().identity()),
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
                    self.settle.engines,
                    limits,
                    super::analyze::certification_for_profile(
                        self.certification_override,
                        self.checked.package().graph().assurance_profile_selected(),
                    ),
                    self.settle.negotiate,
                    self.settle.cancel,
                ),
            )
            .map_err(
                |failure: fsl_analyze::transfer_adapter::TransferExecutionFailure| match failure {
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::Selection(refusal) => {
                        let refusal: &fsl_analyze::transfer_adapter::TransferSelectionRefusal =
                            &refusal;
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
                    ) => {
                        let refusal: &fsl_analyze::transfer_adapter::SuppliedPremiseRefusal =
                            &refusal;
                        admission(
                            refusal.member().to_owned(),
                            refusal.code(),
                            refusal.cause(),
                            refusal.message(),
                        )
                    }
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::AnalyzeDocument(
                        error,
                    ) => super::analyze::analyze_document_cause(error),
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::Fault => {
                        RunCause::AnalyzeFault
                    }
                    fsl_analyze::transfer_adapter::TransferExecutionFailure::InvalidSelection(
                        reason,
                    ) => invalid("refinement_transfer", reason),
                },
            )?;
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
                    node: result.refinement_node().clone(),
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

    /// The observations' provisioned documents and both subjects.
    fn subjects(&self) -> Result<Subjects> {
        let member = self.member;
        let mut documents = DocumentProvision::new();
        let mut refs = BTreeMap::new();
        let mut by_file = BTreeMap::<&String, DocumentRef>::new();
        for (key, file) in &member.observations {
            let reference = match by_file.get(file) {
                Some(reference) => reference.clone(),
                None => {
                    let bytes = self.observation_bytes.get(file).ok_or_else(|| {
                        invalid(
                            "/refinement_transfer/observations",
                            "missing observation bytes",
                        )
                    })?;
                    let reference = document_reference(bytes).ok_or_else(|| {
                        invalid(
                            format!("/refinement_transfer/observations/{key}"),
                            "the observation has no document identity",
                        )
                    })?;
                    if documents.insert(reference.clone(), bytes.clone()).is_some() {
                        return Err(invalid(
                            format!("/refinement_transfer/observations/{key}"),
                            "the observation identity is provisioned more than once",
                        ));
                    }
                    by_file.insert(file, reference.clone());
                    reference
                }
            };
            refs.insert(
                key.clone(),
                DocumentSelection {
                    authority: reference.authority,
                    identity: reference.identity,
                },
            );
        }
        let abstract_subject = fsl_analyze::transfer_adapter::transfer_subject(
            &member.abstract_subject.initial,
            &refs,
            "abstract",
        )
        .map_err(
            |refusal: fsl_analyze::transfer_adapter::TransferSubjectRefusal| {
                invalid(refusal.member().to_owned(), refusal.reason())
            },
        )?;
        let concrete = fsl_analyze::transfer_adapter::transfer_subject(
            &member.concrete.initial,
            &refs,
            "concrete",
        )
        .map_err(
            |refusal: fsl_analyze::transfer_adapter::TransferSubjectRefusal| {
                invalid(refusal.member().to_owned(), refusal.reason())
            },
        )?;
        for subject in [&abstract_subject, &concrete] {
            subject
                .check_universes(&documents)
                .map_err(RunCause::AnalyzeUniverse)?;
        }
        Ok(Subjects {
            documents,
            abstract_subject,
            concrete,
        })
    }

    /// The published analysis limits under the run's effective limits.
    #[implements("FR-255-AC-32")]
    fn analyze_limits(&self) -> AnalyzeLimits {
        AnalyzeLimits {
            observation: self.limits.observation,
            normalization: self.limits.spine.model,
            accounting: self.limits.accounting.0,
            emit: self
                .limits
                .spine
                .package
                .emit()
                .with_read(self.limits.spine.imports),
            read: self.limits.spine.imports,
            ..AnalyzeLimits::published(DeadlineSupply::Unbounded)
        }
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
