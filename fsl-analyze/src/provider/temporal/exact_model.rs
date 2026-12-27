// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked association between a bounded exact query and its native decoder.

use std::{collections::BTreeMap, num::NonZeroU64};

use filament_exact::{length_amount, Integer, Rational, Stop, Value};
use fsl_eval::smt::{
    encode_exact_model_candidate, ExactModelFailure, ExactModelFamily, ExactModelQuery,
    ExactModelUndefined, ExactModelValue,
};
use fsl_replay::{
    CheckItem, CounterexampleKind, ModelStep, SmtProofBasis, SubjectPackage,
    TemporalCounterexample, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use ix_trace_rs::implements;

use super::super::{parse_scalar_value, read_smt_model, ScalarSexp, SCALAR_MODEL_MAX_DIGITS};
use super::{
    model_symbol, temporal_answer, BoundSmtProofRequest, Contribution, CounterexampleAuthorization,
    CrossCheckRun, EvalContext, ProviderAnswer, ProviderRequest, ProviderTarget, RequestIndex,
    SmtQueryKind, SolverStatus, TemporalSmtAnswerRefusal, TemporalSmtFailure, TemporalSmtSelection,
};
use crate::analyze::BackendTool;
use crate::model_check::smt::certificate_model_subject;

/// One qualification-only exact temporal attempt made from the checked selection.
pub struct ExactTemporalModelInvocation<'a> {
    bound: BoundSmtProofRequest<'a>,
    basis: SmtProofBasis,
    query: ExactModelQuery<'a>,
}

/// A one-use bounded attempt authorized by the linked request owner.
pub struct ExactTemporalModelAttempt<'a> {
    invocation: ExactTemporalModelInvocation<'a>,
    index: RequestIndex,
    depth: u64,
    solver_attempts: Option<(NonZeroU64, Option<NonZeroU64>)>,
}

/// The checked linked host's observation of one solver invocation.
pub struct ExactTemporalSolverObservation<'a> {
    /// The actual submitted query role and bound.
    pub role: SmtQueryKind,
    /// The exact bytes supplied as process input.
    pub query: &'a [u8],
    /// The distinct solver invocation identity.
    pub attempt: NonZeroU64,
    /// The authenticated tool version, when the probe completed.
    pub tool: Option<&'a BackendTool>,
    /// The typed process response.
    pub status: SolverStatus,
    /// Whether the query child started.
    pub started: bool,
    /// A version check refused before the query process started.
    pub version_refused: bool,
    /// The bounded raw solver response.
    pub stdout: Option<&'a [u8]>,
}

/// One exact attempt's outcome, including any same-query cross-check.
pub struct ExactTemporalSolverResult<'a> {
    /// Result after the shared invocation stop and response framing checks.
    pub completion: SolverStatus,
    /// The primary query run, if there is a process record.
    pub primary: Option<ExactTemporalSolverObservation<'a>>,
    /// The independent optional solver invocation.
    pub alternate: Option<ExactTemporalSolverObservation<'a>>,
    /// The existing FR-290 cross-check projection.
    pub cross_check: CrossCheckRun,
    /// The supplied proof commands, including an explicitly empty container.
    pub proof: Option<&'a [u8]>,
}

impl<'a> ExactTemporalModelAttempt<'a> {
    pub(super) fn new(
        invocation: ExactTemporalModelInvocation<'a>,
        index: RequestIndex,
        depth: u64,
    ) -> Self {
        Self {
            invocation,
            index,
            depth,
            solver_attempts: None,
        }
    }

    /// The canonical solver input for this attempt.
    pub fn query(&self) -> &[u8] {
        self.invocation.query()
    }

    /// The bounded query role, including the original negotiated depth.
    pub fn role(&self) -> SmtQueryKind {
        SmtQueryKind::Unrolling { depth: self.depth }
    }

    /// The provider-local index of the originally selected item.
    pub fn request_index(&self) -> RequestIndex {
        self.index
    }

    /// Bind the identities reserved for this solver group before launch.
    /// Previously selected identities stay bound to this attempt.
    #[must_use]
    pub fn bind_solver_attempts(
        mut self,
        primary: NonZeroU64,
        alternate: Option<NonZeroU64>,
    ) -> Self {
        self.solver_attempts.get_or_insert((primary, alternate));
        self
    }

    /// Consume this authorization and admit only its originally selected
    /// item, solver bytes and role. A SAT candidate still requires FR-128.
    ///
    /// # Errors
    /// An observation did not answer the bound attempt or the typed result
    /// could not be attached to the linked request.
    #[implements("FR-315-AC-68", "FR-950-AC-6")]
    pub fn settle(
        self,
        request: &ProviderRequest<'_>,
        result: ExactTemporalSolverResult<'_>,
        output: &mut super::OutputAdmission,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        self.settle_with_late_stop(request, result, output, || None)
    }

    /// Settle this attempt and check the linked runner's shared stop before
    /// publication. A late stop uses the already-bound native request.
    ///
    /// # Errors
    /// The observation or its typed result could not attach to this request.
    #[implements("FR-315-AC-68", "FR-950-AC-6")]
    pub fn settle_with_late_stop(
        self,
        request: &ProviderRequest<'_>,
        result: ExactTemporalSolverResult<'_>,
        output: &mut super::OutputAdmission,
        late_stop: impl FnOnce() -> Option<SolverStatus>,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        use crate::model_check::smt::temporal_smt_outcome_evidence;
        use fsl_replay::{
            CrossCheckVerdict, ProofFormat, RefutedQuery, SmtProofCertificate, SmtProofOutcome,
        };
        let Some(ProviderTarget::Temporal(selected)) = request.targets().get(self.index.get())
        else {
            return Err(TemporalSmtAnswerRefusal::Association);
        };
        let same_query = |run: &ExactTemporalSolverObservation<'_>| {
            run.role == self.role() && run.query == self.query()
        };
        let valid_completed = |run: &ExactTemporalSolverObservation<'_>, tool: &str, status| {
            let tag = match status {
                SolverStatus::Sat => b"sat".as_slice(),
                SolverStatus::Unsat => b"unsat".as_slice(),
                _ => return false,
            };
            run.started
                && run.status == status
                && run.tool.is_some_and(|tool_row| tool_row.name() == tool)
                && run.stdout.and_then(|stdout| {
                    stdout
                        .split(|byte| *byte == b'\n')
                        .map(<[u8]>::trim_ascii)
                        .find(|line| {
                            !line.is_empty() && !line.starts_with(b";") && *line != b"success"
                        })
                }) == Some(tag)
        };
        if !selected.exact_model_qualification_enabled
            || !self
                .invocation
                .bound
                .belongs_to_provider_selection(&selected.selected.binding)
            || result.primary.as_ref().is_some_and(|run| !same_query(run))
            || result.primary.as_ref().is_some_and(|run| {
                Some(run.attempt) != self.solver_attempts.map(|(primary, _)| primary)
            })
            || result
                .alternate
                .as_ref()
                .is_some_and(|run| !same_query(run))
            || result.alternate.as_ref().is_some_and(|run| {
                Some(run.attempt) != self.solver_attempts.and_then(|(_, alternate)| alternate)
            })
            || matches!((&result.primary, &result.alternate), (Some(primary), Some(z3)) if primary.attempt == z3.attempt)
            || (result.proof.is_some() && result.completion != SolverStatus::Unsat)
        {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        if matches!(result.completion, SolverStatus::Sat | SolverStatus::Unsat)
            && !result
                .primary
                .as_ref()
                .is_some_and(|run| valid_completed(run, "cvc5", result.completion))
        {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        let caller = request.exec();
        let mut exec =
            EvalContext::route_root_with_owner(caller.bounds(), caller.builder().clone());
        let failure = |cause| request.temporal_smt_failure(self.index, cause);
        if let Err(stop) = caller.bounds().poll() {
            return failure(TemporalSmtFailure::Encoding(stop.into()));
        }
        let alternate = match result.alternate.as_ref() {
            None => None,
            Some(run)
                if !run.started
                    && (run.version_refused
                        || matches!(
                            run.status,
                            SolverStatus::MissingTool
                                | SolverStatus::StoppedAtInputLimit
                                | SolverStatus::StoppedAtOutputLimit
                        )) =>
            {
                None
            }
            Some(run) if valid_completed(run, "z3", SolverStatus::Unsat) => {
                Some(CrossCheckVerdict::Proved)
            }
            Some(run) if valid_completed(run, "z3", SolverStatus::Sat) => {
                Some(CrossCheckVerdict::Refuted)
            }
            Some(run) if matches!(run.status, SolverStatus::Sat | SolverStatus::Unsat) => {
                return Err(TemporalSmtAnswerRefusal::Association)
            }
            Some(_) => Some(CrossCheckVerdict::Inconclusive),
        };
        let cross_check_matches = match (&result.cross_check, alternate) {
            (CrossCheckRun::Absent { tool }, None) => tool == "z3",
            (CrossCheckRun::Ran(run), Some(verdict)) => run.tool == "z3" && run.verdict == verdict,
            _ => false,
        };
        if !cross_check_matches {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        let late_nonproof = |status,
                             exec: &mut EvalContext<'_>,
                             output: &mut super::OutputAdmission| {
            match temporal_smt_outcome_evidence(
                &self.invocation.bound,
                Err(status),
                vec![result.cross_check.clone()],
                selected.certificate_limits(),
                output,
                exec,
            ) {
                Ok(evidence) => temporal_answer(self.index, Contribution::ExactOutcome(evidence)),
                Err(cause) => failure(TemporalSmtFailure::Evidence(cause)),
            }
        };
        let mut completion = result.completion;
        let captured_proof = if completion == SolverStatus::Unsat {
            let stdout = result
                .primary
                .as_ref()
                .and_then(|run| run.stdout)
                .unwrap_or_default();
            match super::capture_exact_temporal_proof(stdout) {
                Ok(proof) if proof == result.proof => proof,
                Ok(_) => return Err(TemporalSmtAnswerRefusal::Association),
                Err(status) => {
                    completion = status;
                    None
                }
            }
        } else {
            None
        };
        if completion == SolverStatus::Sat {
            let raw = result
                .primary
                .as_ref()
                .and_then(|run| run.stdout)
                .unwrap_or_default();
            match self.invocation.counterexample(raw, &mut exec) {
                Ok(Some(candidate)) => {
                    if let Err(stop) = caller.bounds().poll() {
                        return failure(TemporalSmtFailure::Encoding(stop.into()));
                    }
                    if let Some(status) = late_stop() {
                        return late_nonproof(status, &mut exec, output);
                    }
                    return request.attach_temporal_smt_counterexample(
                        self.index,
                        &self.invocation.bound,
                        self.role(),
                        candidate,
                        result.cross_check.clone(),
                        CounterexampleAuthorization::ExactModel,
                    );
                }
                Ok(None) => {}
                Err(ExactTemporalModelFailure::DecodeStopped(stop)) => {
                    return failure(TemporalSmtFailure::Encoding(stop.into()))
                }
                Err(ExactTemporalModelFailure::Recovery(cause))
                    if matches!(*cause, ExactModelFailure::Model { .. }) => {}
                Err(ExactTemporalModelFailure::Recovery(cause)) => {
                    return failure(TemporalSmtFailure::ExactRecovery(cause))
                }
                Err(ExactTemporalModelFailure::Selection(cause)) => return failure(cause),
                Err(_) => completion = SolverStatus::MalformedResponse,
            }
        }
        let proof = (completion == SolverStatus::Unsat).then(|| SmtProofOutcome {
            basis: self.invocation.basis(),
            certificate: captured_proof.map(|proof| SmtProofCertificate::BoundedComplete {
                format: ProofFormat::Alethe,
                unrolling: RefutedQuery {
                    query: self.query().to_vec(),
                    proof: proof.to_vec(),
                },
            }),
        });
        let evidence = match temporal_smt_outcome_evidence(
            &self.invocation.bound,
            proof.as_ref().ok_or(completion),
            vec![result.cross_check.clone()],
            selected.certificate_limits(),
            output,
            &mut exec,
        ) {
            Ok(evidence) => evidence,
            Err(cause) => return failure(TemporalSmtFailure::Evidence(cause)),
        };
        if let Err(stop) = caller.bounds().poll() {
            return failure(TemporalSmtFailure::Encoding(stop.into()));
        }
        if let Some(status) = late_stop() {
            return late_nonproof(status, &mut exec, output);
        }
        temporal_answer(self.index, Contribution::ExactOutcome(evidence))
    }
}

pub(super) fn recovery_report(
    failure: ExactModelFailure,
    target: &TemporalSmtSelection<'_>,
    engine: &super::Engine,
    exec: &EvalContext<'_>,
    accounting: fsl_replay::outcome::accounting::ItemAccounting,
) -> Result<super::EngineReport, super::AnalyzeRefusal> {
    use crate::analyze::items::{kernel_stop_refusal, model_refusal};
    use crate::model_check::refusal::ModelCheckRefusal;
    use fsl_eval::model_subject::AtomStop;
    use fsl_eval::simulation::model::{LettersPreparationError, LettersRefusal};
    use fsl_eval::simulation::StateKeyError;
    use fsl_foundation::diagnostic::EncodingRefusal;
    let refusal = match failure {
        ExactModelFailure::Stopped(stop) => kernel_stop_refusal(stop),
        ExactModelFailure::StateKey(StateKeyError::NotAStop(stop)) => kernel_stop_refusal(stop.0),
        ExactModelFailure::StateKey(StateKeyError::Encoding(encoding))
        | ExactModelFailure::TransitionKey(encoding)
        | ExactModelFailure::Atom {
            cause: AtomStop::Encoding(encoding),
            ..
        } => match encoding {
            EncodingRefusal::Allocation { requested } => super::Refusal::Allocation {
                requested: u64::try_from(requested).unwrap_or(u64::MAX),
                location: None,
            },
            original => super::Refusal::Identity(original),
        },
        ExactModelFailure::Expansion(stop)
        | ExactModelFailure::Atom {
            cause: AtomStop::Unobservable(stop),
            ..
        } => kernel_stop_refusal(stop),
        ExactModelFailure::Atom {
            cause: AtomStop::Stopped(stop),
            ..
        }
        | ExactModelFailure::StateKey(StateKeyError::Stopped(stop))
        | ExactModelFailure::Letters(LettersPreparationError::Admission(
            LettersRefusal::Stopped(stop),
        ))
        | ExactModelFailure::Letters(LettersPreparationError::Policy(
            fsl_eval::automaton::PolicyStateError::Stopped(stop),
        )) => kernel_stop_refusal(stop),
        ExactModelFailure::Atom {
            cause: AtomStop::Refused(outcome),
            ..
        } => model_refusal(ModelCheckRefusal::AtomRefused(*outcome), exec),
        _ => {
            let record = super::replay_parity_record(
                target.selected.item.request_index,
                engine.id().clone(),
            );
            return Ok(super::account_report(
                super::admitted_owner_result(record, None),
                accounting,
            ));
        }
    };
    Ok(super::account_engine_report(
        super::EngineReport::Refused(refusal),
        accounting,
    ))
}

/// Why a selected exact attempt could not supply a model candidate.
#[derive(Debug)]
pub enum ExactTemporalModelFailure {
    /// Original subject, basis or encoding refusal from the temporal owner.
    Selection(TemporalSmtFailure),
    /// Solver output is unavailable, malformed, duplicated or improperly sorted.
    MalformedModel,
    /// Original native parse or storage stop.
    DecodeStopped(Stop),
    /// Original native recovery refusal or incomplete result.
    Recovery(Box<ExactModelFailure>),
    /// The attempt used different submitted bytes or a different request item.
    #[cfg(feature = "test-support")]
    AttemptAssociation,
    /// The original provider answer association or accounting refusal.
    #[cfg(feature = "test-support")]
    Answer(super::TemporalSmtAnswerRefusal),
}

impl TemporalSmtSelection<'_> {
    /// Prepare the model-only route for exact-family qualification. The attempt
    /// owns the checked request association and cannot settle a production proof.
    /// # Errors
    /// The provider lacks the host grant, the selection is outside the exact
    /// bounded fragment, or preparation refused or stopped under the original
    /// request.
    #[implements("FR-315-AC-68")]
    pub fn exact_model_qualification(
        &self,
        exec: &mut EvalContext<'_>,
    ) -> Result<ExactTemporalModelInvocation<'_>, ExactTemporalModelFailure> {
        let selection = ExactTemporalModelFailure::Selection;
        if !self.trusted_linked_smt_grant {
            return Err(selection(TemporalSmtFailure::ExactModelRegistration));
        }
        let bound = self
            .bind(exec)
            .map_err(|cause| selection(TemporalSmtFailure::Subject(cause)))?
            .ok_or_else(|| selection(TemporalSmtFailure::NoSubject))?;
        self.exact_model_invocation(bound, exec).map_err(selection)
    }

    pub(super) fn exact_model_invocation<'a>(
        &self,
        bound: BoundSmtProofRequest<'a>,
        exec: &mut EvalContext<'_>,
    ) -> Result<ExactTemporalModelInvocation<'a>, TemporalSmtFailure> {
        let basis = self.proof_basis();
        let SmtProofBasis::BoundedComplete { depth } = basis else {
            return Err(TemporalSmtFailure::Encoding(
                fsl_eval::smt::Refusal::ItemForm {
                    form: "an exact model item without the bounded-complete proof basis",
                }
                .into(),
            ));
        };
        let request = bound.certificate_request();
        let (SubjectPackage::Source { package, .. }, CheckItem::Clause { claim }) =
            (request.subject.package, request.item)
        else {
            return Err(TemporalSmtFailure::NoSubject);
        };
        let node = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.identity() == claim.node() && node.claim() == claim.origin())
            .ok_or(TemporalSmtFailure::NoSubject)?;
        if !event_position_selection(package, node, request.temporal_clock_selections) {
            return Err(TemporalSmtFailure::Encoding(
                fsl_eval::smt::Refusal::Profile.into(),
            ));
        }
        let subject = certificate_model_subject(&request.subject, exec)
            .map_err(TemporalSmtFailure::Subject)?;
        let query = encode_exact_model_candidate(
            &subject,
            node.clause(),
            depth,
            &request.smt_encoding,
            exec,
        )
        .map_err(TemporalSmtFailure::Encoding)?;
        Ok(ExactTemporalModelInvocation {
            bound,
            basis,
            query,
        })
    }
}

pub(super) fn eligible_legacy_refusal(refusal: &fsl_replay::SmtEncodingRefusal) -> bool {
    use fsl_eval::smt::Refusal;
    use fsl_replay::SmtEncodingRefusal::Refused;
    matches!(
        refusal,
        Refused(Refusal::FieldSort {
            sort: "a Rational" | "a Decimal",
            ..
        }) | Refused(Refusal::ExactScalar { .. })
            | Refused(Refusal::OutOfFragment {
                form: "rational arithmetic"
                    | "decimal arithmetic"
                    | "division"
                    | "exact field in a legacy SMT expression",
                ..
            })
    )
}

fn event_position_selection(
    package: &fsl_package::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> bool {
    let record = package.checker_record();
    let Some(facts) = record.temporal_clause_facts_of(node) else {
        return false;
    };
    let Some(region) = record
        .checked()
        .occurrences()
        .resolve(node.identity(), node.claim())
        .and_then(|location| record.region(location))
    else {
        return false;
    };
    let mut selected = selections
        .iter()
        .filter(|row| row.declaration_span == facts.span() && &row.source == region.source());
    let Some(row) = selected.next() else {
        return false;
    };
    selected.next().is_none()
        && row.trace.is_none()
        && exact_event_clock(&row.clock)
        && row.definition
            == fsl_package::temporal_clock_selection(
                row.source.clone(),
                row.declaration_span,
                row.clock.clone(),
            )
            .definition
}

fn exact_event_clock(clock: &filament_contract_model::ClockConfiguration) -> bool {
    matches!(
        clock,
        filament_contract_model::ClockConfiguration::EventPosition { .. }
    ) && fsl_package_base::clock_configuration_invalid_field(clock).is_none()
}

#[cfg(test)]
mod tests {
    use filament_contract_model::ClockConfiguration;
    use filament_semantic_value::selection::MAX_SELECTION_IDENTITY_BYTES;
    use ix_trace_rs::trace;

    use super::exact_event_clock;

    #[trace("FR-315-AC-67")]
    #[test]
    fn exact_model_clock_refuses_a_nonempty_oversized_authority() {
        let authority =
            |sequence_authority| ClockConfiguration::EventPosition { sequence_authority };
        assert!(exact_event_clock(&authority("order-events".into())));
        assert!(!exact_event_clock(&authority(
            "a".repeat(MAX_SELECTION_IDENTITY_BYTES + 1).into(),
        )));
    }
}

impl ExactTemporalModelInvocation<'_> {
    pub(super) fn uses_exact_family(&self, refusal: &fsl_replay::SmtEncodingRefusal) -> bool {
        let declined_order = match refusal {
            fsl_replay::SmtEncodingRefusal::Refused(fsl_eval::smt::Refusal::ExactScalar {
                family,
                ..
            }) => Some(*family),
            _ => None,
        };
        [ExactModelFamily::Rational, ExactModelFamily::Decimal]
            .into_iter()
            .filter(|family| declined_order.is_none_or(|kind| *family == kind))
            .any(|family| {
                self.query.first_exact_field(family).is_some()
                    || self.query.first_exact_predicate_node(family).is_some()
            })
    }

    /// Canonical bytes for this model-only solver attempt.
    pub fn query(&self) -> &[u8] {
        self.query.bytes()
    }

    /// The checked proof basis of the attempt, including its original bound.
    pub fn basis(&self) -> SmtProofBasis {
        self.basis
    }

    /// The exact checked item associated with the query and decoder.
    pub fn item(&self) -> CheckItem<'_> {
        self.bound.certificate_request().item
    }

    /// Decode only this invocation's exact layout. A candidate still needs
    /// ordinary native replay before a verdict can be recorded.
    /// # Errors
    /// Invalid model evidence, a caller stop, or a native refusal.
    pub fn counterexample(
        &self,
        raw: &[u8],
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Box<TemporalCounterexample>>, ExactTemporalModelFailure> {
        decode_candidate(&self.query, raw, exec)
    }

    /// Exercise the same decoder for a qualification query with an independent
    /// native verdict and no linked registration or settlement authority.
    #[cfg(feature = "test-support")]
    pub fn decode_qualification_model(
        query: &ExactModelQuery<'_>,
        raw: &[u8],
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Box<TemporalCounterexample>>, ExactTemporalModelFailure> {
        decode_candidate(query, raw, exec)
    }

    /// Attach this checked model attempt to its original provider item for
    /// qualification through ordinary counterexample replay. The invocation
    /// is consumed. The submitted bytes must match the invocation and the
    /// captured solver output must identify itself as SAT.
    /// # Errors
    /// The association differs, the solver model refused, or the ordinary
    /// answer owner could not admit the recovered candidate.
    #[cfg(feature = "test-support")]
    #[implements("FR-315-AC-68")]
    pub fn qualification_counterexample_answer(
        self,
        request: &super::ProviderRequest<'_>,
        index: super::RequestIndex,
        submitted: &[u8],
        captured: &[u8],
        cross_check: super::CrossCheckRun,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<super::ProviderAnswer>, ExactTemporalModelFailure> {
        use ExactTemporalModelFailure::{Answer, AttemptAssociation, MalformedModel};
        let Some(super::ProviderTarget::Temporal(selected)) = request.targets().get(index.get())
        else {
            return Err(AttemptAssociation);
        };
        if !self
            .bound
            .belongs_to_provider_selection(&selected.selected.binding)
            || self.query() != submitted
        {
            return Err(AttemptAssociation);
        }
        let SmtProofBasis::BoundedComplete { depth } = self.basis else {
            return Err(AttemptAssociation);
        };
        if std::str::from_utf8(captured)
            .ok()
            .and_then(|text| text.split_ascii_whitespace().next())
            != Some("sat")
        {
            return Err(MalformedModel);
        }
        self.counterexample(captured, exec)?
            .map(|candidate| {
                request
                    .attach_temporal_smt_counterexample(
                        index,
                        &self.bound,
                        super::SmtQueryKind::Unrolling { depth },
                        candidate,
                        cross_check,
                        super::CounterexampleAuthorization::ExactQualification,
                    )
                    .map_err(Answer)
            })
            .transpose()
    }
}

fn decode_candidate(
    query: &ExactModelQuery<'_>,
    raw: &[u8],
    exec: &mut EvalContext<'_>,
) -> Result<Option<Box<TemporalCounterexample>>, ExactTemporalModelFailure> {
    use ExactTemporalModelFailure::{DecodeStopped, MalformedModel, Recovery};
    let (entries, _tree) = read_smt_model(raw, exec)
        .map_err(DecodeStopped)?
        .map_err(|_| MalformedModel)?;
    let _rows = exec
        .builder()
        .reserve(length_amount(entries.len()).saturating_mul(128))
        .map_err(DecodeStopped)?;
    let mut model = BTreeMap::new();
    for entry in &entries {
        exec.bounds().poll().map_err(DecodeStopped)?;
        let (name, value) = model_constant(entry, exec)?.ok_or(MalformedModel)?;
        if model.insert(name, value).is_some() {
            return Err(MalformedModel);
        }
    }
    let Some(mut prefix) = query
        .recover(|name| model.get(model_symbol(name)), exec)
        .map_err(|cause| Recovery(Box::new(cause)))?
    else {
        return Ok(None);
    };
    let kind = match prefix.undefined.take() {
        Some(ExactModelUndefined::Atom {
            position,
            state,
            atom,
            cause,
        }) => CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
            site: UndefinedSite {
                position,
                state_key: state,
                locus: UndefinedLocus::Atom(atom),
                transition: None,
                time: None,
            },
            cause,
        }),
        Some(ExactModelUndefined::Contract {
            position,
            state,
            contract,
        }) => CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation::of_contract(
            position, state, contract,
        )),
        None => CounterexampleKind::Formula,
    };
    let mut steps = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut steps, prefix.steps.len(), exec).map_err(
        |cause| ExactTemporalModelFailure::Selection(TemporalSmtFailure::Subject(cause)),
    )?;
    steps.extend(prefix.steps.into_iter().map(|step| ModelStep {
        transition: step.transition,
        post_state: step.post_state,
        delay: None,
    }));
    Ok(Some(Box::new(TemporalCounterexample {
        initial_state: prefix.initial_state,
        prefix: steps,
        over_binding: Some(prefix.instance),
        fairness: Vec::new(),
        kind,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    })))
}

fn model_constant<'a>(
    entry: &ScalarSexp<'a>,
    exec: &EvalContext<'_>,
) -> Result<Option<(&'a str, ExactModelValue)>, ExactTemporalModelFailure> {
    use ExactTemporalModelFailure::DecodeStopped;
    let ScalarSexp::List(parts) = entry else {
        return Ok(None);
    };
    let [ScalarSexp::Atom("define-fun"), ScalarSexp::Atom(name), ScalarSexp::List(args), ScalarSexp::Atom(sort), value] =
        parts.as_slice()
    else {
        return Ok(None);
    };
    if !args.is_empty() {
        return Ok(None);
    }
    let value = match *sort {
        "Int" => {
            match parse_scalar_value(value, SCALAR_MODEL_MAX_DIGITS, exec).map_err(DecodeStopped)? {
                Ok(Value::Integer(value)) => Some(ExactModelValue::Int(value)),
                _ => None,
            }
        }
        "Bool" => match value {
            ScalarSexp::Atom("true") => Some(ExactModelValue::Bool(true)),
            ScalarSexp::Atom("false") => Some(ExactModelValue::Bool(false)),
            _ => None,
        },
        "Real" => real_value(value, exec)
            .map_err(DecodeStopped)?
            .map(ExactModelValue::Real),
        _ => None,
    };
    Ok(value.map(|value| (model_symbol(name), value)))
}

fn real_value(sexp: &ScalarSexp<'_>, exec: &EvalContext<'_>) -> Result<Option<Rational>, Stop> {
    let (sexp, negative) = read_sign(sexp);
    let (numerator, denominator) = match sexp {
        ScalarSexp::Atom(text) => {
            let Some((value, places)) = decimal_numeral(text, negative, exec)? else {
                return Ok(None);
            };
            (
                value,
                Integer::power_of_ten(length_amount(places), exec.bounds(), exec.builder())?,
            )
        }
        ScalarSexp::List(parts) => {
            let [ScalarSexp::Atom("/"), left, right] = parts.as_slice() else {
                return Ok(None);
            };
            let Some(numerator) = integral_real(left, negative, exec)? else {
                return Ok(None);
            };
            let Some(denominator) = integral_real(right, false, exec)? else {
                return Ok(None);
            };
            (numerator, denominator)
        }
    };
    if denominator.is_zero() {
        return Ok(None);
    }
    Rational::from_parts(&numerator, &denominator, exec.bounds(), exec.builder()).map(Some)
}

fn read_sign<'s, 'a>(sexp: &'s ScalarSexp<'a>) -> (&'s ScalarSexp<'a>, bool) {
    if let ScalarSexp::List(parts) = sexp {
        if let [ScalarSexp::Atom("-"), inner] = parts.as_slice() {
            return (inner, true);
        }
    }
    (sexp, false)
}

fn integral_real(
    sexp: &ScalarSexp<'_>,
    negative: bool,
    exec: &EvalContext<'_>,
) -> Result<Option<Integer>, Stop> {
    let (sexp, negated) = read_sign(sexp);
    let ScalarSexp::Atom(text) = sexp else {
        return Ok(None);
    };
    let integer = if let Some((integer, decimal)) = text.split_once('.') {
        if decimal.is_empty()
            || !decimal.bytes().all(|byte| byte == b'0')
            || text.len() > SCALAR_MODEL_MAX_DIGITS
        {
            return Ok(None);
        }
        integer
    } else {
        text
    };
    Ok(decimal_numeral(integer, negative ^ negated, exec)?.map(|(value, _)| value))
}

fn decimal_numeral(
    text: &str,
    negative: bool,
    exec: &EvalContext<'_>,
) -> Result<Option<(Integer, usize)>, Stop> {
    if text.len() > SCALAR_MODEL_MAX_DIGITS {
        return Ok(None);
    }
    let (whole, fraction) = match text.split_once('.') {
        Some((whole, fraction)) if !fraction.is_empty() => (whole, fraction),
        Some(_) => return Ok(None),
        None => (text, ""),
    };
    if whole.is_empty()
        || (whole.len() > 1 && whole.starts_with('0'))
        || !whole
            .bytes()
            .chain(fraction.bytes())
            .all(|byte| byte.is_ascii_digit())
    {
        return Ok(None);
    }
    let _spelling = exec
        .builder()
        .reserve(length_amount(text.len()).saturating_add(1))?;
    let significant_whole = whole.trim_start_matches('0');
    let significant_fraction = if significant_whole.is_empty() {
        fraction.trim_start_matches('0')
    } else {
        fraction
    };
    if significant_whole.is_empty() && significant_fraction.is_empty() {
        return Ok(Some((Integer::zero(), fraction.len())));
    }
    let sign = if negative { "-" } else { "" };
    let digits = format!("{sign}{significant_whole}{significant_fraction}");
    let numerator = Integer::parse_canonical(&digits, exec.bounds(), exec.builder())?;
    Ok(Some((numerator, fraction.len())))
}
