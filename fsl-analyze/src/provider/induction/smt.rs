// SPDX-License-Identifier: AGPL-3.0-or-later
//! The linked authored-induction handoff and closed FR-621 certificate.

use super::{Candidate, InductionSelection, InductionSelectionRefusal, ProviderRequest};
use crate::provider::{
    decode_parameter_model, model_definition, parse_scalar_value, read_smt_model, ModelShape,
    PackageBytes, ProviderAnswer, ProviderPluginInput, ProviderVerdict,
    ScalarQueryInconclusiveCause, ScalarSexp, ScalarSmtModelFailure, SCALAR_MODEL_MAX_DIGITS,
};
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine as _};
use filament_contract_model::CheckedNodeId;
use filament_exact::{length_amount, RoundingMode, Stop, StorageLease, Value, ValueType};
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::RequestIndex;
use fsl_foundation::{
    setting::Setting,
    stop_record::{StopNeeded, StopUnit},
};
use fsl_package_base::wire_id::{BoundedWireGraphError, WireGraph};
use fsl_replay::outcome::accounting::AccountingError;
use fsl_replay::value_check::ValueTarget;
use fsl_replay::{
    check_authored_induction_smt_proof, check_exact_authored_induction_smt_proof,
    AuthoredInductionSmtCertificate, CertificateCheckLimits, CertificateRejection, CrossCheckRun,
    CrossCheckVerdict, HandoffSupply, RefutedQuery, SmtEncodingLimits, SmtProofCheck, SolverStatus,
};
pub use fsl_replay::{InductionEncodingRefusal, InductionQueries, InductionQueryPart};
use fsl_replay_base::model_check::replay::vocabulary::{
    AuthoredInductionEquality, AuthoredInductionIdentities, AuthoredInductionSidecarRefusal,
    AuthoredInductionSidecars,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::num::NonZeroU64;

const FORMAT: &str = "authored-induction-smt/1";
const EXACT_FORMAT: &str = "authored-induction-smt/2";
const ENCODING: &str = "alethe";

/// A solver launch tied to one selected role, query and process attempt.
#[derive(Clone)]
pub struct InductionInvocation<'s, 'r> {
    selection: super::ScalarQuerySelection<'s, 'r>,
    queries: InductionQueries,
    part: InductionQueryPart,
    attempt: NonZeroU64,
}

impl InductionInvocation<'_, '_> {
    /// The exact canonical query bytes the process receives.
    pub fn query_bytes(&self) -> &[u8] {
        self.queries.bytes(self.part)
    }

    /// Whether these bytes request proof or diagnostic witness evidence.
    pub fn part(&self) -> InductionQueryPart {
        self.part
    }

    /// The nonzero process-attempt identity from the bounded runner.
    pub fn attempt(&self) -> NonZeroU64 {
        self.attempt
    }

    /// The selected item in provider-local request order.
    pub fn request_index(&self) -> RequestIndex {
        self.selection.request_index()
    }

    fn matches(&self, selection: &InductionSelection<'_, '_>, queries: &InductionQueries) -> bool {
        std::ptr::eq(self.selection.target(), selection.target())
            && self.request_index() == selection.request_index()
            && self.queries.has_same_binding(queries)
    }
}

/// The bounded linked process's same-run output; no verdict on the property
/// is part of this handoff.
pub trait InductionInvocationEvidence {
    /// The launch token sent to the process runner.
    fn invocation(&self) -> &InductionInvocation<'_, '_>;
    /// The process's typed status.
    fn status(&self) -> SolverStatus;
    /// The process's raw captured response.
    fn stdout(&self) -> Option<&[u8]>;
    /// The model captured by this invocation.
    fn model(&self) -> Option<&[u8]>;
    /// The Alethe proof captured by this invocation.
    fn proof(&self) -> Option<&[u8]>;
}

/// Why evidence could not supply an authored induction answer.
#[derive(Debug, thiserror::Error)]
pub enum InductionEvidenceRefusal {
    /// The request, query, role or attempt did not associate.
    #[error("induction evidence is for another item, query, role or attempt")]
    Association,
    /// The run did not supply the required normally ended response.
    #[error("induction invocation did not supply its required response")]
    Response,
    /// A dedicated witness search did not supply a bounded exact model.
    #[error("induction witness model refused: {0:?}")]
    Model(ScalarSmtModelFailure),
    /// The supplied evidence exceeds the route's storage or byte allowance.
    #[error("induction evidence exceeds the bounded response")]
    Size,
    /// Rebuilding queries or identities refused.
    #[error(transparent)]
    Encoding(#[from] InductionEncodingRefusal),
    /// The checker rejected one carried part.
    #[error("induction certificate rejected: {0:?}")]
    Rejected(CertificateRejection),
    /// Unknown, unchecked, or stopped evidence gave no proof.
    #[error("induction certificate not verified: {0:?}")]
    Unverified(SmtProofCheck),
    /// Canonical package or role identity was unavailable.
    #[error("induction scope identity unavailable")]
    Scope,
    /// The supplied certificate differs from the independently rebuilt scope.
    #[error("authored induction certificate scope differs at {0}")]
    ScopeMismatch(&'static str),
    /// The route's unchanged stop.
    #[error("induction evidence stopped: {0:?}")]
    Stopped(Stop),
    /// The same output owner refused retaining the proof.
    #[error("induction output admission refused: {0:?}")]
    OutputAdmission(OutputAdmissionFailure),
    /// The accounting owner refused the answer.
    #[error(transparent)]
    Accounting(#[from] AccountingError),
}

impl From<Stop> for InductionEvidenceRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

type Answer = Result<ProviderAnswer, InductionEvidenceRefusal>;

impl<'s, 'r> InductionSelection<'s, 'r> {
    /// Encode the original selection with the same execution and output owners.
    ///
    /// # Errors
    /// Returns a named unsupported shape or the original bounded stop.
    #[implements("FR-1064-AC-12")]
    pub fn encode(
        &self,
        limits: &SmtEncodingLimits,
        owner: &mut OutputAdmission,
        exec: &EvalContext<'_>,
    ) -> Result<InductionQueries, InductionEncodingRefusal> {
        fsl_replay::encode_induction_queries(self.target(), limits, owner, exec)
    }

    /// Bind one distinct process attempt to an exact query part.
    ///
    /// # Errors
    /// Refuses a query from another target.
    pub fn invocation(
        &self,
        queries: &InductionQueries,
        part: InductionQueryPart,
        attempt: NonZeroU64,
    ) -> Result<InductionInvocation<'s, 'r>, InductionEvidenceRefusal> {
        if !queries.is_for_target(self.target()) {
            return Err(InductionEvidenceRefusal::Association);
        }
        Ok(InductionInvocation {
            selection: self.value,
            queries: queries.clone(),
            part,
            attempt,
        })
    }

    /// Attach the existing FR-349 result only after the secondary attempts
    /// answer this item's exact canonical Base and Step selection.
    #[implements("FR-950-AC-6", "FSpec-FR-349-AC-2")]
    pub fn attach_cross_check(
        &self,
        queries: &InductionQueries,
        answer: &mut ProviderAnswer,
        primary_attempts: &[NonZeroU64],
        secondary: &[&dyn InductionInvocationEvidence],
        cross_check: CrossCheckRun,
    ) -> Result<(), InductionEvidenceRefusal> {
        if answer.cross_check.is_some()
            || !answer
                .induction
                .as_ref()
                .is_some_and(|evidence| std::sync::Arc::ptr_eq(&evidence.binding, self.binding))
            || !queries.is_for_target(self.target())
            || secondary.len() > 2
        {
            return Err(InductionEvidenceRefusal::Association);
        }
        let mut previous = None;
        for (part, run) in [InductionQueryPart::Base, InductionQueryPart::Step]
            .into_iter()
            .zip(secondary)
        {
            let invocation = run.invocation();
            let attempt = invocation.attempt();
            if invocation.part() != part
                || !invocation.matches(self, queries)
                || primary_attempts.contains(&attempt)
                || previous == Some(attempt)
            {
                return Err(InductionEvidenceRefusal::Association);
            }
            previous = Some(attempt);
        }
        let sat = secondary
            .iter()
            .position(|run| run.status() == SolverStatus::Sat);
        let exact = match &cross_check {
            CrossCheckRun::Absent { tool } => tool == "z3" && sat.is_none(),
            CrossCheckRun::Ran(run) if run.tool == "z3" => {
                let expected = match sat {
                    Some(0) if secondary.len() == 1 => CrossCheckVerdict::Refuted,
                    Some(1) if secondary.len() == 2 => CrossCheckVerdict::Inconclusive,
                    Some(_) => return Err(InductionEvidenceRefusal::Association),
                    None if secondary.len() == 2
                        && secondary
                            .iter()
                            .all(|run| run.status() == SolverStatus::Unsat) =>
                    {
                        CrossCheckVerdict::Proved
                    }
                    None if secondary.len() == 2 => CrossCheckVerdict::Inconclusive,
                    None => return Err(InductionEvidenceRefusal::Association),
                };
                run.verdict == expected
                    && secondary
                        .iter()
                        .all(|run| run.status() != SolverStatus::MissingTool)
            }
            CrossCheckRun::Ran(_) => false,
        };
        if !exact {
            return Err(InductionEvidenceRefusal::Association);
        }
        answer.cross_check = Some(cross_check);
        Ok(())
    }

    /// Authenticate and independently check both proof parts before assigning
    /// proof credit. A diagnostic witness search cannot supply either part.
    ///
    /// # Errors
    /// Preserves the checker rejection, original stop, or association refusal.
    #[implements("FR-621-AC-48", "FR-621-AC-51")]
    pub fn certified_answer(
        &self,
        queries: &InductionQueries,
        base: &dyn InductionInvocationEvidence,
        step: &dyn InductionInvocationEvidence,
        owner: &mut OutputAdmission,
        exec: &mut EvalContext<'_>,
    ) -> Answer {
        use InductionEvidenceRefusal as Refusal;
        if !base.invocation().matches(self, queries)
            || !step.invocation().matches(self, queries)
            || base.invocation().part() != InductionQueryPart::Base
            || step.invocation().part() != InductionQueryPart::Step
            || base.invocation().attempt() == step.invocation().attempt()
        {
            return Err(Refusal::Association);
        }
        exec.bounds().poll()?;
        let proof = |run: &dyn InductionInvocationEvidence| {
            if run.status() != SolverStatus::Unsat || run.stdout().is_none() {
                return Err(Refusal::Response);
            }
            Ok(())
        };
        proof(base)?;
        proof(step)?;
        let base_proof = base
            .proof()
            .filter(|proof| !proof.is_empty())
            .ok_or(Refusal::Response)?;
        let step_proof = step
            .proof()
            .filter(|proof| !proof.is_empty())
            .ok_or(Refusal::Response)?;
        let request = self.value.request;
        if request.descriptor().party() != fsl_route::ProviderParty::FirstParty
            || request.descriptor().origin() != fsl_route::ProviderOrigin::Linked
        {
            return Err(Refusal::Association);
        }
        let limits = request
            .induction_check
            .get(&self.request_index())
            .ok_or(Refusal::Association)?;
        let raw_bytes = [
            base.invocation().query_bytes().len(),
            step.invocation().query_bytes().len(),
            base_proof.len(),
            step_proof.len(),
        ]
        .into_iter()
        .map(length_amount)
        .try_fold(0u64, u64::checked_add)
        .ok_or(Refusal::Size)?;
        if raw_bytes > limits.max_certificate_bytes {
            return Err(certificate_byte_limit(
                limits.max_certificate_bytes,
                raw_bytes,
            ));
        }
        let held = exec.builder().reserve(raw_bytes)?;
        let certificate = AuthoredInductionSmtCertificate {
            base: RefutedQuery {
                query: base.invocation().query_bytes().to_vec(),
                proof: base_proof.to_vec(),
            },
            step: RefutedQuery {
                query: step.invocation().query_bytes().to_vec(),
                proof: step_proof.to_vec(),
            },
        };
        let sidecars = self.check_certificate(queries, &certificate, limits, exec)?;
        let scope = AuthoredInductionScope::new(
            self.target(),
            self.original_index(),
            request.package(),
            request
                .dependencies()
                .iter()
                .map(|dep| (dep.identity.as_str(), dep.package.as_slice())),
            request.graph,
            exec,
        )?;
        let identity = scope.certificate_identity(self.target())?;
        if !request.evidence_mode().is_checked() {
            exec.bounds().poll()?;
            return Ok(self.answer(Candidate::Validated)?);
        }
        let sidecar_bytes = sidecars
            .as_ref()
            .map_or(0, |sidecars| length_amount(std::mem::size_of_val(sidecars)));
        let allowance = raw_bytes
            .checked_mul(2)
            .and_then(|bytes| bytes.checked_add(sidecar_bytes))
            .ok_or(Refusal::Size)?;
        let wire_storage = exec.builder().reserve(allowance)?;
        let document = AuthoredInductionDocument::new(scope, sidecars, &certificate);
        drop(held);
        exec.bounds().poll()?;
        owner
            .admit_projected_nodes(1)
            .map_err(Refusal::OutputAdmission)?;
        Ok(
            self.answer(Candidate::Certified(Box::new(RetainedAuthoredInduction {
                document,
                identity,
                _storage: wire_storage,
            })))?,
        )
    }

    fn check_certificate(
        &self,
        queries: &InductionQueries,
        certificate: &AuthoredInductionSmtCertificate,
        limits: &CertificateCheckLimits,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<AuthoredInductionSidecars>, InductionEvidenceRefusal> {
        use InductionEvidenceRefusal as Refusal;
        let request = self.value.request;
        let target = self.target().induction().ok_or(Refusal::Scope)?;
        let occurrence = self.item().occurrence();
        match (target.domain(), queries.has_exact_coordinates()) {
            (ValueType::Integer, false) => {
                require_verified(check_authored_induction_smt_proof(
                    request.checked,
                    occurrence,
                    certificate,
                    limits,
                    exec,
                ))?;
                Ok(None)
            }
            (domain, true) if is_exact_domain(domain) => {
                let (package, supply) =
                    request.authored_induction_handoff().ok_or(Refusal::Scope)?;
                let sidecars = producer_sidecars_from_handoff(supply, exec.bounds())
                    .map_err(sidecar_refusal)?;
                require_verified(check_exact_authored_induction_smt_proof(
                    package,
                    occurrence,
                    certificate,
                    limits,
                    exec,
                ))?;
                Ok(Some(sidecars))
            }
            _ => Err(Refusal::Unverified(SmtProofCheck::Unencodable {
                part: fsl_replay::QueryPart::Base,
            })),
        }
    }

    /// Decode a dedicated search's model against its exact selected role. The
    /// resulting answer still needs native replay before it is a refutation.
    ///
    /// # Errors
    /// Rejects model shape, bounds, and association mismatches.
    #[implements("FR-1064-AC-13")]
    pub fn witness_answer(
        &self,
        queries: &InductionQueries,
        run: &dyn InductionInvocationEvidence,
        exec: &mut EvalContext<'_>,
    ) -> Answer {
        use InductionEvidenceRefusal as Refusal;
        let invocation = run.invocation();
        if !invocation.matches(self, queries) {
            return Err(Refusal::Association);
        }
        let parameters = match invocation.part() {
            InductionQueryPart::BaseWitness => self.obligation().base_parameters(),
            InductionQueryPart::StepWitness => self.obligation().step_parameters(),
            _ => return Err(Refusal::Association),
        };
        if run.status() != SolverStatus::Sat {
            return Err(Refusal::Response);
        }
        let bytes = run
            .model()
            .ok_or(Refusal::Model(ScalarSmtModelFailure::MissingModel))?;
        let (values, storage) = if queries.has_structural_bindings() {
            decode_structural_induction_values(queries, parameters.len(), bytes, exec)?
        } else if queries.has_exact_coordinates() {
            decode_induction_coordinates(queries, parameters.len(), bytes, exec)?
        } else {
            decode_parameter_model(parameters, bytes, ModelShape::ExactIntegers, exec)?
        }
        .map_err(Refusal::Model)?;
        let kept = exec
            .builder()
            .reserve(length_amount(parameters.len().saturating_mul(
                std::mem::size_of::<(filament_exact::NodeKey, filament_exact::Value)>(),
            )))?;
        Ok(self
            .refutation_answer(
                parameters
                    .iter()
                    .map(|parameter| parameter.node())
                    .zip(values)
                    .collect(),
            )?
            .with_storage(kept, Some(storage)))
    }

    /// Carry a typed solver stop or refusal through the existing terminal map.
    ///
    /// # Errors
    /// The item index must fit the accounting wire.
    pub fn solver_refusal_answer(
        &self,
        status: SolverStatus,
    ) -> Result<ProviderAnswer, AccountingError> {
        Ok(self.answer(Candidate::ProofRefused)?.with_plugin_input(
            ProviderPluginInput::ScalarSmtInconclusive(ScalarQueryInconclusiveCause::Solver(
                status,
            )),
        ))
    }

    /// Carry an exact kernel stop through the native induction route.
    ///
    /// # Errors
    /// The item index must fit the accounting wire.
    pub fn stopped_answer(&self, stop: Stop) -> Result<ProviderAnswer, AccountingError> {
        self.answer(Candidate::Stopped(stop))
    }

    /// Report an unsupported induction shape before dispatching a solver.
    ///
    /// # Errors
    /// The item index must fit the accounting wire.
    pub fn unsupported_answer(
        &self,
        refusal: &InductionEncodingRefusal,
    ) -> Result<ProviderAnswer, AccountingError> {
        use InductionEncodingRefusal as E;
        let reason = match refusal {
            E::Domain => "induction-domain",
            E::UserBound => "induction-user-bound",
            E::Role => "induction-role",
            E::Expression(role) => {
                return self.answer(Candidate::Unsupported {
                    reason: "induction-expression",
                    role: Some(role),
                })
            }
            E::Predecessor => "induction-predecessor",
            E::Size => "induction-size",
            E::Stopped(stop) => return self.stopped_answer(stop.clone()),
            E::OutputAdmission(_) => return self.inconclusive_answer(),
        };
        self.answer(Candidate::Unsupported { reason, role: None })
    }

    /// No dedicated search produced a replayable property violation.
    ///
    /// # Errors
    /// The item index must fit the accounting wire.
    pub fn inconclusive_answer(&self) -> Result<ProviderAnswer, AccountingError> {
        self.answer(Candidate::ProofRefused)
    }

    /// Account for bounded model or certificate refusal without proof credit.
    ///
    /// # Errors
    /// Output admission and accounting errors retain their original owner.
    #[implements("FR-621-AC-51")]
    pub fn evidence_refusal_answer(
        &self,
        error: InductionEvidenceRefusal,
        exec: &EvalContext<'_>,
    ) -> Answer {
        use fsl_replay::{IncompleteCause, InconclusiveCause, TerminalValue};
        use InductionEvidenceRefusal as Refusal;
        let value = match error {
            Refusal::Rejected(rejection) => {
                TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                    rule: rejection.rule,
                    at: fsl_replay::SharedCertificateLocus::try_new(
                        rejection.at,
                        exec.bounds(),
                        exec.builder(),
                    )
                    .map_err(|(_, stop)| Refusal::Stopped(stop))?,
                })
            }
            Refusal::Unverified(SmtProofCheck::Stopped(cause)) => TerminalValue::Incomplete(cause),
            Refusal::Unverified(SmtProofCheck::Unverifiable { .. }) => {
                TerminalValue::Incomplete(IncompleteCause::CertificateUnchecked)
            }
            Refusal::Stopped(stop) | Refusal::Encoding(InductionEncodingRefusal::Stopped(stop)) => {
                return Ok(self.stopped_answer(stop)?);
            }
            Refusal::Size => TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            Refusal::Model(cause) => {
                return Ok(self.answer(Candidate::ProofRefused)?.with_plugin_input(
                    ProviderPluginInput::ScalarSmtInconclusive(
                        ScalarQueryInconclusiveCause::Model(cause),
                    ),
                ))
            }
            Refusal::OutputAdmission(_)
            | Refusal::Accounting(_)
            | Refusal::Encoding(InductionEncodingRefusal::OutputAdmission(_)) => return Err(error),
            _ => return Ok(self.inconclusive_answer()?),
        };
        Ok(self
            .answer(Candidate::ProofRefused)?
            .with_plugin_input(ProviderPluginInput::Terminal {
                value: Box::new(value),
                diagnostic: None,
            }))
    }
}

type CoordinateModel = Result<(Vec<filament_exact::Value>, StorageLease), ScalarSmtModelFailure>;

fn decode_induction_coordinates(
    queries: &InductionQueries,
    arity: usize,
    bytes: &[u8],
    exec: &EvalContext<'_>,
) -> Result<CoordinateModel, Stop> {
    use filament_exact::Value;
    use ScalarSmtModelFailure as Refusal;

    let (entries, _tree) = match read_smt_model(bytes, exec)? {
        Ok(model) => model,
        Err(error) => return Ok(Err(error)),
    };
    let storage = exec.builder().reserve(length_amount(
        arity
            .saturating_mul(std::mem::size_of::<Option<Value>>())
            .saturating_add(arity.saturating_mul(std::mem::size_of::<Value>())),
    ))?;
    let mut assignments = Vec::with_capacity(arity);
    assignments.resize_with(arity, || None);
    for entry in &entries {
        exec.bounds().poll()?;
        let Some((name, sort, sexp)) = model_definition(entry) else {
            return Ok(Err(Refusal::NonIntegralValue));
        };
        let Some(index) = name
            .strip_prefix('p')
            .and_then(|position| position.parse::<usize>().ok())
        else {
            return Ok(Err(Refusal::UnknownParameter));
        };
        let Some(slot) = assignments
            .get_mut(index)
            .filter(|_| name == format!("p{index}"))
        else {
            return Ok(Err(Refusal::UnknownParameter));
        };
        if sort.is_some_and(|sort| sort != "Int") {
            return Ok(Err(Refusal::WrongSort));
        }
        if slot.is_some() {
            return Ok(Err(Refusal::DuplicateParameter));
        }
        let coordinate = match parse_scalar_value(sexp, SCALAR_MODEL_MAX_DIGITS, exec)? {
            Ok(Value::Integer(coordinate)) => coordinate,
            Ok(_) => return Ok(Err(Refusal::WrongSort)),
            Err(error) => return Ok(Err(error)),
        };
        let Some(value) = queries.decode_exact_coordinate(&coordinate, exec)? else {
            return Ok(Err(Refusal::OutOfDomain));
        };
        *slot = Some(value);
    }
    let Some(values) = assignments.into_iter().collect::<Option<Vec<_>>>() else {
        return Ok(Err(Refusal::MissingParameter));
    };
    Ok(Ok((values, storage)))
}

enum StructuralModelScalar {
    Boolean(bool),
    Integer(filament_exact::Integer),
    Real(filament_exact::Rational),
}

fn decode_structural_induction_values(
    queries: &InductionQueries,
    arity: usize,
    bytes: &[u8],
    exec: &EvalContext<'_>,
) -> Result<Result<(Vec<Value>, StorageLease), ScalarSmtModelFailure>, Stop> {
    let (entries, model_storage) = match read_smt_model(bytes, exec)? {
        Ok(model) => model,
        Err(failure) => return Ok(Err(failure)),
    };
    let mut expected = std::collections::BTreeMap::new();
    for parameter in 0..arity {
        let Some(leaves) = queries.structural_leaves(parameter) else {
            return Ok(Err(ScalarSmtModelFailure::MissingParameter));
        };
        for leaf in leaves {
            if expected
                .insert(leaf.symbol().to_owned(), leaf.sort())
                .is_some()
            {
                return Ok(Err(ScalarSmtModelFailure::DuplicateParameter));
            }
        }
    }
    let mut values = std::collections::BTreeMap::new();
    for entry in &entries {
        exec.bounds().poll()?;
        let Some((name, sort, sexp)) = model_definition(entry) else {
            return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
        };
        let Some(expected_sort) = expected.get(name) else {
            return Ok(Err(ScalarSmtModelFailure::UnknownParameter));
        };
        let expected_name = match expected_sort {
            fsl_eval::smt::InductionValueSort::Boolean => "Bool",
            fsl_eval::smt::InductionValueSort::Integer => "Int",
            fsl_eval::smt::InductionValueSort::Real => "Real",
        };
        if sort.is_some_and(|sort| sort != expected_name) {
            return Ok(Err(ScalarSmtModelFailure::WrongSort));
        }
        let scalar = match expected_sort {
            fsl_eval::smt::InductionValueSort::Boolean => {
                let parsed = match parse_scalar_value(sexp, SCALAR_MODEL_MAX_DIGITS, exec)? {
                    Ok(Value::Boolean(value)) => value,
                    Ok(_) => return Ok(Err(ScalarSmtModelFailure::WrongSort)),
                    Err(failure) => return Ok(Err(failure)),
                };
                StructuralModelScalar::Boolean(parsed)
            }
            fsl_eval::smt::InductionValueSort::Integer => {
                let parsed = match parse_scalar_value(sexp, SCALAR_MODEL_MAX_DIGITS, exec)? {
                    Ok(Value::Integer(value)) => value,
                    Ok(_) => return Ok(Err(ScalarSmtModelFailure::WrongSort)),
                    Err(failure) => return Ok(Err(failure)),
                };
                StructuralModelScalar::Integer(parsed)
            }
            fsl_eval::smt::InductionValueSort::Real => {
                let Some(value) = parse_model_rational(sexp, exec)? else {
                    return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
                };
                StructuralModelScalar::Real(value)
            }
        };
        if values.insert(name.to_owned(), scalar).is_some() {
            return Ok(Err(ScalarSmtModelFailure::DuplicateParameter));
        }
    }
    if expected.keys().any(|symbol| !values.contains_key(symbol)) {
        return Ok(Err(ScalarSmtModelFailure::MissingParameter));
    }
    let mut assignments = Vec::with_capacity(arity);
    for parameter in 0..arity {
        let lookup = |symbol: &str| match values.get(symbol) {
            Some(StructuralModelScalar::Boolean(value)) => {
                Some(fsl_eval::smt::InductionValueModel::Boolean(value))
            }
            Some(StructuralModelScalar::Integer(value)) => {
                Some(fsl_eval::smt::InductionValueModel::Integer(value))
            }
            Some(StructuralModelScalar::Real(value)) => {
                Some(fsl_eval::smt::InductionValueModel::Real(value))
            }
            None => None,
        };
        let Some(value) =
            queries.decode_structural_value(parameter, &lookup, exec.bounds(), exec.builder())?
        else {
            return Ok(Err(ScalarSmtModelFailure::OutOfDomain));
        };
        assignments.push(value);
    }
    let retained = exec.builder().reserve(length_amount(
        values
            .keys()
            .map(String::len)
            .sum::<usize>()
            .saturating_add(
                values
                    .len()
                    .saturating_mul(std::mem::size_of::<StructuralModelScalar>()),
            ),
    ))?;
    drop(model_storage);
    Ok(Ok((assignments, retained)))
}

fn parse_model_rational(
    expression: &ScalarSexp<'_>,
    exec: &EvalContext<'_>,
) -> Result<Option<filament_exact::Rational>, Stop> {
    let integer = |expression: &ScalarSexp<'_>| -> Result<Option<filament_exact::Integer>, Stop> {
        match parse_scalar_value(expression, SCALAR_MODEL_MAX_DIGITS, exec)? {
            Ok(Value::Integer(value)) => Ok(Some(value)),
            Ok(_) => Ok(None),
            Err(_) => Ok(None),
        }
    };
    let (numerator, denominator) = match expression {
        ScalarSexp::List(parts)
            if matches!(parts.first(), Some(ScalarSexp::Atom("/"))) && parts.len() == 3 =>
        {
            let (Some(numerator), Some(denominator)) = (integer(&parts[1])?, integer(&parts[2])?)
            else {
                return Ok(None);
            };
            (numerator, denominator)
        }
        ScalarSexp::List(parts)
            if matches!(parts.first(), Some(ScalarSexp::Atom("to_real"))) && parts.len() == 2 =>
        {
            let Some(integer) = integer(&parts[1])? else {
                return Ok(None);
            };
            (integer, filament_exact::Integer::one())
        }
        other => {
            let Some(integer) = integer(other)? else {
                return Ok(None);
            };
            (integer, filament_exact::Integer::one())
        }
    };
    if denominator.is_zero() {
        return Ok(None);
    }
    filament_exact::Rational::from_parts(&numerator, &denominator, exec.bounds(), exec.builder())
        .map(Some)
}

impl ProviderRequest<'_> {
    /// Account for a selected item whose checked induction association refused.
    ///
    /// # Errors
    /// The item index must fit the accounting wire.
    pub fn induction_selection_refusal_answer(
        &self,
        index: RequestIndex,
        refusal: &InductionSelectionRefusal,
    ) -> Result<ProviderAnswer, AccountingError> {
        let answer = ProviderAnswer::new(
            index,
            filament_checked::model::capability::Capability::ValueValidity,
            ProviderVerdict::Unknown,
        )?;
        Ok(answer.with_plugin_input(ProviderPluginInput::InductionSelectionRefused(*refusal)))
    }
}

// The bounded result reader and the linked route use the same check budget.
#[doc(hidden)]
pub fn induction_check_limits(bounds: &crate::analyze::EngineBounds) -> CertificateCheckLimits {
    let defaults = CertificateCheckLimits::default();
    CertificateCheckLimits {
        max_certificate_bytes: bounds
            .get(Setting::CertificateCheckMaxCertificateBytes)
            .unwrap_or(defaults.max_certificate_bytes),
        max_certificate_edges: bounds
            .get(Setting::CertificateCheckMaxCertificateEdges)
            .unwrap_or(defaults.max_certificate_edges),
        ..defaults
    }
}

fn certificate_byte_limit(bound: u64, bytes: u64) -> InductionEvidenceRefusal {
    InductionEvidenceRefusal::Unverified(SmtProofCheck::Stopped(
        fsl_replay::IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::CertificateMaxBytes.stop_record(
                bound,
                Some(StopNeeded {
                    amount: filament_exact::Needed::Exact(bytes),
                    unit: StopUnit::Count,
                }),
            )),
        },
    ))
}

fn is_exact_domain(domain: &ValueType) -> bool {
    match domain {
        ValueType::Rational(_) => true,
        ValueType::Decimal(decimal) => decimal.rounding() == RoundingMode::Exact,
        _ => false,
    }
}

fn require_verified(
    result: Result<SmtProofCheck, CertificateRejection>,
) -> Result<(), InductionEvidenceRefusal> {
    match result.map_err(InductionEvidenceRefusal::Rejected)? {
        SmtProofCheck::Verified => Ok(()),
        SmtProofCheck::Kernel(stop) => Err(InductionEvidenceRefusal::Stopped(stop)),
        other => Err(InductionEvidenceRefusal::Unverified(other)),
    }
}

fn sidecar_refusal(refusal: AuthoredInductionSidecarRefusal) -> InductionEvidenceRefusal {
    use AuthoredInductionSidecarRefusal::*;
    match refusal {
        MissingIdentities | IdentitiesMismatch => {
            InductionEvidenceRefusal::ScopeMismatch("identities")
        }
        MissingEquality | EqualityMismatch => InductionEvidenceRefusal::ScopeMismatch("equality"),
        Stopped(stop) => InductionEvidenceRefusal::Stopped(stop),
    }
}

#[implements("FR-621-AC-51")]
fn producer_sidecars_from_handoff(
    supply: HandoffSupply<'_>,
    bounds: &filament_exact::Bounds,
) -> Result<AuthoredInductionSidecars, AuthoredInductionSidecarRefusal> {
    use AuthoredInductionSidecarRefusal::*;

    bounds.poll().map_err(Stopped)?;
    if supply.identities.is_empty() {
        return Err(MissingIdentities);
    }
    let equality = supply
        .equality
        .filter(|bytes| !bytes.is_empty())
        .ok_or(MissingEquality)?;

    fn digest(
        bytes: &[u8],
        bounds: &filament_exact::Bounds,
    ) -> Result<[u8; 32], AuthoredInductionSidecarRefusal> {
        use AuthoredInductionSidecarRefusal::Stopped;

        let mut digest = Sha256::new();
        for chunk in bytes.chunks(64 * 1024) {
            bounds.poll().map_err(Stopped)?;
            digest.update(chunk);
        }
        bounds.poll().map_err(Stopped)?;
        Ok(digest.finalize().into())
    }

    Ok(AuthoredInductionSidecars::from_sha256(
        digest(supply.identities, bounds)?,
        digest(equality, bounds)?,
    ))
}

// The attribute default handles omission. A present field must be a typed
// identity, even on the legacy format where its presence is later refused.
fn present_sidecar<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct InputIdentity {
    name: String,
    sha256: String,
}

fn input_identity(name: &str, bytes: &[u8], ctx: &EvalContext<'_>) -> Result<InputIdentity, Stop> {
    let mut digest = Sha256::new();
    for chunk in bytes.chunks(64 * 1024) {
        ctx.bounds().poll()?;
        digest.update(chunk);
    }
    Ok(InputIdentity {
        name: name.to_owned(),
        sha256: format!("{:x}", digest.finalize()),
    })
}

/// The original checked scope of a persisted authored certificate.
#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuthoredInductionScope {
    input: InputIdentity,
    dependencies: Vec<InputIdentity>,
    request_index: u64,
    induction: CheckedNodeId,
    claim: CheckedNodeId,
    property: CheckedNodeId,
    base: CheckedNodeId,
    step: CheckedNodeId,
    order: CheckedNodeId,
    role: String,
    ordinal: u32,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present_sidecar"
    )]
    identities: Option<AuthoredInductionIdentities>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present_sidecar"
    )]
    equality: Option<AuthoredInductionEquality>,
}

impl AuthoredInductionScope {
    /// Bind the source route's retained emission and original dependency closure.
    ///
    /// # Errors
    /// The original checked roles and every linked package must be available.
    pub fn from_source(
        target: &ValueTarget<'_>,
        index: RequestIndex,
        package: &fsl_package::CheckedPackage,
        emission: &fsl_package::Emission,
        emit: fsl_package_base::EmitLimits,
        graph: &WireGraph,
        exec: &EvalContext<'_>,
    ) -> Result<Self, InductionEvidenceRefusal> {
        let dependencies = crate::analyze::dependency_packages(package, emit)
            .ok_or(InductionEvidenceRefusal::Scope)?;
        Self::new(
            target,
            index,
            PackageBytes::of(emission.package()),
            dependencies
                .iter()
                .map(|dep| (dep.identity.as_str(), dep.package.as_slice())),
            graph,
            exec,
        )
    }

    /// Rebuild the exact checked input and occurrence binding under the caller.
    ///
    /// # Errors
    /// The original scope must be available and its projections admitted.
    fn new<'p>(
        target: &ValueTarget<'_>,
        index: RequestIndex,
        input: PackageBytes<'_>,
        dependencies: impl IntoIterator<Item = (&'p str, &'p [u8])>,
        graph: &WireGraph,
        exec: &EvalContext<'_>,
    ) -> Result<Self, InductionEvidenceRefusal> {
        Self::from_input(
            target,
            index,
            input.name(),
            input.bytes(),
            dependencies,
            graph,
            exec,
        )
    }

    /// Rebuild scope from a strict reader's retained input and dependencies.
    ///
    /// # Errors
    /// The original scope must be available and its projections admitted.
    pub fn from_input<'p>(
        target: &ValueTarget<'_>,
        index: RequestIndex,
        name: &str,
        bytes: &[u8],
        dependencies: impl IntoIterator<Item = (&'p str, &'p [u8])>,
        graph: &WireGraph,
        exec: &EvalContext<'_>,
    ) -> Result<Self, InductionEvidenceRefusal> {
        use InductionEvidenceRefusal as Refusal;
        let i = target.induction().ok_or(Refusal::Scope)?;
        let key = |key| {
            exec.bounds().poll()?;
            graph
                .wire_id_bounded(key, exec.builder())
                .map_err(|error| match error {
                    BoundedWireGraphError::Stop(stop) => Refusal::Stopped(stop),
                    BoundedWireGraphError::Graph(_) => Refusal::Scope,
                })
        };
        let mut dependencies = dependencies
            .into_iter()
            .map(|(name, bytes)| input_identity(name, bytes, exec))
            .collect::<Result<Vec<_>, _>>()?;
        dependencies.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        if dependencies
            .windows(2)
            .any(|pair| pair[0].name == pair[1].name)
        {
            return Err(Refusal::Scope);
        }
        Ok(Self {
            input: input_identity(name, bytes, exec)?,
            dependencies,
            request_index: u64::try_from(index.get()).map_err(|_| Refusal::Scope)?,
            induction: key(i.identity())?,
            claim: key(target.claim().node())?,
            property: key(i.property())?,
            base: key(i.base())?,
            step: key(i.step())?,
            order: key(i.order())?,
            role: target.claim().origin().role().as_str().to_owned(),
            ordinal: u32::try_from(target.claim().origin().ordinal())
                .map_err(|_| Refusal::Scope)?,
            identities: None,
            equality: None,
        })
    }

    /// The outer FR-621 identity uses the original structural occurrence.
    ///
    /// # Errors
    /// A claim that cannot form a structural certificate identity is refused.
    pub fn certificate_identity(
        &self,
        target: &ValueTarget<'_>,
    ) -> Result<serde_json::Value, InductionEvidenceRefusal> {
        fsl_replay::certificate_identity_wire(target.claim(), &self.input.name)
            .map_err(|_| InductionEvidenceRefusal::Scope)
    }

    fn differing_member(&self, other: &Self) -> Option<&'static str> {
        [
            (self.input == other.input, "input"),
            (self.dependencies == other.dependencies, "dependencies"),
            (self.request_index == other.request_index, "request_index"),
            (self.induction == other.induction, "induction"),
            (self.claim == other.claim, "claim"),
            (self.property == other.property, "property"),
            (self.base == other.base, "base"),
            (self.step == other.step, "step"),
            (self.order == other.order, "order"),
            (self.role == other.role, "role"),
            (self.ordinal == other.ordinal, "ordinal"),
        ]
        .into_iter()
        .find_map(|(equal, member)| (!equal).then_some(member))
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EncodedPart {
    query: String,
    proof: String,
}

impl EncodedPart {
    fn new(part: &RefutedQuery) -> Self {
        Self {
            query: URL_SAFE_NO_PAD.encode(&part.query),
            proof: URL_SAFE_NO_PAD.encode(&part.proof),
        }
    }

    fn read(&self) -> Result<RefutedQuery, InductionEvidenceRefusal> {
        let decode = |text: &str| {
            URL_SAFE_NO_PAD
                .decode(text)
                .map_err(|_| InductionEvidenceRefusal::Response)
        };
        Ok(RefutedQuery {
            query: decode(&self.query)?,
            proof: decode(&self.proof)?,
        })
    }
}

/// The closed nested certificate written in the existing analyze outcome item.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuthoredInductionDocument {
    format: String,
    encoding: String,
    scope: AuthoredInductionScope,
    base: EncodedPart,
    step: EncodedPart,
}

impl AuthoredInductionDocument {
    fn new(
        mut scope: AuthoredInductionScope,
        sidecars: Option<AuthoredInductionSidecars>,
        certificate: &AuthoredInductionSmtCertificate,
    ) -> Self {
        let format = if let Some(sidecars) = sidecars {
            scope.identities = Some(sidecars.identities);
            scope.equality = Some(sidecars.equality);
            EXACT_FORMAT
        } else {
            FORMAT
        };
        Self {
            format: format.to_owned(),
            encoding: ENCODING.to_owned(),
            scope,
            base: EncodedPart::new(&certificate.base),
            step: EncodedPart::new(&certificate.step),
        }
    }

    /// Whether the document names the exact authored numeric certificate format.
    pub fn is_exact(&self) -> bool {
        self.format == EXACT_FORMAT
    }

    /// Whether the document names the authored mathematical integer certificate format.
    pub fn is_legacy(&self) -> bool {
        self.format == FORMAT
    }

    /// Independently check the persisted parts against freshly selected input.
    ///
    /// # Errors
    /// Refuses any unbound scope, original query mismatch, or failed check.
    #[implements("FR-621-AC-48")]
    pub fn verify(
        &self,
        scope: &AuthoredInductionScope,
        package: &filament_contract_model::CheckedPackageV2,
        occurrence: &filament_semantic_value::provenance::OccurrenceKey,
        limits: &CertificateCheckLimits,
        exec: &mut EvalContext<'_>,
    ) -> Result<(), InductionEvidenceRefusal> {
        if !self.is_legacy() {
            return Err(InductionEvidenceRefusal::Response);
        }
        self.verify_scope(scope)?;
        if self.scope.identities.is_some() {
            return Err(InductionEvidenceRefusal::ScopeMismatch("identities"));
        }
        if self.scope.equality.is_some() {
            return Err(InductionEvidenceRefusal::ScopeMismatch("equality"));
        }
        let (parts, _held) = self.read_certificate(limits, exec)?;
        require_verified(check_authored_induction_smt_proof(
            package, occurrence, &parts, limits, exec,
        ))
    }

    /// Independently check the persisted exact parts against the selected domain
    /// and the strictly admitted original package with its associated handoff.
    ///
    /// # Errors
    /// Refuses an unbound scope, changed original sidecar, original query
    /// mismatch, or any proof result other than verification.
    #[implements("FR-621-AC-51")]
    pub fn verify_exact(
        &self,
        scope: &AuthoredInductionScope,
        original: (&fsl_package::BarePackage<'_>, HandoffSupply<'_>),
        target: &ValueTarget<'_>,
        limits: &CertificateCheckLimits,
        exec: &mut EvalContext<'_>,
    ) -> Result<(), InductionEvidenceRefusal> {
        if !self.is_exact() {
            return Err(InductionEvidenceRefusal::Response);
        }
        if !target
            .induction()
            .is_some_and(|obligation| is_exact_domain(obligation.domain()))
        {
            return Err(InductionEvidenceRefusal::Scope);
        }
        self.verify_scope(scope)?;
        let (package, supply) = original;
        let sidecars = AuthoredInductionSidecars {
            identities: self
                .scope
                .identities
                .clone()
                .ok_or(InductionEvidenceRefusal::ScopeMismatch("identities"))?,
            equality: self
                .scope
                .equality
                .clone()
                .ok_or(InductionEvidenceRefusal::ScopeMismatch("equality"))?,
        };
        sidecars
            .check_handoff(supply, exec.bounds())
            .map_err(sidecar_refusal)?;
        let (parts, _held) = self.read_certificate(limits, exec)?;
        require_verified(check_exact_authored_induction_smt_proof(
            package,
            target.claim(),
            &parts,
            limits,
            exec,
        ))
    }

    fn verify_scope(&self, scope: &AuthoredInductionScope) -> Result<(), InductionEvidenceRefusal> {
        if self.encoding != ENCODING {
            return Err(InductionEvidenceRefusal::Response);
        }
        if let Some(member) = self.scope.differing_member(scope) {
            return Err(InductionEvidenceRefusal::ScopeMismatch(member));
        }
        Ok(())
    }

    fn read_certificate(
        &self,
        limits: &CertificateCheckLimits,
        exec: &EvalContext<'_>,
    ) -> Result<(AuthoredInductionSmtCertificate, StorageLease), InductionEvidenceRefusal> {
        let lengths = [
            &self.base.query,
            &self.step.query,
            &self.base.proof,
            &self.step.proof,
        ]
        .map(|text| length_amount(text.len()));
        let bytes = lengths
            .into_iter()
            .map(|len| len / 4 * 3 + len % 4 * 3 / 4)
            .try_fold(0u64, u64::checked_add)
            .ok_or(InductionEvidenceRefusal::Size)?;
        if bytes > limits.max_certificate_bytes {
            return Err(certificate_byte_limit(limits.max_certificate_bytes, bytes));
        }
        let held = exec.builder().reserve(bytes)?;
        exec.bounds().poll()?;
        let parts = AuthoredInductionSmtCertificate {
            base: self.base.read()?,
            step: self.step.read()?,
        };
        Ok((parts, held))
    }
}

#[derive(Debug)]
pub(crate) struct RetainedAuthoredInduction {
    pub(crate) document: AuthoredInductionDocument,
    pub(crate) identity: serde_json::Value,
    _storage: StorageLease,
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::CheckedNodePathSegment;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    #[test]
    #[trace("FR-621-AC-51")]
    fn authored_induction_document_codec_keeps_legacy_bytes_and_typed_exact_fields() {
        let id = serde_json::to_string(&CheckedNodeId {
            package: "example".into(),
            path: vec![CheckedNodePathSegment::Name("rule".into())],
            ordinal: 0,
        })
        .unwrap();
        let legacy = format!(
            concat!(
                r#"{{"format":"authored-induction-smt/1","encoding":"alethe","scope":{{"#,
                r#""input":{{"name":"example","sha256":"{digest}"}},"dependencies":[],"request_index":0,"#,
                r#""induction":{id},"claim":{id},"property":{id},"base":{id},"step":{id},"order":{id},"#,
                r#""role":"property","ordinal":0}},"base":{{"query":"Yg","proof":"cA"}},"#,
                r#""step":{{"query":"cw","proof":"cA"}}}}"#,
            ),
            digest = "0".repeat(64),
            id = id,
        );
        let old: AuthoredInductionDocument = serde_json::from_str(&legacy).unwrap();
        let certificate = AuthoredInductionSmtCertificate {
            base: old.base.read().unwrap(),
            step: old.step.read().unwrap(),
        };
        let written = AuthoredInductionDocument::new(old.scope, None, &certificate);
        assert!(written.is_legacy());
        assert_eq!(serde_json::to_string(&written).unwrap(), legacy);

        let sidecars: AuthoredInductionSidecars = serde_json::from_value(json!({
            "identities": {"name": "identities.json", "sha256": "1".repeat(64)},
            "equality": {"name": "equality.json", "sha256": "2".repeat(64)},
        }))
        .unwrap();
        let exact = AuthoredInductionDocument::new(written.scope, Some(sidecars), &certificate);
        let mut wire = serde_json::to_value(&exact).unwrap();
        assert!(exact.is_exact());
        assert_eq!(wire["format"], EXACT_FORMAT);
        assert_eq!(wire["scope"]["identities"]["name"], "identities.json");
        assert_eq!(wire["scope"]["equality"]["name"], "equality.json");
        for member in ["identities", "equality"] {
            let retained = std::mem::replace(&mut wire["scope"][member], Value::Null);
            assert!(AuthoredInductionDocument::deserialize(&wire).is_err());
            wire["scope"][member] = retained;
        }
        let encoded = serde_json::to_string(&exact).unwrap();
        let member = format!(r#""equality":{}"#, wire["scope"]["equality"]);
        let duplicated = encoded.replacen(&member, &format!("{member},{member}"), 1);
        assert_ne!(encoded, duplicated);
        assert!(serde_json::from_str::<AuthoredInductionDocument>(&duplicated).is_err());
    }
}
