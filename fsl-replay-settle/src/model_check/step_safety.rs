// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked per-query simulation settlement and its separate aggregate safety.

use filament_exact::{length_amount, Stop, StorageLease};
use filament_semantic_value::step_simulation::StepObligation;
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::limits::CertificateCheckLimits;
use fsl_replay_base::model_check::settle::vocabulary::Row;
use fsl_replay_base::outcome::ItemLabel;
use fsl_replay_base::proof_result::certificate_locus::{CertificateLocus, QueryPart};
use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use fsl_replay_base::proof_result::verdict_label::{CertificateChecker, Truth};
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, RetainedOutput, SettlementBasis,
    SharedCertificateLocus,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_certificate_check::certificate::closure::CertificateRejection;
use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;
use fsl_replay_certificate_check::certificate::smt::{
    check_refinement_smt_proof, RefinementSmtCertificate, RefinementSmtRequest, SmtProofCheck,
};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_semantics::check::StepSimulationEntry;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use std::sync::Arc;

use super::settle::{row_inconclusive, row_proof, row_refused, row_refuted, row_stopped_run};
use super::step_input::EffectiveStepDecision;
pub use super::step_input::{HypothesisVerdict, StepRecordVerdict};
use super::step_records::StepSimulationRefusal;
use super::step_settle::{
    settle_step_simulation, BackendCertificate, StepBackendOutcome, StepSimulationSettlement,
    STEP_INDUCTION_DEPTH,
};

/// Certification can only be issued by the original request-retaining entry.
///
/// ```compile_fail
/// use fsl_replay_settle::model_check::step_safety::StepCertification;
/// use fsl_replay_certificate_check::certificate::smt::SmtProofCheck;
/// use fsl_foundation::budget::OutputAdmission;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-7", "FR-146-AC-8")]
/// fn raw_verified(owner: OutputAdmission) {
///     let _ = StepCertification::of_check(Some(Ok(SmtProofCheck::Verified)), 0, owner);
/// }
/// ```
pub struct StepCertification<'r, 'p> {
    standing: BackendCertificate,
    rejected: Option<(CertificateRule, SharedCertificateLocus, Option<usize>)>,
    output_owner: OutputAdmission,
    request: &'r RefinementSmtRequest<'p>,
    entries: &'r [StepSimulationEntry],
}

impl std::fmt::Debug for StepCertification<'_, '_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("StepCertification")
            .field("standing", &self.standing)
            .field("rejected", &self.rejected)
            .finish_non_exhaustive()
    }
}

/// Candidate DATA for the original Initial query, never a replay result.
pub struct InitialRefinementReplay<'a> {
    #[cfg(feature = "test-support")]
    pub record: usize,
    #[cfg(not(feature = "test-support"))]
    pub(crate) record: usize,
    #[cfg(feature = "test-support")]
    pub query: QueryPart,
    #[cfg(not(feature = "test-support"))]
    pub(crate) query: QueryPart,
    #[cfg(feature = "test-support")]
    pub initial: usize,
    #[cfg(not(feature = "test-support"))]
    pub(crate) initial: usize,
    #[cfg(feature = "test-support")]
    pub payload: &'a fsl_replay_base::model_check::counterexample::TemporalCounterexample,
    #[cfg(not(feature = "test-support"))]
    pub(crate) payload: &'a fsl_replay_base::model_check::counterexample::TemporalCounterexample,
}

/// Original certificate or output-owner refusal, without a fabricated standing.
#[derive(Debug)]
pub enum StepCertificationError {
    /// The native refinement does not emit Initial and its exact ordered rows.
    Selection,
    /// Native query construction stopped.
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    /// Retaining the check's original stopped cause stopped.
    StoppedCauseRetention {
        /// The original stopped check result.
        cause: Box<IncompleteCause>,
        /// The stop that prevented shared retention.
        stop: Stop,
    },
    /// Preserve the native rejection when its locus cannot be retained.
    RejectedLocusAdmission {
        /// Original native rejection.
        rejection: CertificateRejection,
        /// Its index in the actual checked query selection.
        record: Option<usize>,
        /// Original admission failure.
        failure: Stop,
    },
}

/// Read the native obligation independently of a result vector's positions.
#[implements("FR-146-AC-3", "FR-146-AC-8")]
fn entry_part(entry: &StepSimulationEntry) -> QueryPart {
    match &entry.record().obligation {
        StepObligation::Initial => QueryPart::Base,
        StepObligation::Step { row } => QueryPart::Step {
            row: Some(u64::from(row.index())),
        },
    }
}

/// Only native query-bearing rejection loci select a per-row output.
#[implements("FR-146-AC-8")]
fn rejection_part(locus: &CertificateLocus) -> Option<&QueryPart> {
    match locus {
        CertificateLocus::Query { part } | CertificateLocus::ProofStep { part, .. } => Some(part),
        _ => None,
    }
}

fn retain_stopped_cause(
    cause: IncompleteCause,
    ctx: &EvalContext<'_>,
) -> Result<BackendCertificate, StepCertificationError> {
    RetainedOutput::admit(cause, ctx.bounds(), ctx.builder())
        .map(BackendCertificate::StoppedShared)
        .map_err(
            |(cause, stop)| StepCertificationError::StoppedCauseRetention {
                cause: Box::new(cause),
                stop,
            },
        )
}

/// Check the original request's nonempty Initial and ordered query selection.
/// No caller-supplied count or Verified result can issue this owner.
#[implements("FR-146-AC-3", "FR-146-AC-7", "FR-146-AC-8", "FR-289-AC-3")]
pub fn certify_step_records<'r, 'p>(
    request: &'r RefinementSmtRequest<'p>,
    certificate: Option<&RefinementSmtCertificate>,
    limits: &CertificateCheckLimits,
    ctx: &mut EvalContext<'_>,
    output_owner: OutputAdmission,
) -> Result<StepCertification<'r, 'p>, StepCertificationError> {
    let entries = selected_entries(request)?;
    let (standing, rejected) = check_standing(request, entries, certificate, limits, ctx)?;
    Ok(StepCertification {
        standing,
        rejected,
        output_owner,
        request,
        entries,
    })
}

fn selected_entries<'r>(
    request: &'r RefinementSmtRequest<'_>,
) -> Result<&'r [StepSimulationEntry], StepCertificationError> {
    let entries = request
        .package
        .checker_record()
        .refinement_emitting(&request.refinement)
        .map(|(_, facts)| facts.step_simulations())
        .filter(|entries| !entries.is_empty())
        .ok_or(StepCertificationError::Selection)?;
    if !matches!(entries[0].record().obligation, StepObligation::Initial)
        || entries.iter().enumerate().skip(1).any(|(position, entry)| {
            entry_part(entry)
                != (QueryPart::Step {
                    row: u64::try_from(position - 1).ok(),
                })
        })
    {
        return Err(StepCertificationError::Selection);
    }
    Ok(entries)
}

fn check_standing(
    request: &RefinementSmtRequest<'_>,
    entries: &[StepSimulationEntry],
    certificate: Option<&RefinementSmtCertificate>,
    limits: &CertificateCheckLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (
        BackendCertificate,
        Option<(CertificateRule, SharedCertificateLocus, Option<usize>)>,
    ),
    StepCertificationError,
> {
    let check = certificate
        .map(|certificate| check_refinement_smt_proof(request, certificate, limits, ctx));
    let (standing, rejection) = match check {
        Some(Ok(SmtProofCheck::NativeConstruction(stop))) => {
            return Err(StepCertificationError::NativeConstruction(stop))
        }
        None => (BackendCertificate::Absent, None),
        Some(Ok(SmtProofCheck::Verified)) => (BackendCertificate::Verified, None),
        Some(Ok(SmtProofCheck::Unverifiable { .. } | SmtProofCheck::Unencodable { .. })) => {
            (BackendCertificate::Unverifiable, None)
        }
        Some(Err(rejection)) => (BackendCertificate::Unverifiable, Some(rejection)),
        Some(Ok(SmtProofCheck::Stopped(cause))) => (retain_stopped_cause(cause, ctx)?, None),
        Some(Ok(SmtProofCheck::Kernel(stop))) => {
            let cause = match stop {
                Stop::Cancelled { cause } => IncompleteCause::Stopped {
                    stop: Box::new(crate::settling::cancellation_stop(cause)),
                },
                stop => match ctx.portable_stop(stop, None) {
                    Ok(stop) => IncompleteCause::Stopped { stop },
                    Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                        return Err(StepCertificationError::NativeConstruction(stop.into()));
                    }
                },
            };
            (retain_stopped_cause(cause, ctx)?, None)
        }
        Some(Ok(SmtProofCheck::Fault(_))) => (BackendCertificate::Fault, None),
    };
    let rejected = match rejection {
        Some(rejection) => {
            let record = rejection_part(&rejection.at)
                .and_then(|part| entries.iter().position(|entry| entry_part(entry) == *part));
            Some(retain_rejection(rejection, record, ctx)?)
        }
        None => None,
    };
    Ok((standing, rejected))
}

/// Whether the selected solver may establish an induction without a proof
/// checked by the core.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RefinementSolverTrust {
    /// The application host trusted the selected linked SMT provider.
    HostTrusted,
    /// The original certificate must establish the induction in the core.
    RequiresCheckedProof,
}

/// Settle a complete UNSAT query group over the selected checked refinement.
/// Only the host's trusted solver result or a verified proof can establish
/// an induction. The checked rows must have no hypotheses on this route.
#[implements("FR-146-AC-7", "FR-146-AC-8", "FR-950-AC-6")]
pub fn settle_linked_refinement_proof(
    request: &RefinementSmtRequest<'_>,
    certificate: Option<&RefinementSmtCertificate>,
    limits: &CertificateCheckLimits,
    (index, backend): (RequestIndex, BackendId),
    trust: RefinementSolverTrust,
    ctx: &mut EvalContext<'_>,
) -> Result<(crate::TerminalRecord, Option<CertificateChecker>), StepCertificationError> {
    let entries = selected_entries(request)?;
    if !entries[0].record().hypotheses.is_empty() {
        return Err(StepCertificationError::Selection);
    }
    let (standing, rejected) = check_standing(request, entries, certificate, limits, ctx)?;
    let certificate = match rejected {
        Some((rule, at, _)) => BackendCertificate::Rejected { rule, at },
        None => standing,
    };
    if trust == RefinementSolverTrust::RequiresCheckedProof
        && matches!(
            certificate,
            BackendCertificate::Absent | BackendCertificate::Unverifiable
        )
    {
        return Ok((
            crate::TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            ),
            None,
        ));
    }
    let checker =
        matches!(certificate, BackendCertificate::Verified).then_some(CertificateChecker::SmtProof);
    let record = settle_step_simulation(StepBackendOutcome::Holds { certificate })
        .into_terminal(index, backend);
    Ok((record, checker))
}

/// Retain the actual rejection only after its native query mapping is known.
#[implements("FR-146-AC-8", "FSpec-FR-331-AC-87")]
fn retain_rejection(
    rejection: CertificateRejection,
    record: Option<usize>,
    ctx: &EvalContext<'_>,
) -> Result<(CertificateRule, SharedCertificateLocus, Option<usize>), StepCertificationError> {
    let CertificateRejection { rule, at } = rejection;
    let at = SharedCertificateLocus::try_new(at, ctx.bounds(), ctx.builder()).map_err(
        |(at, failure)| StepCertificationError::RejectedLocusAdmission {
            rejection: CertificateRejection { rule, at },
            record,
            failure,
        },
    )?;
    Ok((rule, at, record))
}

impl StepCertification<'_, '_> {
    /// The original core check's standing for this actual selected row.
    pub fn certificate(&self, index: usize) -> BackendCertificate {
        match &self.rejected {
            Some((rule, at, Some(record))) if *record == index => BackendCertificate::Rejected {
                rule: *rule,
                at: at.clone(),
            },
            _ => match &self.standing {
                BackendCertificate::StoppedShared(cause) => {
                    BackendCertificate::StoppedShared(Arc::clone(cause))
                }
                BackendCertificate::Absent => BackendCertificate::Absent,
                BackendCertificate::Unverifiable => BackendCertificate::Unverifiable,
                BackendCertificate::Verified => BackendCertificate::Verified,
                BackendCertificate::Fault => BackendCertificate::Fault,
                BackendCertificate::Rejected { rule, at } => BackendCertificate::Rejected {
                    rule: *rule,
                    at: at.clone(),
                },
            },
        }
    }
}

/// A row decision transports no original backend cause through checking.
#[derive(Debug)]
pub(super) enum StepRowSettlement {
    Generated(StepSimulationSettlement),
    Original {
        basis: SettlementBasis,
        truth: Truth,
        certification: Option<Certification>,
    },
}

impl StepRowSettlement {
    pub(super) fn metadata(&self) -> (SettlementBasis, Truth) {
        match self {
            Self::Generated(row) => (row.basis, row.truth),
            Self::Original { basis, truth, .. } => (*basis, *truth),
        }
    }
    fn certification(&self) -> Option<Certification> {
        match self {
            Self::Generated(row) => row
                .value
                .proof_view()
                .map(|(_, certification)| certification),
            Self::Original { certification, .. } => *certification,
        }
    }
    pub(super) fn into_generated(self) -> Option<StepSimulationSettlement> {
        match self {
            Self::Generated(row) => Some(row),
            Self::Original { .. } => None,
        }
    }
}

/// Only the parent retaining the original rows can materialize this decision.
#[derive(Debug)]
pub struct StepRecordsSettlement {
    pub(super) records: Vec<StepRowSettlement>,
    pub(super) safety: StepSafety,
    pub(super) safety_basis: SettlementBasis,
    pub(super) safety_truth: Truth,
    pub(super) output_owner: OutputAdmission,
    pub(super) storage: StorageLease,
}

/// Aggregate safety selects its parent's original row or stopped hypothesis,
/// or owns a separate result. The issuing parent alone resolves these indices.
#[derive(Debug)]
pub enum StepSafety {
    /// The original retained row selected by the first applicable rule.
    Record(usize),
    /// The original stopped hypothesis selected by the first applicable rule.
    Hypothesis(usize),
    /// An independent aggregate result, including genuine Initial replay.
    Settlement(Box<StepSimulationSettlement>),
}

/// Validate actual captured query identities before evaluating their decisions.
/// Original values, shared errors and replay leaves stay with issuing parents.
#[implements(
    "FR-146-AC-3",
    "FR-146-AC-8",
    "FR-289-AC-3",
    "FR-1051-AC-42",
    "FR-1051-AC-43",
    "FR-1051-AC-44"
)]
pub fn settle_step_records(
    verdicts: &[StepRecordVerdict<'_>],
    certification: StepCertification<'_, '_>,
    hypotheses: &[HypothesisVerdict<'_>],
    read: Option<&fsl_package::AdmittedPackageRead<'_>>,
    replay_initial: Option<InitialRefinementReplay<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepRecordsSettlement, StepSimulationRefusal> {
    if verdicts.len() != certification.entries.len() {
        return Err(StepSimulationRefusal::RecordCount {
            expected: certification.entries.len(),
            given: verdicts.len(),
        });
    }
    for (position, (actual, expected)) in verdicts.iter().zip(certification.entries).enumerate() {
        if actual.kind != filament_checked::model::capability::Capability::OperationContract
            || actual.occurrence != expected.occurrence()
            || *actual.part != entry_part(expected)
            || !actual.bound_to(certification.request, read)
        {
            return Err(StepSimulationRefusal::Binding { position });
        }
    }
    let expected = &certification.entries[0].record().hypotheses;
    if hypotheses.len() != expected.len()
        || hypotheses.iter().zip(expected).any(|(actual, expected)| {
            actual.occurrence.node() != expected || !actual.bound_to(certification.request, read)
        })
    {
        return Err(StepSimulationRefusal::Hypotheses);
    }
    fold_selected_records(verdicts, certification, hypotheses, replay_initial, ctx)
}

/// Fold effective decisions only after the public entry has authenticated
/// every original row and invariant. Original causes remain with that parent.
#[implements("FR-146-AC-7", "FR-146-AC-8", "FR-1051-AC-43", "FR-1051-AC-44")]
fn fold_selected_records(
    verdicts: &[StepRecordVerdict<'_>],
    mut certification: StepCertification<'_, '_>,
    hypotheses: &[HypothesisVerdict<'_>],
    replay_initial: Option<InitialRefinementReplay<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepRecordsSettlement, StepSimulationRefusal> {
    let bytes = verdicts
        .len()
        .checked_mul(std::mem::size_of::<StepRowSettlement>())
        .ok_or_else(|| {
            StepSimulationRefusal::NativeConstruction(
                fsl_eval::simulation::ExpansionFailure::allocation(usize::MAX),
            )
        })?;
    let storage = ctx
        .builder()
        .reserve(length_amount(bytes))
        .map_err(native_stop)?;
    let mut records = Vec::new();
    records.try_reserve_exact(verdicts.len()).map_err(|_| {
        StepSimulationRefusal::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::allocation(bytes),
        )
    })?;
    for (index, verdict) in verdicts.iter().enumerate() {
        records.push(match verdict.decision {
            EffectiveStepDecision::RetainedProof(certification) => StepRowSettlement::Original {
                basis: SettlementBasis::DecisiveWitness,
                truth: Truth::Satisfied,
                certification: Some(certification),
            },
            EffectiveStepDecision::Other { label } => StepRowSettlement::Original {
                basis: if label == ItemLabel::Inconclusive {
                    SettlementBasis::Unsettled
                } else {
                    SettlementBasis::Unavailable
                },
                truth: if label == ItemLabel::Inconclusive {
                    Truth::Pending
                } else {
                    Truth::Unavailable
                },
                certification: None,
            },
            decision => {
                let outcome = match decision {
                    EffectiveStepDecision::Holds => StepBackendOutcome::Holds {
                        certificate: certification.certificate(index),
                    },
                    EffectiveStepDecision::Counterexample => StepBackendOutcome::Counterexample,
                    EffectiveStepDecision::NoCandidate => StepBackendOutcome::NoCandidate,
                    EffectiveStepDecision::RetainedProof(_)
                    | EffectiveStepDecision::Other { .. } => {
                        unreachable!("original rows retain their actual handles")
                    }
                };
                let mut row = settle_step_simulation(outcome);
                if verdict.supplied {
                    row.value = row.value.cap_certification_from_bytes();
                }
                StepRowSettlement::Generated(row)
            }
        });
    }
    let safety = match decisive_safety(
        verdicts,
        hypotheses,
        &mut certification,
        replay_initial,
        ctx,
    )
    .map_err(StepSimulationRefusal::Settlement)?
    {
        Some(safety) => safety,
        None => match records.iter().position(|row| row.certification().is_none()) {
            Some(index) => StepSafety::Record(index),
            None => StepSafety::Settlement(Box::new(settled(proof_row(
                records
                    .iter()
                    .map(StepRowSettlement::certification)
                    .chain(hypotheses.iter().map(|hypothesis| hypothesis.certification)),
            )))),
        },
    };
    let (safety_basis, safety_truth) = match &safety {
        StepSafety::Record(index) => records[*index].metadata(),
        StepSafety::Hypothesis(_) => (SettlementBasis::Unavailable, Truth::Unavailable),
        StepSafety::Settlement(row) => (row.basis, row.truth),
    };
    Ok(StepRecordsSettlement {
        records,
        safety,
        safety_basis,
        safety_truth,
        output_owner: certification.output_owner,
        storage,
    })
}

fn native_stop(stop: Stop) -> StepSimulationRefusal {
    StepSimulationRefusal::NativeConstruction(stop.into())
}

fn settled(row: Row) -> StepSimulationSettlement {
    StepSimulationSettlement {
        value: row.value,
        basis: row.basis,
        truth: row.truth,
    }
}

/// Fold only after the complete original row and invariant selection passed.
#[implements("FR-146-AC-7", "FR-146-AC-8")]
fn proof_row(certifications: impl Iterator<Item = Option<Certification>>) -> Row {
    let certified = certifications
        .into_iter()
        .all(|certification| certification == Some(Certification::Certified));
    row_proof(
        ProofBasis::Inductive {
            depth: STEP_INDUCTION_DEPTH,
        },
        if certified {
            Certification::Certified
        } else {
            Certification::Uncertified
        },
        SettlementBasis::DecisiveWitness,
    )
}

#[cfg(test)]
mod folding_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-87", "FR-146-AC-8")]
    fn rejected_locus_admission_preserves_the_original_rejection_and_record() {
        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel);
        let mut context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let error = retain_rejection(
            CertificateRejection {
                rule: CertificateRule::ProofStepInvalid,
                at: CertificateLocus::ProofStep {
                    part: QueryPart::Step { row: Some(0) },
                    index: 7,
                },
            },
            Some(1),
            &context,
        )
        .unwrap_err();
        let StepCertificationError::RejectedLocusAdmission {
            rejection,
            record,
            failure,
        } = error
        else {
            panic!("the original rejection and stopped retention must be retained")
        };
        assert_eq!(rejection.rule, CertificateRule::ProofStepInvalid);
        assert_eq!(record, Some(1));
        assert!(matches!(
            rejection.at,
            CertificateLocus::ProofStep {
                part: QueryPart::Step { row: Some(0) },
                index: 7,
            }
        ));
        assert!(matches!(
            failure,
            filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested
            }
        ));
    }

    // Conditional folding data, not a public Certified invariant issuer.
    #[test]
    #[trace("FR-146-AC-7", "FR-146-AC-8")]
    fn every_row_and_own_invariant_standing_bounds_the_private_proof_fold() {
        for (inputs, expected) in [
            (
                [
                    Some(Certification::Certified),
                    Some(Certification::Certified),
                ],
                Certification::Certified,
            ),
            (
                [
                    Some(Certification::Certified),
                    Some(Certification::Uncertified),
                ],
                Certification::Uncertified,
            ),
            (
                [Some(Certification::Trusted), Some(Certification::Certified)],
                Certification::Uncertified,
            ),
            (
                [Some(Certification::Certified), None],
                Certification::Uncertified,
            ),
        ] {
            let row = proof_row(inputs.into_iter());
            assert!(
                matches!(row.value.proof_view(), Some((ProofBasis::Inductive { depth: 1 }, actual)) if actual == expected)
            );
            assert_eq!(row.basis, SettlementBasis::DecisiveWitness);
            assert_eq!(row.truth, Truth::Satisfied);
        }
    }
}

/// Original FR-468 rule order, with whole-refinement Initial replay kept apart
/// from the per-query row materialization.
#[implements("FR-146-AC-8", "FR-1051-AC-43", "FR-1051-AC-44")]
fn decisive_safety(
    verdicts: &[StepRecordVerdict<'_>],
    hypotheses: &[HypothesisVerdict<'_>],
    certification: &mut StepCertification<'_, '_>,
    replay_initial: Option<InitialRefinementReplay<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<StepSafety>, ModelCheckSettlementError> {
    let row = if matches!(verdicts[0].decision, EffectiveStepDecision::Counterexample) {
        let replayed = match replay_initial {
            Some(candidate) if candidate.record == 0 && candidate.query == QueryPart::Base =>
                fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
                    certification.request, candidate.initial, candidate.payload, ctx, &mut certification.output_owner,
                ),
            _ => Ok(RefinementTraceSettlement::Inconclusive(initial_no_value_cause())),
        };
        match replayed {
            Ok(RefinementTraceSettlement::Reproduced { failure: fsl_replay_base::model_check::counterexample::RefinementFailure::InitialNotAbstract { .. }, .. }) => row_refuted(SettlementBasis::DecisiveCounterexample),
            Ok(RefinementTraceSettlement::Reproduced { .. }) => row_inconclusive(InconclusiveCause::ReplayParity(initial_no_value_cause())),
            Ok(RefinementTraceSettlement::Inconclusive(cause)) => row_inconclusive(InconclusiveCause::ReplayParity(cause)),
            Ok(RefinementTraceSettlement::Stopped(reached)) => row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached)),
            Err(ReplayRefusal::Stopped(stop)) => row_stopped_run(IncompleteCause::Stopped { stop }, None),
            Err(ReplayRefusal::Admission(AdmissionFailure::Stopped(stop))) => {
                super::settle::stop_row(ctx, stop)
            }
            Err(ReplayRefusal::Admission(AdmissionFailure::Recorded(record))) => {
                row_stopped_run(IncompleteCause::Stopped { stop: Box::new(record) }, None)
            }
            Err(refusal) => row_refused(refusal)?,
        }
    } else if let Some((index, hypothesis)) = hypotheses
        .iter()
        .enumerate()
        .find(|(_, hypothesis)| hypothesis.label != ItemLabel::Proved)
    {
        if hypothesis.label == ItemLabel::Incomplete {
            return Ok(Some(StepSafety::Hypothesis(index)));
        }
        row_inconclusive(InconclusiveCause::HypothesesNotEstablished {
            hypothesis: hypothesis.occurrence.node().clone(),
            result: hypothesis.label,
        })
    } else if verdicts
        .iter()
        .skip(1)
        .any(|row| matches!(row.decision, EffectiveStepDecision::Counterexample))
    {
        row_inconclusive(InconclusiveCause::InductionNotClosed {
            depth: STEP_INDUCTION_DEPTH,
        })
    } else if let Some((rule, at, _)) = &certification.rejected {
        row_inconclusive(InconclusiveCause::CertificateRejected {
            rule: *rule,
            at: at.clone(),
        })
    } else {
        return Ok(None);
    };
    Ok(Some(StepSafety::Settlement(Box::new(settled(row)))))
}

fn initial_no_value_cause() -> fsl_replay_base::result::DisagreementCause {
    use filament_semantic_value::catalog::Category;
    use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
    DisagreementCause::NoValue {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Incomplete),
    }
}

#[cfg(test)]
mod decision_tests;
