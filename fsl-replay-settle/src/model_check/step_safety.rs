// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-146 "Routing and settlement" and FSpec FR-468 "Settlement": a
//! refinement's per-step simulation records, settled from their backend
//! verdicts and the refinement's one SMT certificate, and its safety half
//! settled from those records and its hypothesis items.
//!
//! The certificate is checked once, by [`check_refinement_smt_proof`]
//! (FR-314 "Refinement certificates"). Every record is `Certified` exactly
//! when the check returns `Verified`. A check that rejects a part makes that
//! part's record (`Base` the `Initial` record, `Step { row: Some(r) }` row
//! `r`'s) `Inconclusive(CertificateRejected{rule, at})` and every other
//! record `Uncertified`; a refused `Initial` query is such a rejection, at
//! `Base`. `Unverifiable` and `Unencodable` (FR-146-AC-4) leave every
//! holding record `Uncertified`. A check that a limit or cancellation stops
//! settles every holding record V-7 with its cause, and one that faults
//! settles them `failed` (FR-314 "Outputs", settlement rule).

use filament_exact::{Cancel, NodeKey};

use crate::model_check::settle::{
    row_inconclusive, row_proof, row_refused, row_refuted, row_stopped_run,
};
use crate::model_check::step_settle::{
    settle_step_simulation, BackendCertificate, OtherBackendResult, StepBackendOutcome,
    StepSimulationSettlement, STEP_INDUCTION_DEPTH,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_replay_base::limits::CertificateCheckLimits;
use fsl_replay_base::model_check::settle::vocabulary::Row;
use fsl_replay_base::outcome::ItemLabel;
use fsl_replay_base::proof_result::certificate_locus::{CertificateLocus, QueryPart};
use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use fsl_replay_base::proof_result::verdict_label::Truth;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis, SharedCertificateLocus,
    TerminalValue,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_certificate_check::certificate::closure::CertificateRejection;
use fsl_replay_certificate_check::certificate::smt::{
    check_refinement_smt_proof, RefinementSmtCertificate, RefinementSmtRequest, SmtProofCheck,
};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_semantics::check::StepSimulationEntry;
use filament_semantic_value::step_simulation::StepObligation;
use ix_trace_rs::implements;
use std::sync::Arc;

/// What the SMT backend returned for one per-step simulation record, before
/// the refinement's certificate is checked.
#[derive(Debug)]
pub enum StepRecordVerdict {
    /// No candidate backend settled the record (V-8).
    NoCandidate,
    /// The obligation holds.
    Holds,
    /// The backend found a counterexample.
    Counterexample,
    /// The backend settled the obligation neither way (FSpec FR-468 "Other
    /// backend results").
    Other(OtherBackendResult),
    /// A shared or proof-capped backend value retained through its original
    /// storage handle.
    SharedOther(SharedOtherBackendResult),
}

/// A backend value already checked through its original shared terminal
/// wrapper or proof-cap view. The private field keeps invalid verdicts from
/// bypassing `StepRecordVerdict::of_backend`'s classification.
#[derive(Debug)]
pub struct SharedOtherBackendResult(TerminalValue);

enum BackendTerminalKind {
    Holds,
    Counterexample,
    Other,
    NotBackendResult,
}

impl StepRecordVerdict {
    /// The verdict of the FR-331 result `value` a backend returned for a
    /// per-step simulation record: `proved` holds, `refuted` is a
    /// counterexample, and `inconclusive`, `incomplete`, `unsupported` and
    /// `failed` are other results. `None` for `tested`, `measured` and
    /// `declined`, which a backend never returns for an
    /// `operation-contract` obligation.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn of_backend(value: TerminalValue) -> Option<Self> {
        if value.proof_view().is_some()
            && matches!(value.native_value(), TerminalValue::ProofView(_))
        {
            // Keep the proof-cap value in the existing checked source holder;
            // rebuilding Proved from its borrowed basis would erase the cap.
            return Some(Self::SharedOther(SharedOtherBackendResult(value)));
        }
        let kind = match value.native_value() {
            TerminalValue::Proved { .. } => BackendTerminalKind::Holds,
            TerminalValue::Refuted => BackendTerminalKind::Counterexample,
            TerminalValue::Tested | TerminalValue::Measured(_) | TerminalValue::Declined { .. } => {
                BackendTerminalKind::NotBackendResult
            }
            TerminalValue::Inconclusive(_)
            | TerminalValue::Incomplete(_)
            | TerminalValue::IncompleteShared(_)
            | TerminalValue::Unsupported(_)
            | TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => BackendTerminalKind::Other,
            TerminalValue::ProofView(_) => {
                unreachable!("proof views are retained before backend classification")
            }
            TerminalValue::Shared(_) => unreachable!("native_value resolves shared wrappers"),
        };
        match kind {
            BackendTerminalKind::Holds => Some(Self::Holds),
            BackendTerminalKind::Counterexample => Some(Self::Counterexample),
            BackendTerminalKind::NotBackendResult => None,
            BackendTerminalKind::Other => Some(match value {
                TerminalValue::Shared(original) => {
                    Self::SharedOther(SharedOtherBackendResult(TerminalValue::Shared(original)))
                }
                TerminalValue::Inconclusive(cause) => {
                    Self::Other(OtherBackendResult::Inconclusive(cause))
                }
                TerminalValue::Incomplete(cause) => {
                    Self::Other(OtherBackendResult::Incomplete(cause))
                }
                TerminalValue::IncompleteShared(cause) => {
                    Self::Other(OtherBackendResult::IncompleteShared(cause))
                }
                TerminalValue::Unsupported(cause) => {
                    Self::Other(OtherBackendResult::Unsupported(cause))
                }
                TerminalValue::Failed
                | TerminalValue::SpillStorageFailed(_)
                | TerminalValue::ToolFailed(_) => Self::Other(OtherBackendResult::Failed),
                TerminalValue::Proved { .. }
                | TerminalValue::Refuted
                | TerminalValue::ProofView(_)
                | TerminalValue::Tested
                | TerminalValue::Measured(_)
                | TerminalValue::Declined { .. } => {
                    unreachable!("the borrowed terminal classification remains unchanged")
                }
            }),
        }
    }
}

/// What FR-314 made of a refinement's SMT certificate, for its records.
///
/// A caller-provided proof-standing value cannot issue certification.
///
/// ```compile_fail,E0624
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
    /// The standing of every record the check did not reject.
    standing: BackendCertificate,
    /// The rejection, and the index of the record of its part (0 the
    /// `Initial` record, `r + 1` row `r`'s) when it has one.
    rejected: Option<(CertificateRule, SharedCertificateLocus, Option<usize>)>,
    /// The one owner retained through terminal projection of every row.
    output_owner: OutputAdmission,
    /// The exact SMT request checked by the certification entry.
    selection: Option<&'r RefinementSmtRequest<'p>>,
    /// The original checked entries, including each occurrence and query part.
    entries: &'r [StepSimulationEntry],
    cancel: Option<&'r Cancel>,
}

impl std::fmt::Debug for StepCertification<'_, '_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StepCertification")
            .field("standing", &self.standing)
            .field("rejected", &self.rejected)
            .finish_non_exhaustive()
    }
}

/// Candidate data for the original Base query, never a replay decision.
pub struct InitialRefinementReplay<'a> {
    /// The original Initial record, which is record zero.
    #[cfg(feature = "test-support")]
    pub record: usize,
    #[cfg(not(feature = "test-support"))]
    pub(crate) record: usize,
    /// The original backend query part; only Base is Initial evidence.
    #[cfg(feature = "test-support")]
    pub query: QueryPart,
    #[cfg(not(feature = "test-support"))]
    pub(crate) query: QueryPart,
    /// Initial index retained from the original query's candidate.
    #[cfg(feature = "test-support")]
    pub initial: usize,
    #[cfg(not(feature = "test-support"))]
    pub(crate) initial: usize,
    /// The candidate's initial-only evidence.
    #[cfg(feature = "test-support")]
    pub payload: &'a fsl_replay_base::model_check::counterexample::TemporalCounterexample,
    #[cfg(not(feature = "test-support"))]
    pub(crate) payload: &'a fsl_replay_base::model_check::counterexample::TemporalCounterexample,
}

/// Why certificate checking or owner-funded retention stopped.
#[derive(Debug)]
pub enum StepCertificationError {
    /// The checked refinement does not emit Initial followed by its exact step rows.
    Selection,
    /// Native query construction stopped.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// The output owner could not fund one shared stopped cause.
    OutputAdmission(OutputAdmissionFailure),
    /// The output owner could not retain the rejected certificate locus.
    /// Preserve the original rule and locus so the caller can report the
    /// native rejection even when its shared output carrier cannot be funded.
    RejectedLocusAdmission {
        /// The original certificate rejection, including its native locus.
        rejection: CertificateRejection,
        /// The record the original locus names, when it has one.
        record: Option<usize>,
        /// Why the output owner could not retain the shared locus.
        failure: OutputAdmissionFailure,
    },
}

impl StepCertification<'_, '_> {
    /// The certification of `check`, the result of checking a refinement's
    /// certificate against `rows` step rows; `None` when no certificate came.
    #[implements("FR-146-AC-7", "FR-146-AC-8")]
    #[implements("FR-289-AC-3")]
    fn of_check(
        check: Option<Result<SmtProofCheck, CertificateRejection>>,
        rows: usize,
        output_owner: OutputAdmission,
    ) -> Result<Self, StepCertificationError> {
        let rejected_record = check.as_ref().and_then(|check| check.as_ref().err())
            .and_then(|rejection| rejection_part(&rejection.at))
            .and_then(|part| record_of(part, rows));
        Self::from_check(check, rejected_record, output_owner)
    }

    /// Fold the native check only after the caller has resolved its rejection
    /// against the original checked query selection.
    #[implements("FR-146-AC-7", "FR-146-AC-8", "FR-289-AC-3")]
    fn from_check(
        check: Option<Result<SmtProofCheck, CertificateRejection>>,
        rejected_record: Option<usize>,
        mut output_owner: OutputAdmission,
    ) -> Result<Self, StepCertificationError> {
        let (standing, rejection) = match check {
            Some(Ok(SmtProofCheck::NativeConstruction(stop))) => {
                return Err(StepCertificationError::NativeConstruction(stop));
            }
            None => (BackendCertificate::Absent, None),
            Some(Ok(SmtProofCheck::Verified)) => (BackendCertificate::Verified, None),
            Some(Ok(SmtProofCheck::Unverifiable { .. } | SmtProofCheck::Unencodable { .. })) => {
                (BackendCertificate::Unverifiable, None)
            }
            Some(Err(rejection)) => (BackendCertificate::Unverifiable, Some(rejection)),
            Some(Ok(SmtProofCheck::Stopped(cause))) => {
                output_owner
                    .admit_output_materialization(shared_cause_layout_bytes())
                    .map_err(StepCertificationError::OutputAdmission)?;
                (BackendCertificate::StoppedShared(Arc::new(cause)), None)
            }
            Some(Ok(SmtProofCheck::Fault(_))) => (BackendCertificate::Fault, None),
        };
        let rejected = match rejection {
            Some(rejection) => {
                let record = rejected_record;
                let CertificateRejection { rule, at } = rejection;
                let at = SharedCertificateLocus::try_new(at, &mut output_owner).map_err(
                    |(at, failure)| StepCertificationError::RejectedLocusAdmission {
                        rejection: CertificateRejection { rule, at },
                        record,
                        failure,
                    },
                )?;
                Some((rule, at, record))
            }
            None => None,
        };
        Ok(Self {
            standing,
            rejected,
            output_owner,
            selection: None,
            entries: &[],
            cancel: None,
        })
    }

    /// The certificate standing of record `index` (0 the `Initial` record,
    /// `r + 1` row `r`'s).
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

/// Read only a query-bearing locus; other native loci remain unindexed.
#[implements("FR-146-AC-8")]
fn rejection_part(locus: &CertificateLocus) -> Option<&QueryPart> {
    match locus {
        CertificateLocus::Query { part } | CertificateLocus::ProofStep { part, .. } => Some(part),
        _ => None,
    }
}

/// The actual query encoded by this checked occurrence, independent of its
/// eventual position in any caller's result vector.
#[implements("FR-146-AC-3", "FR-146-AC-8")]
fn entry_part(entry: &StepSimulationEntry) -> QueryPart {
    match entry.record().obligation {
        StepObligation::Initial => QueryPart::Base,
        StepObligation::Step { ref row } => QueryPart::Step { row: Some(u64::from(row.index())) },
    }
}

/// The exact value layout requested for an Arc strong/weak header plus cause.
fn shared_cause_layout_bytes() -> usize {
    let header = std::alloc::Layout::new::<(
        std::sync::atomic::AtomicUsize,
        std::sync::atomic::AtomicUsize,
    )>();
    header
        .extend(std::alloc::Layout::new::<IncompleteCause>())
        .expect("Arc header and cause layout fits address space")
        .0
        .pad_to_align()
        .size()
}

/// The record of `part` among an `Initial` record and `rows` step records.
fn record_of(part: &QueryPart, rows: usize) -> Option<usize> {
    match part {
        QueryPart::Base => Some(0),
        QueryPart::Step { row: Some(row) } => usize::try_from(*row)
            .ok()
            .filter(|row| *row < rows)
            .map(|row| row + 1),
        QueryPart::Step { row: None } | QueryPart::Unrolling => None,
    }
}

/// FR-146: check `certificate` for the refinement's own nonempty checked
/// Initial and ordered step selection; absent proof leaves rows Uncertified.
/// # Errors
///
/// Returns the original physical native construction failure or typed replay
/// output-materialization refusal before publishing a terminal record; a
/// configured limit keeps its existing settlement rule.
#[implements("FR-146-AC-3", "FR-146-AC-7", "FR-146-AC-8", "FR-289-AC-3")]
pub fn certify_step_records<'r, 'p>(
    request: &'r RefinementSmtRequest<'p>,
    certificate: Option<&RefinementSmtCertificate>,
    limits: &CertificateCheckLimits,
    cancel: &'r Cancel,
    output_owner: OutputAdmission,
) -> Result<StepCertification<'r, 'p>, StepCertificationError> {
    let entries = request.package.checker_record().refinement_emitting(&request.refinement)
        .map(|(_, facts)| facts.step_simulations())
        .filter(|entries| !entries.is_empty())
        .ok_or(StepCertificationError::Selection)?;
    if !matches!(entries[0].record().obligation, StepObligation::Initial)
        || entries.iter().enumerate().skip(1).any(|(position, entry)| {
            entry_part(entry) != (QueryPart::Step { row: u64::try_from(position - 1).ok() })
        })
    {
        return Err(StepCertificationError::Selection);
    }
    let check = certificate
        .map(|certificate| check_refinement_smt_proof(request, certificate, limits, cancel));
    let rejected_record = check.as_ref().and_then(|check| check.as_ref().err())
        .and_then(|rejection| rejection_part(&rejection.at))
        .and_then(|part| entries.iter().position(|entry| entry_part(entry) == *part));
    let mut certification = StepCertification::from_check(
        check,
        rejected_record,
        output_owner,
    )?;
    certification.selection = Some(request);
    certification.entries = entries;
    certification.cancel = Some(cancel);
    Ok(certification)
}

#[cfg(test)]
mod rejection_admission_tests {
    use super::*;
    use filament_exact::CancelCause;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn shared_other_backend_result_keeps_its_original_terminal_handle() {
        let source = Arc::new(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }));
        let verdict = StepRecordVerdict::of_backend(TerminalValue::Shared(Arc::clone(&source)))
            .expect("an incomplete backend result is applicable to a step record");
        let StepRecordVerdict::SharedOther(retained) = verdict else {
            panic!("the other backend result retains its shared terminal handle")
        };
        let TerminalValue::Shared(retained_source) = &retained.0 else {
            panic!("the holder keeps the original shared terminal wrapper")
        };
        assert!(Arc::ptr_eq(&source, retained_source));

        let settled = settle_shared_other(retained);
        assert_eq!(settled.basis, SettlementBasis::Unavailable);
        assert_eq!(settled.truth, Truth::Unavailable);
        let TerminalValue::Shared(retained) = settled.value else {
            panic!("the step record preserves the shared terminal wrapper")
        };
        assert!(Arc::ptr_eq(&source, &retained));

        let source = Arc::new(TerminalValue::Inconclusive(
            InconclusiveCause::UndecidedSuccessor,
        ));
        let verdict = StepRecordVerdict::of_backend(TerminalValue::Shared(Arc::clone(&source)))
            .expect("an inconclusive backend result is applicable to a step record");
        let StepRecordVerdict::SharedOther(retained) = verdict else {
            panic!("the inconclusive result retains its shared terminal handle")
        };
        let settled = settle_shared_other(retained);
        assert_eq!(settled.basis, SettlementBasis::Unsettled);
        assert_eq!(settled.truth, Truth::Pending);
        let TerminalValue::Shared(retained) = settled.value else {
            panic!("the step record preserves the inconclusive shared wrapper")
        };
        assert!(Arc::ptr_eq(&source, &retained));
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn rejected_locus_admission_preserves_the_original_rejection_and_record() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });

        let error = StepCertification::of_check(
            Some(Err(CertificateRejection {
                rule: CertificateRule::ProofStepInvalid,
                at: CertificateLocus::ProofStep {
                    part: QueryPart::Step { row: Some(0) },
                    index: 7,
                },
            })),
            1,
            owner,
        )
        .expect_err("the zero-capacity owner cannot retain the rejected locus");

        let StepCertificationError::RejectedLocusAdmission {
            rejection, record, ..
        } = error
        else {
            panic!("the retention error preserves the native rejection")
        };
        assert_eq!(rejection.rule, CertificateRule::ProofStepInvalid);
        assert_eq!(record, Some(1));
        let CertificateLocus::ProofStep {
            part: QueryPart::Step { row: Some(0) },
            index: 7,
        } = rejection.at
        else {
            panic!("the original typed proof-step locus remains available")
        };
    }
}

/// A refinement's per-step simulation records and its safety half, settled.
#[derive(Debug)]
pub struct StepRecordsSettlement {
    /// The `Initial` record's settlement, then each row's in declaration order.
    pub records: Vec<StepSimulationSettlement>,
    /// The safety half (FSpec FR-468 "Settlement").
    pub safety: StepSafety,
    /// The one request owner used to fund the shared cause and subsequent
    /// per-row wire projection.
    pub output_owner: OutputAdmission,
}

/// The safety settlement, either a borrowed row from `records` or an
/// independent rule result that has no corresponding step row.
#[derive(Debug)]
pub enum StepSafety {
    /// The safety value is the row at this index in `StepRecordsSettlement::records`.
    Record(usize),
    /// The safety rule produced its own terminal value.
    Settlement(Box<StepSimulationSettlement>),
}

impl StepRecordsSettlement {
    /// The safety value, borrowing the row when it is already retained in `records`.
    pub fn safety(&self) -> &StepSimulationSettlement {
        match &self.safety {
            StepSafety::Record(index) => &self.records[*index],
            StepSafety::Settlement(value) => value.as_ref(),
        }
    }
}

/// FR-146 and FSpec FR-468: settle each record of `verdicts` (the `Initial`
/// record's, then each row's in declaration order) under `certification`, and
/// the safety half from them and `hypotheses` (each invariant clause's node
/// and its item's result, in the records' `hypotheses` order). A
/// counterexample to the `Initial` record settles `refuted` only when
/// `replay_initial` (FR-145) reproduces it.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::model_check::step_safety::{settle_step_records, StepCertification, StepRecordVerdict};
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42", "FR-1051-AC-44")]
/// fn callback(verdicts: Vec<StepRecordVerdict>, certification: StepCertification<'_, '_>) {
///     let _ = settle_step_records(verdicts, certification, &[], || unreachable!());
/// }
/// ```
/// # Errors
///
/// Returns the original physical native construction failure before publishing
/// a terminal record; a configured limit keeps its existing settlement rule.
#[implements("FR-146-AC-8")]
#[implements("FR-1051-AC-42", "FR-1051-AC-44")]
#[implements("FR-1051-AC-43")]
pub fn settle_step_records(
    verdicts: Vec<StepRecordVerdict>,
    mut certification: StepCertification,
    hypotheses: &[(NodeKey, TerminalValue)],
    replay_initial: Option<InitialRefinementReplay<'_>>,
) -> Result<
    StepRecordsSettlement,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let counterexamples: Vec<bool> = verdicts
        .iter()
        .map(|verdict| matches!(verdict, StepRecordVerdict::Counterexample))
        .collect();
    let records: Vec<_> = verdicts
        .into_iter()
        .enumerate()
        .map(|(index, verdict)| match verdict {
            StepRecordVerdict::SharedOther(original) => settle_shared_other(original),
            verdict => settle_step_simulation(match verdict {
                StepRecordVerdict::NoCandidate => StepBackendOutcome::NoCandidate,
                StepRecordVerdict::Holds => StepBackendOutcome::Holds {
                    certificate: certification.certificate(index),
                },
                StepRecordVerdict::Counterexample => StepBackendOutcome::Counterexample,
                StepRecordVerdict::Other(other) => StepBackendOutcome::Other(other),
                StepRecordVerdict::SharedOther(_) => {
                    unreachable!("shared values are settled before backend conversion")
                }
            }),
        })
        .collect();
    let safety = safety_of(
        &records,
        &counterexamples,
        &mut certification,
        hypotheses,
        replay_initial,
    )?;
    Ok(StepRecordsSettlement {
        records,
        safety,
        output_owner: certification.output_owner,
    })
}

#[implements("FSpec-FR-331-AC-87")]
fn settle_shared_other(original: SharedOtherBackendResult) -> StepSimulationSettlement {
    let value = original.0;
    let (basis, truth) = match value.native_value() {
        TerminalValue::ProofView(_) => {
            let Some((_, _effective_certification)) = value.proof_view() else {
                unreachable!("a native proof view exposes its effective proof")
            };
            (SettlementBasis::DecisiveWitness, Truth::Satisfied)
        }
        TerminalValue::Inconclusive(_) => (SettlementBasis::Unsettled, Truth::Pending),
        TerminalValue::Incomplete(_)
        | TerminalValue::IncompleteShared(_)
        | TerminalValue::Unsupported(_)
        | TerminalValue::Failed
        | TerminalValue::SpillStorageFailed(_)
        | TerminalValue::ToolFailed(_) => (SettlementBasis::Unavailable, Truth::Unavailable),
        TerminalValue::Proved { .. }
        | TerminalValue::Refuted
        | TerminalValue::Tested
        | TerminalValue::Measured(_)
        | TerminalValue::Declined { .. } => {
            unreachable!("only other backend results use shared-other settlement")
        }
        TerminalValue::Shared(_) => unreachable!("native_value resolves shared wrappers"),
    };
    StepSimulationSettlement {
        value,
        basis,
        truth,
    }
}

/// The settlement of `row`.
fn settled(row: Row) -> StepSimulationSettlement {
    StepSimulationSettlement {
        value: row.value,
        basis: row.basis,
        truth: row.truth,
    }
}

/// FSpec FR-468's rules, the first that applies in rule order whatever the
/// position of the queries that trigger them: an initial counterexample, a
/// hypothesis item not `proved`, a step counterexample, a certificate shown
/// wrong, then another backend result (no candidate, and a certificate
/// check that stopped or faulted, included), then the proof. Within a rule
/// the first query triggering it wins: the initial query, the hypothesis
/// items, then the step rows in declaration order.
#[implements("FR-146-AC-8")]
#[implements("FR-1051-AC-43")]
fn safety_of(
    records: &[StepSimulationSettlement],
    counterexamples: &[bool],
    certification: &mut StepCertification,
    hypotheses: &[(NodeKey, TerminalValue)],
    replay_initial: Option<InitialRefinementReplay<'_>>,
) -> Result<
    StepSafety,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    if let Some(row) = decisive_row(
        records,
        counterexamples,
        certification,
        hypotheses,
        replay_initial,
    )? {
        return Ok(StepSafety::Settlement(Box::new(settled(row))));
    }
    // Every rule before it has passed, so a record that is not `proved` is
    // another result: no candidate, a backend's other result, or a
    // certificate check that a limit stopped or that faulted.
    Ok(
        match records
            .iter()
            .position(|record| record.value.proof_view().is_none())
        {
            Some(index) => StepSafety::Record(index),
            None => StepSafety::Settlement(Box::new(settled(proof_row(records, hypotheses)))),
        },
    )
}

/// The first of FR-468's rules before "Other backend results" that applies.
#[implements("FR-1051-AC-44")]
#[implements("FR-1051-AC-43")]
fn decisive_row(
    records: &[StepSimulationSettlement],
    counterexamples: &[bool],
    certification: &mut StepCertification,
    hypotheses: &[(NodeKey, TerminalValue)],
    replay_initial: Option<InitialRefinementReplay<'_>>,
) -> Result<
    Option<Row>,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    if counterexamples.first().copied().unwrap_or(false) {
        let replayed = match (certification.selection, certification.cancel, replay_initial) {
            (Some(request), Some(cancel), Some(candidate))
                if candidate.record == 0 && matches!(candidate.query, QueryPart::Base)
                    && records.first().is_some() => {
                fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(request, candidate.initial, candidate.payload, cancel, &mut certification.output_owner)
            }
            _ => Ok(RefinementTraceSettlement::Inconclusive(
                initial_no_value_cause(),
            )),
        };
        return Ok(Some(match replayed {
            Ok(RefinementTraceSettlement::Reproduced { failure: fsl_replay_base::model_check::counterexample::RefinementFailure::InitialNotAbstract { .. }, .. }) => {
                row_refuted(SettlementBasis::DecisiveCounterexample)
            }
            Ok(RefinementTraceSettlement::Reproduced { .. }) => row_inconclusive(InconclusiveCause::ReplayParity(
                initial_no_value_cause(),
            )),
            Ok(RefinementTraceSettlement::Inconclusive(cause)) => {
                row_inconclusive(InconclusiveCause::ReplayParity(cause))
            }
            Ok(RefinementTraceSettlement::Stopped(reached)) => {
                row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached))
            }
            Err(ReplayRefusal::Cancelled(source)) => {
                row_stopped_run(IncompleteCause::Cancelled { source }, None)
            }
            Err(refusal) => row_refused(refusal)?,
        }));
    }
    if let Some((hypothesis, result)) = hypotheses
        .iter()
        .map(|(hypothesis, value)| (hypothesis, ItemLabel::of(value)))
        .find(|(_, result)| *result != ItemLabel::Proved)
    {
        return Ok(Some(row_inconclusive(
            InconclusiveCause::HypothesesNotEstablished {
                hypothesis: hypothesis.clone(),
                result,
            },
        )));
    }
    if counterexamples
        .iter()
        .skip(1)
        .any(|is_counterexample| *is_counterexample)
    {
        return Ok(Some(row_inconclusive(
            InconclusiveCause::InductionNotClosed {
                depth: STEP_INDUCTION_DEPTH,
            },
        )));
    }
    if let Some((rule, at, _)) = &certification.rejected {
        return Ok(Some(row_inconclusive(
            InconclusiveCause::CertificateRejected {
                rule: *rule,
                at: at.clone(),
            },
        )));
    }
    Ok(None)
}

fn initial_no_value_cause() -> fsl_replay_base::result::DisagreementCause {
    use filament_semantic_value::catalog::Category;
    use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
    DisagreementCause::NoValue {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Incomplete),
    }
}

/// The proof: `Certified` only when every record and hypothesis item is.
fn proof_row(records: &[StepSimulationSettlement], hypotheses: &[(NodeKey, TerminalValue)]) -> Row {
    let certified = records
        .iter()
        .map(|record| &record.value)
        .chain(hypotheses.iter().map(|(_, value)| value))
        .all(|value| {
            value
                .proof_view()
                .is_some_and(|(_, certification)| certification == Certification::Certified)
        });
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
