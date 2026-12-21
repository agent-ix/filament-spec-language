// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-146 (ADR-020 RE-2, ADR-018 PC-6, V-3, V-6, V-8): the settlement of a
//! per-step simulation record's SMT outcome.
//!
//! An RE-2 record never settles `refuted`: a counterexample may start from an
//! unreachable pre-state, so only an explicit-state replay (FR-145) can
//! refute a refinement. A backend counterexample settles
//! `Inconclusive(InductionNotClosed{depth: 1})`; a holding obligation settles
//! `Proved{Inductive{depth: 1}}` with basis `decisive-witness`; a record no
//! candidate settles is `unsupported` (V-8).

use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
use fsl_replay_base::proof_result::verdict_label::Truth;
use crate::settling::{settled_record, SettledEvidence};
use crate::TerminalRecord;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis,
    SharedCertificateLocus, SharedOutput, TerminalValue, UnavailabilityCause,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_foundation::{BackendId, RequestIndex};

/// The induction depth of a per-step simulation record (ADR-020 RE-2).
pub const STEP_INDUCTION_DEPTH: u64 = 1;

/// What the core's checker (FR-314) made of a backend's proof certificate.
#[derive(Debug)]
pub enum BackendCertificate {
    /// The backend supplied none.
    Absent,
    /// The backend supplied one the core could not verify.
    Unverifiable,
    /// The core verified it.
    Verified,
    /// The core checked it and it is wrong (ADR-018 PC-2, PC-6): the failing
    /// rule and where it failed. The record never settles `proved`.
    Rejected {
        /// The check rule that failed.
        rule: CertificateRule,
        /// The original typed locus shared with aggregate rejection output.
        at: SharedCertificateLocus,
    },
    /// A request-funded cause shared by repeated stopped records.
    StoppedShared(SharedOutput<IncompleteCause>),
    /// The check faulted (FR-314 `Fault`): the record settles `failed`.
    Fault,
}

/// What the SMT backend returned for one per-step simulation record.
#[derive(Debug)]
pub enum StepBackendOutcome {
    /// No candidate backend settled the record (V-8).
    NoCandidate,
    /// The obligation holds.
    Holds {
        /// The backend's proof certificate, as the core checked it.
        certificate: BackendCertificate,
    },
    /// The backend found a counterexample: a pre-state the invariants may
    /// not reach.
    Counterexample,
    /// The backend settled the obligation neither way (FSpec FR-468 "Other
    /// backend results").
    Other(OtherBackendResult),
}

/// A backend result for a per-step simulation record that neither holds nor
/// fails: FSpec FR-468 "Other backend results". The record takes the result
/// FR-331 records for it.
#[derive(Debug)]
pub enum OtherBackendResult {
    /// A terminal value shared by request-funded source retention.
    Shared(SharedOutput<TerminalValue>),
    /// `inconclusive`, such as a solver `unknown` (`solver-inconclusive`).
    Inconclusive(InconclusiveCause),
    /// `incomplete`: a timeout, a limit or a cancellation.
    Incomplete(IncompleteCause),
    /// An incomplete cause shared by sibling request-funded results.
    IncompleteShared(SharedOutput<IncompleteCause>),
    /// `unsupported`: a missing solver or tool.
    Unsupported(UnavailabilityCause),
    /// `failed`: a backend fault.
    Failed,
}

/// One per-step simulation record, settled.
///
/// A caller cannot promote its own backend certificate or overwrite a row.
///
/// ```compile_fail,E0603
/// use fsl_replay_settle::model_check::step_settle::{
///     settle_step_simulation, BackendCertificate, StepBackendOutcome,
/// };
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-7", "FR-146-AC-8")]
/// fn caller_verified() {
///     let _ = settle_step_simulation(StepBackendOutcome::Holds {
///         certificate: BackendCertificate::Verified,
///     });
/// }
/// ```
///
/// Aggregate Initial replay is not a reusable per-query terminal issuer.
///
/// ```compile_fail,E0624
/// use fsl_replay_settle::model_check::step_settle::StepSimulationSettlement;
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-8")]
/// fn reseal(aggregate: StepSimulationSettlement) {
///     let _ = aggregate.into_terminal(RequestIndex::new(0), BackendId::new("caller"));
/// }
/// ```
#[derive(Debug)]
pub struct StepSimulationSettlement {
    /// The terminal value.
    pub(crate) value: TerminalValue,
    /// Its FSpec FR-243 basis.
    pub(crate) basis: SettlementBasis,
    /// The truth.
    pub(crate) truth: Truth,
}

impl StepSimulationSettlement {
    /// Borrow the settled value without permitting replacement.
    pub fn value(&self) -> &TerminalValue {
        &self.value
    }

    /// The stored basis of this row or aggregate result.
    pub fn basis(&self) -> SettlementBasis {
        self.basis
    }

    /// The stored truth of this row or aggregate result.
    pub fn truth(&self) -> Truth {
        self.truth
    }

    /// The FR-331 terminal record of this settlement for the per-step
    /// simulation record at `request_index`, which `backend` settled. A
    /// per-step record never settles `refuted`, so it carries no replay.
    pub(crate) fn into_terminal(self, request_index: RequestIndex, backend: BackendId) -> TerminalRecord {
        settled_record(
            request_index,
            backend,
            self.value,
            SettledEvidence::default(),
        )
    }
}

/// FR-146: settle `outcome` as one terminal value. Never `Refuted`.
pub(crate) fn settle_step_simulation(outcome: StepBackendOutcome) -> StepSimulationSettlement {
    match outcome {
        StepBackendOutcome::Holds { certificate } => match certificate {
            BackendCertificate::StoppedShared(cause) => {
                unavailable(TerminalValue::IncompleteShared(cause))
            }
            BackendCertificate::Fault => unavailable(TerminalValue::Failed),
            BackendCertificate::Rejected { rule, at } => StepSimulationSettlement {
                value: TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                    rule,
                    at,
                }),
                basis: SettlementBasis::Unsettled,
                truth: Truth::Pending,
            },
            BackendCertificate::Verified => StepSimulationSettlement {
                value: TerminalValue::Proved {
                    basis: ProofBasis::Inductive {
                        depth: STEP_INDUCTION_DEPTH,
                    },
                    certification: Certification::Certified,
                },
                basis: SettlementBasis::DecisiveWitness,
                truth: Truth::Satisfied,
            },
            BackendCertificate::Absent | BackendCertificate::Unverifiable => {
                StepSimulationSettlement {
                    value: TerminalValue::Proved {
                        basis: ProofBasis::Inductive {
                            depth: STEP_INDUCTION_DEPTH,
                        },
                        certification: Certification::Uncertified,
                    },
                    basis: SettlementBasis::DecisiveWitness,
                    truth: Truth::Satisfied,
                }
            }
        },
        StepBackendOutcome::Counterexample => StepSimulationSettlement {
            value: TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed {
                depth: STEP_INDUCTION_DEPTH,
            }),
            basis: SettlementBasis::Unsettled,
            truth: Truth::Pending,
        },
        StepBackendOutcome::NoCandidate => StepSimulationSettlement {
            value: TerminalValue::Unsupported(UnavailabilityCause::BackendAbsent),
            basis: SettlementBasis::Unavailable,
            truth: Truth::Unavailable,
        },
        StepBackendOutcome::Other(other) => match other {
            OtherBackendResult::Inconclusive(cause) => StepSimulationSettlement {
                value: TerminalValue::Inconclusive(cause),
                basis: SettlementBasis::Unsettled,
                truth: Truth::Pending,
            },
            OtherBackendResult::Incomplete(cause) => unavailable(TerminalValue::Incomplete(cause)),
            OtherBackendResult::Shared(value) => unavailable(TerminalValue::Shared(value)),
            OtherBackendResult::IncompleteShared(cause) => {
                unavailable(TerminalValue::IncompleteShared(cause))
            }
            OtherBackendResult::Unsupported(cause) => {
                unavailable(TerminalValue::Unsupported(cause))
            }
            OtherBackendResult::Failed => unavailable(TerminalValue::Failed),
        },
    }
}

/// `value`, which settles no truth.
fn unavailable(value: TerminalValue) -> StepSimulationSettlement {
    StepSimulationSettlement {
        value,
        basis: SettlementBasis::Unavailable,
        truth: Truth::Unavailable,
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;
    use fsl_replay_base::proof_result::certificate_locus::CertificateLocus;

    /// TC-551 step 4, settlement only: a holding obligation settles
    /// `Proved{Inductive{1}}`, `Certified` only on a verified certificate.
    #[trace("TC-551", "FR-146-AC-7")]
    #[test]
    fn a_holding_record_settles_proved_with_the_certificates_standing() {
        for (certificate, certification) in [
            (BackendCertificate::Absent, Certification::Uncertified),
            (BackendCertificate::Unverifiable, Certification::Uncertified),
            (BackendCertificate::Verified, Certification::Certified),
        ] {
            let settled = settle_step_simulation(StepBackendOutcome::Holds { certificate });
            assert!(matches!(
                &settled.value,
                TerminalValue::Proved {
                    basis: ProofBasis::Inductive { depth: 1 },
                    certification: actual,
                } if *actual == certification
            ));
            assert_eq!(settled.basis, SettlementBasis::DecisiveWitness);
            assert_eq!(settled.truth, Truth::Satisfied);
        }
    }

    /// TC-551 step 4, settlement only: a counterexample settles
    /// `Inconclusive(InductionNotClosed{1})`, never `refuted`; no candidate
    /// settles `unsupported`.
    #[trace("TC-551")]
    #[test]
    fn a_counterexample_is_inconclusive_and_no_candidate_is_unsupported() {
        let failed = settle_step_simulation(StepBackendOutcome::Counterexample);
        assert!(matches!(
            &failed.value,
            TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
        ));
        assert_eq!(failed.basis, SettlementBasis::Unsettled);
        assert!(!matches!(&failed.value, TerminalValue::Refuted));
        let none = settle_step_simulation(StepBackendOutcome::NoCandidate);
        assert!(matches!(
            &none.value,
            TerminalValue::Unsupported(UnavailabilityCause::BackendAbsent)
        ));
        assert_eq!(none.truth, Truth::Unavailable);
    }

    /// ADR-018 PC-2: a certificate the core shows wrong never settles
    /// `proved`.
    #[trace("TC-551", "FR-146-AC-7")]
    #[test]
    fn a_rejected_certificate_settles_inconclusive_never_proved() {
        let locus = CertificateLocus::Query {
            part: fsl_replay_base::proof_result::certificate_locus::QueryPart::Step { row: None },
        };
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1,
                output_bytes: u64::try_from(SharedCertificateLocus::fixture_retained_bytes())
                    .expect("the shared locus layout fits the test owner"),
            },
        );
        let at = SharedCertificateLocus::try_new(locus, &mut owner)
            .expect("the test owner admits the shared locus");
        let settled = settle_step_simulation(StepBackendOutcome::Holds {
            certificate: BackendCertificate::Rejected {
                rule: CertificateRule::QueryMismatch,
                at: at.clone(),
            },
        });
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule,
            at: actual,
        }) = &settled.value
        else {
            panic!("a rejected certificate settles inconclusive");
        };
        assert_eq!(*rule, CertificateRule::QueryMismatch);
        assert!(std::ptr::eq(actual.as_locus(), at.as_locus()));
        assert_eq!(settled.basis, SettlementBasis::Unsettled);
        assert_eq!(settled.truth, Truth::Pending);
    }
}
