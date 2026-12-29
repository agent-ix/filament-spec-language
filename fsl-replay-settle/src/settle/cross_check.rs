// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-290's SMT row: settle the SMT backend's result beside its independent
//! cross-check, row for row with FSpec FR-349's cross-check table. The
//! backend runs both solvers; this module settles what they reported.

use crate::settling::cross_check_disagreement;
use crate::settling::{refuted_record, set_cross_check, settled_record, SettledEvidence};
use crate::CrossCheckRefused;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::cross_check_vocabulary::{
    CrossCheck, CrossCheckRefusal, CrossCheckRun, CrossCheckVerdict,
};
use ix_trace_rs::implements;

use crate::model_check::settle::SmtProofSettlement;
use crate::TerminalRecord;
use fsl_replay_base::proof_result::{Certification, InconclusiveCause, ProofBasis, TerminalValue};

/// FR-290's table applied to a terminal record: the SMT backend's settlement
/// of one item, settled beside its independent cross-check.
pub trait TerminalRecordCrossCheck: Sized {
    /// A temporal SMT proof accepted by FR-314's certificate checker.
    ///
    /// A record is produced only from the matching certified settlement;
    /// callers cannot label an uncertified result as an accepted SMT proof.
    ///
    /// # Errors
    ///
    /// [`CrossCheckRefused`] retains the original terminal record when the
    /// settlement is not a certified SMT proof or its cross-check is refused.
    fn proved_by_smt_proof(
        request_index: RequestIndex,
        backend: BackendId,
        settlement: SmtProofSettlement,
    ) -> Result<Self, Box<CrossCheckRefused>>;

    /// The record of the SMT backend's proof settlement: its value, with the
    /// certification FR-314's check alone gave it, under `backend`.
    ///
    /// # Errors
    ///
    /// [`CrossCheckRefused`] when the handed cross-check is refused.
    fn from_smt_settlement(
        request_index: RequestIndex,
        backend: BackendId,
        settlement: SmtProofSettlement,
    ) -> Result<Self, Box<CrossCheckRefused>>;

    /// This record, the SMT backend's own settlement of one item, settled
    /// beside its cross-check by FR-290's table.
    ///
    /// With no cross-check the value stands and the record keeps the absence
    /// warning. A certified proof stands whatever the verdict and records it;
    /// an uncertified proof stands only on `proved`. A refutation or an
    /// inconclusive result stands only on the same verdict, with no
    /// `cross_check`. Every other pair is `inconclusive` with
    /// [`InconclusiveCause::CrossCheckDisagreement`], and carries none of the
    /// primary result's evidence.
    ///
    /// # Errors
    ///
    /// [`CrossCheckRefused`] for an unnamed tool, for a verdict beside a
    /// proof FSpec FR-331 gives no `cross_check`, and for a verdict beside a
    /// result the table has no row for. It returns the record unchanged:
    /// FSpec FR-331 gives each item exactly one terminal record, so a
    /// refused cross-check never costs the settlement.
    fn with_cross_check(self, run: CrossCheckRun) -> Result<Self, Box<CrossCheckRefused>>;
}

impl TerminalRecordCrossCheck for TerminalRecord {
    #[implements("FR-290-AC-16")]
    fn proved_by_smt_proof(
        request_index: RequestIndex,
        backend: BackendId,
        settlement: SmtProofSettlement,
    ) -> Result<Self, Box<CrossCheckRefused>> {
        let certified = settlement.checker()
            == Some(fsl_replay_base::proof_result::verdict_label::CertificateChecker::SmtProof)
            && matches!(
                settlement.value(),
                TerminalValue::Proved {
                    certification: Certification::Certified,
                    ..
                }
            );
        if certified {
            return Self::from_smt_settlement(request_index, backend, settlement);
        }
        let (value, _, _, _) = settlement.into_parts();
        Err(Box::new(CrossCheckRefused {
            refusal: CrossCheckRefusal::NotAnSmtProof,
            record: settled_record(request_index, backend, value, SettledEvidence::default()),
        }))
    }

    #[implements("FR-290-AC-16", "FR-290-AC-17")]
    fn from_smt_settlement(
        request_index: RequestIndex,
        backend: BackendId,
        settlement: SmtProofSettlement,
    ) -> Result<Self, Box<CrossCheckRefused>> {
        let (value, _, _, cross_check) = settlement.into_parts();
        let record = if matches!(value.native_value(), TerminalValue::Refuted) {
            refuted_record(request_index, backend, None)
        } else {
            settled_record(request_index, backend, value, SettledEvidence::default())
        };
        settled_beside_handed_cross_check(record, cross_check)
    }

    #[implements("FR-290-AC-16")]
    fn with_cross_check(self, run: CrossCheckRun) -> Result<Self, Box<CrossCheckRefused>> {
        settle_beside(self, run)
    }
}

/// FR-290's table applied to the cross-check the handoff carried;
/// nothing handed leaves the record as it was.
///
/// # Errors
///
/// [`CrossCheckRefused`] when the table refuses the handed run (an
/// unnamed tool, or no row for the result). The refusal surfaces to the
/// caller, with the settlement as it was in `record`, so the absence or
/// verdict is never lost without a trace; FSpec FR-331's one record per
/// item stays the caller's to settle.
#[implements("FR-290-AC-16", "FR-290-AC-17")]
fn settled_beside_handed_cross_check(
    record: TerminalRecord,
    cross_check: Option<CrossCheckRun>,
) -> Result<TerminalRecord, Box<CrossCheckRefused>> {
    match cross_check {
        Some(run) => settle_beside(record, run),
        None => Ok(record),
    }
}

#[implements("FR-290-AC-16", "FR-226-AC-6", "FR-529-AC-12", "FSpec-FR-492-AC-8")]
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-82")]
fn settle_beside(
    mut record: TerminalRecord,
    run: CrossCheckRun,
) -> Result<TerminalRecord, Box<CrossCheckRefused>> {
    let (CrossCheckRun::Ran(CrossCheck { tool, .. }) | CrossCheckRun::Absent { tool }) = &run;
    if tool.is_empty() {
        return Err(Box::new(CrossCheckRefused {
            refusal: CrossCheckRefusal::EmptyTool,
            record,
        }));
    }
    let check = match run {
        CrossCheckRun::Ran(check) => check,
        CrossCheckRun::Absent { tool } => {
            set_cross_check(&mut record, CrossCheckRun::Absent { tool });
            return Ok(record);
        }
    };
    if matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
    ) {
        if check.verdict != CrossCheckVerdict::Proved {
            set_cross_check(&mut record, CrossCheckRun::Ran(check));
        }
        return Ok(record);
    }
    let primary = match record.value() {
        TerminalValue::Shared(_) => unreachable!("native_value resolves shared storage"),
        TerminalValue::Proved { .. } | TerminalValue::ProofView(_) => {
            let (basis, _) = record.value().proof_view().expect("the value is a proof");
            if matches!(
                basis,
                ProofBasis::BoundedComplete { .. } | ProofBasis::Inductive { .. }
            ) {
                CrossCheckVerdict::Proved
            } else {
                return Err(Box::new(CrossCheckRefused {
                    refusal: CrossCheckRefusal::NotAnSmtProof,
                    record,
                }));
            }
        }
        TerminalValue::Refuted => CrossCheckVerdict::Refuted,
        // FSpec FR-349-AC-8: any other cvc5 result keeps its settlement
        // beside each Z3 verdict, with no `cross_check` and no refusal; a
        // `replay-parity` the core settled keeps its own cause whatever
        // Z3 says.
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
        | TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(_))
        | TerminalValue::Declined { .. }
        | TerminalValue::Unsupported(_)
        | TerminalValue::Incomplete(_)
        | TerminalValue::IncompleteShared(_)
        | TerminalValue::Failed
        | TerminalValue::SpillStorageFailed(_)
        | TerminalValue::ToolFailed(_) => return Ok(record),
        TerminalValue::Inconclusive(_) => CrossCheckVerdict::Inconclusive,
        TerminalValue::Tested
        | TerminalValue::Measured(_)
        | TerminalValue::Computed(_)
        | TerminalValue::CheckedStationary { .. } => {
            return Err(Box::new(CrossCheckRefused {
                refusal: CrossCheckRefusal::NoTableRow,
                record,
            }));
        }
    };
    let certified = record
        .value()
        .proof_view()
        .is_some_and(|(_, certification)| certification == Certification::Certified);
    if certified || check.verdict == primary {
        if primary == CrossCheckVerdict::Proved {
            set_cross_check(&mut record, CrossCheckRun::Ran(check));
        }
        return Ok(record);
    }
    let disagreement = InconclusiveCause::CrossCheckDisagreement {
        tool: check.tool,
        primary,
        cross_check: check.verdict,
    };
    Ok(cross_check_disagreement(record, disagreement))
}

#[cfg(test)]
mod shared_value_tests {
    use super::*;
    use filament_exact::{StorageBudget, StorageClass};
    use filament_semantic_value::catalog::Category;
    use fsl_replay_base::proof_result::certificate_locus::{CertificateLocus, QueryPart};
    use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
    use fsl_replay_base::proof_result::settling::storage_value;
    use fsl_replay_base::proof_result::{RetainedOutput, SharedCertificateLocus};
    use fsl_replay_base::result::ReplayResultVerdict;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[trace("FR-290-AC-16", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_replay_parity_keeps_its_native_source_beside_every_verdict() {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = StorageBudget::new(StorageClass::Retained, 65_536);
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            let native = TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                fsl_replay_base::result::DisagreementCause::NoValue {
                    proved: ReplayResultVerdict::from_category(Category::Violation),
                    replayed: ReplayResultVerdict::from_category(Category::Inconclusive),
                },
            ));
            let (original, value) = native.try_split_for_retention(bounds, &storage).unwrap();
            let TerminalValue::Shared(original) = original else {
                panic!("the fixture must exercise admitted shared native storage");
            };
            let retained_bytes = storage.live();
            let record = settled_record(
                RequestIndex::new(7),
                BackendId::new("cvc5"),
                value,
                SettledEvidence::default(),
            )
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".into(),
                verdict,
            }))
            .unwrap();
            let TerminalValue::Shared(actual) = storage_value(&record) else {
                panic!("replay parity must keep the original retained storage");
            };
            assert!(Arc::ptr_eq(actual, &original));
            assert!(std::ptr::eq(record.value(), original.native_value()));
            assert!(matches!(
                record.value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ));
            assert_eq!(record.request_index(), RequestIndex::new(7));
            assert_eq!(record.backend(), Some(&BackendId::new("cvc5")));
            assert!(record.cross_check().is_none());
            assert_eq!(storage.live(), retained_bytes);
        }
    }

    #[trace("FR-290-AC-16", "FR-289-AC-12", "FSpec-FR-331-AC-87")]
    #[test]
    fn retained_refinement_parity_keeps_its_source_at_both_consumers() {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = StorageBudget::new(StorageClass::Retained, 65_536);
        let retained = crate::model_check::refinement_settle::RetainedRefinementTraceSettlement::try_retain(
            fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement::Inconclusive(fsl_replay_base::result::DisagreementCause::NoValue {
                proved: ReplayResultVerdict::from_category(Category::Violation),
                replayed: ReplayResultVerdict::from_category(Category::Inconclusive),
            }),
            bounds,
            &storage,
        )
        .unwrap();
        let fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement::Inconclusive(original) =
            retained.borrowed_settlement()
        else {
            panic!("the fixture retains a native parity disagreement");
        };
        let retained_bytes = storage.live();
        let refused = TerminalRecord::from_plugin_inconclusive(
            RequestIndex::new(7),
            BackendId::new("plugin"),
            InconclusiveCause::RetainedRefinementReplayParity(
                retained.replay_parity_handle().unwrap(),
            ),
        )
        .unwrap_err();
        assert_eq!(
            refused.refusal,
            fsl_replay_base::proof_result::PluginResultRefusal::FslOnlyCause(
                fsl_replay_base::proof_result::FslOnlyCause::ReplayParity
            )
        );
        let InconclusiveCause::RetainedRefinementReplayParity(returned) = refused.original else {
            panic!("plugin refusal must return its original retained parity cause");
        };
        assert!(std::ptr::eq(returned.cause(), original));
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            let record = settled_record(
                RequestIndex::new(7),
                BackendId::new("cvc5"),
                TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(
                    retained.replay_parity_handle().unwrap(),
                )),
                SettledEvidence::default(),
            )
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".into(),
                verdict,
            }))
            .unwrap();
            let TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(
                actual,
            )) = record.value()
            else {
                panic!("every cross-check verdict must preserve retained replay parity");
            };
            assert!(std::ptr::eq(actual.cause(), original));
            assert_eq!(record.request_index(), RequestIndex::new(7));
            assert_eq!(record.backend(), Some(&BackendId::new("cvc5")));
            assert!(record.cross_check().is_none());
            assert_eq!(storage.live(), retained_bytes);
        }
    }

    #[trace("FR-290-AC-16", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_certificate_rejection_keeps_its_native_table_row() {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = StorageBudget::new(StorageClass::Retained, 65_536);
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            let at = SharedCertificateLocus::try_new(
                CertificateLocus::Query {
                    part: QueryPart::Unrolling,
                },
                bounds,
                &storage,
            )
            .unwrap();
            let native = TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule: CertificateRule::ShapeMismatch,
                at,
            });
            // The locus already has a shared handle, so splitting can keep
            // the row inline. Retain the entire row to test shared settlement.
            let original = RetainedOutput::admit(native, bounds, &storage).unwrap();
            let value = TerminalValue::Shared(Arc::clone(&original));
            let retained_bytes = storage.live();
            let record = settled_record(
                RequestIndex::new(9),
                BackendId::new("cvc5"),
                value,
                SettledEvidence::default(),
            )
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".into(),
                verdict,
            }))
            .unwrap();
            let TerminalValue::Shared(actual) = storage_value(&record) else {
                panic!("certificate rejection must keep the original retained storage");
            };
            assert!(Arc::ptr_eq(actual, &original));
            assert!(std::ptr::eq(record.value(), original.native_value()));
            assert_eq!(record.request_index(), RequestIndex::new(9));
            assert_eq!(record.backend(), Some(&BackendId::new("cvc5")));
            assert_eq!(
                record.cross_check().map(|check| check.verdict),
                (verdict != CrossCheckVerdict::Proved).then_some(verdict)
            );
            assert_eq!(storage.live(), retained_bytes);
        }
    }
}

#[cfg(test)]
mod proof_view_tests {
    use super::*;
    use filament_exact::{StorageBudget, StorageClass};
    use fsl_replay_base::proof_result::RetainedOutput;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-290-AC-16", "FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn byte_read_proof_cross_check_uses_effective_certification() {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = StorageBudget::new(StorageClass::Retained, 65_536);
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            let value = TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 5 },
                certification: Certification::Certified,
            };
            let original = RetainedOutput::admit(value, bounds, &storage).unwrap();
            let original_basis = std::ptr::from_ref(original.proof_basis().unwrap());
            let value = TerminalValue::Shared(Arc::clone(&original)).cap_certification_from_bytes();
            assert_eq!(value.certification(), Some(Certification::Uncertified));
            assert_eq!(original.certification(), Some(Certification::Certified));
            assert!(matches!(
                original.proof_basis(),
                Some(ProofBasis::BoundedComplete { depth: 5 })
            ));
            let retained_bytes = storage.live();
            let record = settled_record(
                RequestIndex::new(7),
                BackendId::new("cvc5"),
                value,
                SettledEvidence::default(),
            )
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".into(),
                verdict,
            }))
            .unwrap();
            assert_eq!(record.request_index(), RequestIndex::new(7));
            assert_eq!(record.backend(), Some(&BackendId::new("cvc5")));
            if verdict == CrossCheckVerdict::Proved {
                assert_eq!(
                    record.value().certification(),
                    Some(Certification::Uncertified)
                );
                assert_eq!(
                    std::ptr::from_ref(record.value().proof_basis().unwrap()),
                    original_basis
                );
                assert_eq!(record.cross_check().unwrap().verdict, verdict);
            } else {
                assert!(
                    matches!(record.value(), TerminalValue::Inconclusive(InconclusiveCause::CrossCheckDisagreement {
                    primary: CrossCheckVerdict::Proved, cross_check, tool,
                }) if *cross_check == verdict && tool == "z3")
                );
            }
            assert_eq!(storage.live(), retained_bytes);
        }
    }
}
