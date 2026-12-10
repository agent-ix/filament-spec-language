// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-290's SMT row: settle the SMT backend's result beside its independent
//! cross-check, row for row with FSpec FR-349's cross-check table. The
//! backend runs both solvers; this module settles what they reported.

use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::{Certification, InconclusiveCause, ProofBasis, TerminalRecord, TerminalValue};
use crate::shared_wire::TransitionIdentity;
use crate::SmtProofSettlement;

/// A solver's result for the shared SMT query, in FSpec FR-331's spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CrossCheckVerdict {
    /// The query's claim holds.
    Proved,
    /// A counterexample exists.
    Refuted,
    /// The solver did not decide.
    Inconclusive,
}

/// The independent SMT cross-check tool FR-290's SMT row settles beside.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SmtCrossCheckTool {
    /// The Z3 solver.
    Z3,
}

impl SmtCrossCheckTool {
    /// The tool's name in a cross-check report.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Z3 => "z3",
        }
    }

    /// The tool a reported `name` names; `None` for any other tool.
    #[implements("FR-290-AC-16")]
    #[ix_trace_rs::string_edge]
    pub fn from_name(name: &str) -> Option<Self> {
        (name == Self::Z3.name()).then_some(Self::Z3)
    }
}

/// The independent solver's run on the same query: FSpec FR-331's
/// `cross_check` member of a `proved` result.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CrossCheck {
    /// The cross-checking tool, for example `z3`.
    #[serde(deserialize_with = "tool_name")]
    pub tool: String,
    /// The result the tool's run alone settles.
    pub verdict: CrossCheckVerdict,
}

/// What the SMT backend reports about its cross-check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CrossCheckRun {
    /// The cross-check ran.
    Ran(CrossCheck),
    /// No cross-check ran: FSpec FR-349's `cross-check-absent{tool}` warning.
    Absent {
        /// The cross-checking tool that did not run.
        tool: String,
    },
}

/// A warning a terminal record keeps, in FSpec FR-331's `Warning` spelling.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "code", deny_unknown_fields)]
pub enum RecordedWarningView<T> {
    /// An actual replay hint about a stronger, unauthored fairness premise.
    #[serde(rename = "fairness.strong-would-exclude")]
    StrongFairnessWouldExclude(crate::StrongFairnessHint),
    /// A relaxed load followed by a store to another shared location under RA.
    #[serde(rename = "memory.load-buffering-shape")]
    LoadBufferingShape {
        /// The load application's canonical transition identity.
        load: T,
        /// The store application's canonical transition identity.
        store: T,
    },
    /// FSpec FR-349: the SMT result was settled with no cross-check.
    #[serde(rename = "cross-check-absent")]
    CrossCheckAbsent {
        /// The cross-checking tool that did not run.
        #[serde(deserialize_with = "tool_name")]
        tool: String,
    },
    /// A borrowed canonical view of an already admitted native pair.
    #[serde(untagged, skip_deserializing)]
    RetainedLoadBuffering(
        #[serde(serialize_with = "serialize_retained_warning")] super::RetainedLoadBufferingWarning,
    ),
}

/// The same warning format with owned decoded transition identities.
pub type RecordedWarning = RecordedWarningView<TransitionIdentity<'static>>;

#[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
fn serialize_retained_warning<S: serde::Serializer>(
    warning: &super::RetainedLoadBufferingWarning,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let (load, store) = warning.pair();
    RecordedWarningView::LoadBufferingShape {
        load: TransitionIdentity::borrowed(load),
        store: TransitionIdentity::borrowed(store),
    }
    .serialize(serializer)
}

impl<'a> RecordedWarningView<TransitionIdentity<'a>> {
    /// Whether this warning names the original load-buffering producer.
    #[implements("FR-226-AC-6")]
    pub fn is_load_buffering(&self) -> bool {
        matches!(
            self,
            Self::LoadBufferingShape { .. } | Self::RetainedLoadBuffering(_)
        )
    }

    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    fn load_pair(
        &self,
    ) -> Option<(
        &filament_semantic_value::model_transition::ModelTransition,
        &filament_semantic_value::model_transition::ModelTransition,
    )> {
        match self {
            Self::LoadBufferingShape { load, store } => Some((load.model(), store.model())),
            Self::RetainedLoadBuffering(source) => Some(source.pair()),
            Self::StrongFairnessWouldExclude(_) | Self::CrossCheckAbsent { .. } => None,
        }
    }

    /// Compare retained load identities under the originating output owner.
    /// The old StrongFairness and absent-cross-check comparisons are preserved;
    /// they do not acquire a new global funding claim (QSL-3899 scope ruling).
    ///
    /// # Errors
    /// Returns the actual cumulative work denial before comparing source bytes.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub fn equal_using(
        &self,
        other: &Self,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<bool, fsl_foundation::budget::OutputAdmissionFailure> {
        match (self.load_pair(), other.load_pair()) {
            (Some((left_load, left_store)), Some((right_load, right_store))) => Ok(
                super::warning_retention::transitions_equal(left_load, right_load, owner)?
                    && super::warning_retention::transitions_equal(left_store, right_store, owner)?,
            ),
            (Some(_), None) | (None, Some(_)) => {
                owner.admit_work(1)?;
                Ok(false)
            }
            (None, None) => Ok(match (self, other) {
                (
                    Self::StrongFairnessWouldExclude(left),
                    Self::StrongFairnessWouldExclude(right),
                ) => left == right,
                (Self::CrossCheckAbsent { tool: left }, Self::CrossCheckAbsent { tool: right }) => {
                    left == right
                }
                _ => false,
            }),
        }
    }

    /// Retained warning storage and payload bytes, without writing an encoding.
    #[implements("FR-069-AC-4", "FR-226-AC-6")]
    pub(super) fn measured_bytes(&self) -> u128 {
        let fixed = u128::try_from(std::mem::size_of::<Self>()).unwrap_or(u128::MAX);
        match self {
            Self::StrongFairnessWouldExclude(hint) => {
                let operation = hint.suggested.operation();
                let declaring_type = operation.declaring_type();
                let constraint = declaring_type.owner_chain().iter().fold(
                    u128::try_from(operation.name().len()).unwrap_or(u128::MAX),
                    |bytes, key| {
                        bytes.saturating_add(
                            u128::try_from(std::mem::size_of::<
                                filament_exact::OriginalDeclarationKey,
                            >())
                            .unwrap_or(u128::MAX)
                            .saturating_add(
                                u128::try_from(key.package().len()).unwrap_or(u128::MAX),
                            )
                            .saturating_add(u128::try_from(key.node().len()).unwrap_or(u128::MAX)),
                        )
                    },
                );
                let identity = hint
                    .identity
                    .as_ref()
                    .map(crate::shared_wire::TransitionIdentity::borrowed);
                fixed
                    .saturating_add(constraint)
                    .saturating_add(identity.as_ref().map_or(
                        0,
                        crate::shared_wire::TransitionIdentity::retained_payload_bytes,
                    ))
            }
            Self::LoadBufferingShape { load, store } => fixed
                .saturating_add(load.retained_payload_bytes())
                .saturating_add(store.retained_payload_bytes()),
            Self::RetainedLoadBuffering(source) => {
                let (load, store) = source.pair();
                fixed
                    .saturating_add(TransitionIdentity::borrowed(load).retained_payload_bytes())
                    .saturating_add(TransitionIdentity::borrowed(store).retained_payload_bytes())
            }
            Self::CrossCheckAbsent { tool } => {
                fixed.saturating_add(u128::try_from(tool.len()).unwrap_or(u128::MAX))
            }
        }
    }
}

/// Why a cross-check could not be settled against a record.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum CrossCheckRefusal {
    /// The report names no tool.
    #[error("the cross-check names no tool")]
    EmptyTool,
    /// FSpec FR-331 gives `cross_check` to no such proof: it is `trusted`, or
    /// its basis is neither `bounded-complete` nor `inductive`.
    #[error("the proof is not an SMT proof a cross-check applies to")]
    NotAnSmtProof,
    /// The cross-check table has no row for a verdict beside a `tested` or
    /// `measured` result.
    #[error("the cross-check table has no row for this result")]
    NoTableRow,
}

/// A cross-check [`TerminalRecord::with_cross_check`] refused, with the
/// record it was offered beside, unchanged.
#[derive(Debug, thiserror::Error)]
#[error("{refusal}")]
pub struct CrossCheckRefused {
    /// Why the cross-check could not be settled.
    pub refusal: CrossCheckRefusal,
    /// The record as it was before the refusal.
    pub record: TerminalRecord,
}

fn tool_name<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<String, D::Error> {
    let tool = String::deserialize(deserializer)?;
    if tool.is_empty() {
        return Err(serde::de::Error::custom("the cross-check names no tool"));
    }
    Ok(tool)
}

impl InconclusiveCause {
    /// Read a serialized `cross-check-disagreement{tool, primary,
    /// cross_check}` cause (FR-286, `kind` spelling) back into its variant.
    /// `None` for another `kind`, a missing or unknown member, an empty
    /// `tool` or a result outside FSpec FR-331's three.
    #[implements("FR-290-AC-16")]
    pub fn read_cross_check_disagreement(cause: &Value) -> Option<Self> {
        #[derive(Deserialize)]
        enum Kind {
            #[serde(rename = "cross-check-disagreement")]
            CrossCheckDisagreement,
        }
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Wire {
            #[serde(rename = "kind")]
            _kind: Kind,
            #[serde(deserialize_with = "tool_name")]
            tool: String,
            primary: CrossCheckVerdict,
            cross_check: CrossCheckVerdict,
        }
        let Wire {
            tool,
            primary,
            cross_check,
            ..
        } = Wire::deserialize(cause).ok()?;
        Some(Self::CrossCheckDisagreement {
            tool,
            primary,
            cross_check,
        })
    }
}

impl TerminalRecord {
    /// The record of the SMT backend's proof settlement: its value, with the
    /// certification FR-314's check alone gave it, under `backend`.
    #[implements("FR-290-AC-16", "FR-290-AC-17")]
    pub fn from_smt_settlement(
        request_index: RequestIndex,
        backend: BackendId,
        settlement: SmtProofSettlement,
    ) -> Result<Self, Box<CrossCheckRefused>> {
        let (value, _, _, cross_check) = settlement.into_parts();
        let record = Self::with_backend(request_index, backend, value);
        record.settled_beside_handed_cross_check(cross_check)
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
    pub(super) fn settled_beside_handed_cross_check(
        self,
        cross_check: Option<CrossCheckRun>,
    ) -> Result<Self, Box<CrossCheckRefused>> {
        match cross_check {
            Some(run) => self.with_cross_check(run),
            None => Ok(self),
        }
    }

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
    #[implements("FR-290-AC-16")]
    pub fn with_cross_check(self, run: CrossCheckRun) -> Result<Self, Box<CrossCheckRefused>> {
        self.settle_beside(run)
    }

    #[implements("FR-290-AC-16", "FR-226-AC-6", "FR-529-AC-12", "FSpec-FR-492-AC-8")]
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-82")]
    fn settle_beside(mut self, run: CrossCheckRun) -> Result<Self, Box<CrossCheckRefused>> {
        let (CrossCheckRun::Ran(CrossCheck { tool, .. }) | CrossCheckRun::Absent { tool }) = &run;
        if tool.is_empty() {
            return Err(Box::new(CrossCheckRefused {
                refusal: CrossCheckRefusal::EmptyTool,
                record: self,
            }));
        }
        let check = match run {
            CrossCheckRun::Ran(check) => check,
            CrossCheckRun::Absent { tool } => {
                self.cross_check = Some(CrossCheckRun::Absent { tool });
                return Ok(self);
            }
        };
        if matches!(
            self.value.native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
        ) {
            if check.verdict != CrossCheckVerdict::Proved {
                self.cross_check = Some(CrossCheckRun::Ran(check));
            }
            return Ok(self);
        }
        let primary = match self.value.native_value() {
            TerminalValue::Shared(_) => unreachable!("native_value resolves shared storage"),
            TerminalValue::Proved { .. } | TerminalValue::ProofView(_) => {
                let (basis, _) = self.value.proof_view().expect("the value is a proof");
                if matches!(
                    basis,
                    ProofBasis::BoundedComplete { .. } | ProofBasis::Inductive { .. }
                ) {
                    CrossCheckVerdict::Proved
                } else {
                    return Err(Box::new(CrossCheckRefused {
                        refusal: CrossCheckRefusal::NotAnSmtProof,
                        record: self,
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
            | TerminalValue::ToolFailed(_) => return Ok(self),
            TerminalValue::Inconclusive(_) => CrossCheckVerdict::Inconclusive,
            TerminalValue::Tested | TerminalValue::Measured(_) => {
                return Err(Box::new(CrossCheckRefused {
                    refusal: CrossCheckRefusal::NoTableRow,
                    record: self,
                }));
            }
        };
        let certified = self
            .value
            .proof_view()
            .is_some_and(|(_, certification)| certification == Certification::Certified);
        if certified || check.verdict == primary {
            if primary == CrossCheckVerdict::Proved {
                self.cross_check = Some(CrossCheckRun::Ran(check));
            }
            return Ok(self);
        }
        let disagreement = TerminalValue::Inconclusive(InconclusiveCause::CrossCheckDisagreement {
            tool: check.tool,
            primary,
            cross_check: check.verdict,
        });
        let mut record = Self::from_value(self.request_index, disagreement);
        record.backend = self.backend;
        record.warnings = self.warnings;
        record.load_buffering_diagnostics = self.load_buffering_diagnostics;
        record.verdict_cancellation = self.verdict_cancellation;
        Ok(record)
    }

    /// The independent solver's result a `proved` record holds.
    pub fn cross_check(&self) -> Option<&CrossCheck> {
        match &self.cross_check {
            Some(CrossCheckRun::Ran(check)) => Some(check),
            Some(CrossCheckRun::Absent { .. }) | None => None,
        }
    }

    /// The warning of a record settled with no cross-check.
    pub fn cross_check_warning(&self) -> Option<RecordedWarning> {
        match &self.cross_check {
            Some(CrossCheckRun::Absent { tool }) => {
                Some(RecordedWarning::CrossCheckAbsent { tool: tool.clone() })
            }
            Some(CrossCheckRun::Ran(_)) | None => None,
        }
    }

    /// The bytes the record's cross-check report retains.
    pub(super) fn cross_check_bytes(&self) -> usize {
        match &self.cross_check {
            Some(CrossCheckRun::Ran(CrossCheck { tool, .. }) | CrossCheckRun::Absent { tool }) => {
                tool.len()
            }
            None => 0,
        }
    }
}

#[cfg(test)]
mod shared_value_tests {
    use super::*;
    use crate::proof_result::SharedCertificateLocus;
    use crate::{CertificateLocus, CertificateRule, QueryPart, ReplayResultVerdict};
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[trace("FR-290-AC-16", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_replay_parity_keeps_its_native_source_beside_every_verdict() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 65_536,
        });
        owner.admit_work(3).unwrap();
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            let native = TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                crate::DisagreementCause::NoValue {
                    proved: ReplayResultVerdict::from_category(Category::Violation),
                    replayed: ReplayResultVerdict::from_category(Category::Inconclusive),
                },
            ));
            let (original, value) = native.try_split_for_retention(&mut owner).unwrap();
            let TerminalValue::Shared(original) = original else {
                panic!("the fixture must exercise admitted shared native storage");
            };
            let prefix = (owner.work_units(), owner.output_bytes());
            let record =
                TerminalRecord::with_backend(RequestIndex::new(7), BackendId::new("cvc5"), value)
                    .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                        tool: "z3".into(),
                        verdict,
                    }))
                    .unwrap();
            let TerminalValue::Shared(actual) = &record.value else {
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
            assert_eq!((owner.work_units(), owner.output_bytes()), prefix);
        }
    }

    #[trace("FR-290-AC-16", "FR-289-AC-12", "FSpec-FR-331-AC-87")]
    #[test]
    fn retained_refinement_parity_keeps_its_source_at_both_consumers() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 65_536,
        });
        owner.admit_work(3).unwrap();
        let retained = crate::RetainedRefinementTraceSettlement::try_retain(
            crate::RefinementTraceSettlement::Inconclusive(crate::DisagreementCause::NoValue {
                proved: ReplayResultVerdict::from_category(Category::Violation),
                replayed: ReplayResultVerdict::from_category(Category::Inconclusive),
            }),
            &mut owner,
        )
        .unwrap();
        let crate::RefinementTraceSettlement::Inconclusive(original) =
            retained.borrowed_settlement()
        else {
            panic!("the fixture retains a native parity disagreement");
        };
        let prefix = (owner.work_units(), owner.output_bytes());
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
            crate::PluginResultRefusal::FslOnlyCause(crate::FslOnlyCause::ReplayParity)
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
            let record = TerminalRecord::with_backend(
                RequestIndex::new(7),
                BackendId::new("cvc5"),
                TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(
                    retained.replay_parity_handle().unwrap(),
                )),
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
            assert_eq!((owner.work_units(), owner.output_bytes()), prefix);
        }
    }

    #[trace("FR-290-AC-16", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_certificate_rejection_keeps_its_native_table_row() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 65_536,
        });
        owner.admit_work(3).unwrap();
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            let at = SharedCertificateLocus::try_new(
                CertificateLocus::Query {
                    part: QueryPart::Unrolling,
                },
                &mut owner,
            )
            .unwrap();
            let native = TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule: CertificateRule::ShapeMismatch,
                at,
            });
            // The splitting policy keeps a certificate rejection inline,
            // since its locus is already a shared handle. Wrap it in admitted
            // public storage to settle through that storage.
            owner
                .admit_output_materialization(TerminalValue::retention_bytes())
                .unwrap();
            let original = Arc::new(native);
            let value = TerminalValue::Shared(Arc::clone(&original));
            let prefix = (owner.work_units(), owner.output_bytes());
            let record =
                TerminalRecord::with_backend(RequestIndex::new(9), BackendId::new("cvc5"), value)
                    .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                        tool: "z3".into(),
                        verdict,
                    }))
                    .unwrap();
            let TerminalValue::Shared(actual) = &record.value else {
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
            assert_eq!((owner.work_units(), owner.output_bytes()), prefix);
        }
    }
}

#[cfg(test)]
mod proof_view_tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-290-AC-16", "FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn byte_read_proof_cross_check_uses_effective_certification() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100,
            output_bytes: 65536,
        });
        owner.admit_work(3).unwrap();
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            let value = TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 5 },
                certification: Certification::Certified,
            };
            owner
                .admit_output_materialization(TerminalValue::retention_bytes())
                .unwrap();
            let original = Arc::new(value);
            let original_basis = std::ptr::from_ref(original.proof_basis().unwrap());
            let value = TerminalValue::Shared(Arc::clone(&original)).cap_certification_from_bytes();
            assert_eq!(value.certification(), Some(Certification::Uncertified));
            assert_eq!(original.certification(), Some(Certification::Certified));
            assert!(matches!(
                original.proof_basis(),
                Some(ProofBasis::BoundedComplete { depth: 5 })
            ));
            let prefix = (owner.work_units(), owner.output_bytes());
            let record =
                TerminalRecord::with_backend(RequestIndex::new(7), BackendId::new("cvc5"), value)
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
            assert_eq!((owner.work_units(), owner.output_bytes()), prefix);
        }
    }
}
