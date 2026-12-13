// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original obligation custody retained by transfer premise settlement.

use std::marker::PhantomData;

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use super::{Certification, InconclusiveCause, TerminalValue};
use crate::outcome::label::ItemLabel;

/// The original checked request and decision of one transfer premise.
/// Construction requires the same unforgeable authority as its terminal
/// storage; no authority is returned by any projection.
#[derive(Debug)]
pub struct TransferContext<A> {
    authority: PhantomData<fn(A) -> A>,
    package: String,
    claim: OccurrenceKey,
    initial: Vec<DocumentRef>,
    abstract_initial: Option<Vec<DocumentRef>>,
    stutter_closure: bool,
    label: ItemLabel,
    certification: Option<Certification>,
}

impl<A> TransferContext<A> {
    /// Retain the checked request beside the exact decision it produced.
    /// The settlement owner alone can supply this storage's authority.
    #[implements("FR-1030-AC-13")]
    pub fn new(
        _authority: A,
        package: String,
        claim: OccurrenceKey,
        initial: Vec<DocumentRef>,
        abstract_initial: Option<Vec<DocumentRef>>,
        stutter_closure: bool,
        value: &TerminalValue,
    ) -> Self {
        Self {
            authority: PhantomData,
            package,
            claim,
            initial,
            abstract_initial,
            stutter_closure,
            label: ItemLabel::of(value),
            certification: value.certification(),
        }
    }

    /// Checked package which owns the original obligation.
    pub fn package(&self) -> &str {
        &self.package
    }
    /// Original clause or refinement requirement occurrence.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }
    /// Original selected initial-state document identities.
    pub fn initial(&self) -> &[DocumentRef] {
        &self.initial
    }
    /// Abstract initial documents actually checked by a refinement premise.
    pub fn abstract_initial(&self) -> Option<&[DocumentRef]> {
        self.abstract_initial.as_deref()
    }
    /// Actual stutter-closure settlement selection.
    pub fn stutter_closure(&self) -> bool {
        self.stutter_closure
    }
    /// Whether the terminal still has its original decision.
    #[implements("FR-1030-AC-13")]
    pub fn matches_value(&self, value: &TerminalValue) -> bool {
        if let TerminalValue::Inconclusive(InconclusiveCause::RetainedProofNotCertified(proof)) =
            value.native_value()
        {
            return self.label == ItemLabel::Proved
                && self.certification == Some(proof.certification());
        }
        if let TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified { certification }) =
            value.native_value()
        {
            return self.label == ItemLabel::Proved && self.certification == Some(*certification);
        }
        self.label == ItemLabel::of(value)
            && (self.certification == value.certification()
                || (self.certification == Some(Certification::Certified)
                    && value.certification() == Some(Certification::Uncertified)))
    }
}

#[cfg(test)]
mod tests {
    use super::TransferContext;
    use crate::proof_result::settling::SettlementWrite;
    use crate::proof_result::{Certification, ProofBasis, TerminalStorage, TerminalValue};
    use filament_exact::{NodeKey, Origin, PathSegment, Role};
    use fsl_foundation::{BackendId, RequestIndex};
    use ix_trace_rs::trace;
    use std::sync::Arc;

    struct Authority;

    fn context(value: &TerminalValue) -> Arc<TransferContext<Authority>> {
        let node = NodeKey::new("fixture", vec![PathSegment::Text("P".to_owned())], 0).unwrap();
        Arc::new(TransferContext::new(
            Authority,
            "fixture".to_owned(),
            filament_semantic_value::provenance::OccurrenceKey::new(
                node,
                Origin::new(Role::new("claim"), 0),
            ),
            Vec::new(),
            None,
            true,
            value,
        ))
    }

    #[test]
    #[trace("FR-1030-AC-13")]
    fn a_transfer_context_refuses_a_changed_verdict_or_promoted_certification() {
        let proof = TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified,
        };
        let original = context(&proof);
        assert!(original.matches_value(&proof));
        assert!(
            !original.matches_value(&TerminalValue::Failed),
            "changing the truth loses original custody"
        );
        let forged = TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        };
        assert!(
            !original.matches_value(&forged),
            "a caller cannot promote an original uncertified premise"
        );
        let failed = context(&TerminalValue::Failed);
        assert!(
            !failed.matches_value(&forged),
            "an original failed item cannot be relabelled proved"
        );
    }

    #[test]
    #[trace("FR-1030-AC-13", "FR-226-AC-16")]
    fn terminal_projections_keep_the_same_original_transfer_context() {
        let mut record =
            TerminalStorage::<Authority>::failed(RequestIndex::new(0), BackendId::new("fixture"));
        record.write_settlement(
            Authority,
            SettlementWrite::TransferContext(context(record.value())),
        );
        let original = record.transfer_context().unwrap() as *const _;
        let (parts, value) = record.into_parts();
        let record = parts.with_value(value);
        let record = record
            .try_map_load_buffering_diagnostics(|_| Ok::<_, (Option<_>, ())>(None::<()>))
            .unwrap_or_else(|_| panic!("diagnostic conversion succeeds"));
        assert_eq!(record.transfer_context().unwrap() as *const _, original);
        assert!(record
            .transfer_context()
            .unwrap()
            .matches_value(record.value()));
        assert!(record.transfer_context().unwrap().stutter_closure());
    }

    #[test]
    #[trace("FR-1030-AC-13", "FR-529-AC-12")]
    fn byte_read_capping_retains_scope_and_never_restores_certification() {
        let proof = TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        };
        let context = context(&proof);
        let mut record =
            TerminalStorage::<Authority>::failed(RequestIndex::new(0), BackendId::new("fixture"));
        record.write_settlement(
            Authority,
            SettlementWrite::Verdict(proof, None, None, None, None),
        );
        record.write_settlement(Authority, SettlementWrite::TransferContext(context));
        let record = record.cap_certification_from_bytes();
        assert_eq!(
            record.value().certification(),
            Some(Certification::Uncertified)
        );
        assert!(record
            .transfer_context()
            .unwrap()
            .matches_value(record.value()));
        assert!(record.transfer_context().unwrap().stutter_closure());
    }
}
