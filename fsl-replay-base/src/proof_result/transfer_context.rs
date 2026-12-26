// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original obligation custody retained by transfer premise settlement.

use std::marker::PhantomData;
use std::sync::Arc;

use super::subject_universes::SubjectDocuments;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::PopulationUniverse;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use super::{Certification, InconclusiveCause, TerminalValue};
use crate::outcome::label::ItemLabel;

/// The immutable owner actually read by a premise's checker.
pub enum TransferOwner {
    /// The original checked source graph, shared without rebuilding it.
    Source(Arc<fsl_semantics::check::SourceCheckedGraph>),
    /// The original opaque V2 admission capability and its diagnostic name.
    Admitted {
        /// Capability minted by the actual strict package reader.
        binding: filament_contract_model::AdmissionBinding,
        /// Package name read from that same admission.
        package: String,
    },
}

impl std::fmt::Debug for TransferOwner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TransferOwner").finish_non_exhaustive()
    }
}

/// One terminal's custody view and its irreversible byte-read ceiling.
#[derive(Debug)]
pub struct TransferCustody<A> {
    original: TransferContext<A>,
    byte_capped: bool,
}

impl<A> TransferCustody<A> {
    #[implements("FR-1030-AC-13")]
    pub(crate) fn native(original: TransferContext<A>) -> Self {
        Self {
            original,
            byte_capped: false,
        }
    }
    #[implements("FR-1030-AC-13", "FR-529-AC-12")]
    pub(crate) fn cap_from_bytes(&mut self) {
        self.byte_capped = true;
    }
    /// The unchanged original request and decision, subject to this record's
    /// irreversible byte-read certification ceiling.
    #[implements("FR-1030-AC-13", "FR-529-AC-12")]
    pub fn matches_value(&self, value: &TerminalValue) -> bool {
        !(self.byte_capped && value.certification() == Some(Certification::Certified))
            && self.original.matches_value(value)
    }
}

impl<A> std::ops::Deref for TransferCustody<A> {
    type Target = TransferContext<A>;
    fn deref(&self) -> &Self::Target {
        &self.original
    }
}

/// The original checked request and decision of one transfer premise.
/// Construction requires the same unforgeable authority as its terminal
/// storage; no authority is returned by any projection.
#[derive(Debug)]
pub struct TransferContext<A> {
    authority: PhantomData<fn(A) -> A>,
    input: Arc<TransferContextInput>,
}

impl<A> TransferContext<A> {
    #[implements("FR-1030-AC-13")]
    pub(crate) fn new(input: Arc<TransferContextInput>) -> Self {
        Self {
            authority: PhantomData,
            input,
        }
    }
}

impl<A> std::ops::Deref for TransferContext<A> {
    type Target = TransferContextInput;
    fn deref(&self) -> &Self::Target {
        &self.input
    }
}

/// Captured request metadata. This carrier confers no authority: only the
/// original storage's Authority-gated settlement writer can install it.
#[derive(Debug)]
pub struct TransferContextInput {
    /// The live reservation that follows the original transfer context.
    #[doc(hidden)]
    pub storage: filament_exact::StorageLease,
    /// Original checker package owner.
    pub owner: TransferOwner,
    /// Original checked obligation.
    pub claim: OccurrenceKey,
    /// The actual requirement kind selected by the issuing native arm.
    pub kind: filament_checked::model::capability::Capability,
    /// The operation-contract form and target selected before execution.
    /// Temporal and refinement contexts carry no contract selection.
    pub contract: Option<crate::contract_check::vocabulary::ContractClaim>,
    /// The original generated query part captured before native execution.
    pub contract_query: Option<super::certificate_locus::QueryPart>,
    /// Original selected initial documents.
    pub initial: Vec<DocumentRef>,
    /// Original ordered universe snapshot selections, without deduplication.
    pub universe_selectors: Vec<DocumentRef>,
    /// Original admitted population universes.
    pub universes: Vec<PopulationUniverse>,
    /// Original admitted snapshot provision.
    pub documents: Vec<(DocumentRef, Vec<u8>)>,
    /// Original refinement abstract initial documents.
    pub abstract_initial: Option<Vec<DocumentRef>>,
    /// Original check mode.
    pub stutter_closure: bool,
    /// Original settlement label, captured before intermediate exposure.
    pub label: ItemLabel,
    /// Original settlement certification.
    pub certification: Option<Certification>,
}

impl TransferContextInput {
    /// Checked package which owns the original obligation.
    pub fn package(&self) -> &str {
        match &self.owner {
            TransferOwner::Source(graph) => graph.checked().package_name(),
            TransferOwner::Admitted { package, .. } => package,
        }
    }
    /// The exact source graph or opaque admitted-package owner.
    pub fn owner(&self) -> &TransferOwner {
        &self.owner
    }
    /// Original clause or refinement requirement occurrence.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }
    /// Original selected initial-state document identities.
    pub fn initial(&self) -> &[DocumentRef] {
        &self.initial
    }
    /// Original ordered universe selectors from subject admission.
    #[implements("FR-1030-AC-13")]
    pub fn universe_selectors(&self) -> &[DocumentRef] {
        &self.universe_selectors
    }
    /// The exact finite populations admitted by the original checker request.
    pub fn universes(&self) -> &[PopulationUniverse] {
        &self.universes
    }
    /// The original immutable snapshot provision for resolving universe selectors.
    pub fn documents(&self) -> SubjectDocuments<'_> {
        SubjectDocuments::retained(&self.documents)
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
        if let TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
            certification,
            ..
        }) = value.native_value()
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
    use super::{TransferContextInput, TransferOwner};
    use crate::proof_result::settling::SettlementWrite;
    use crate::proof_result::{Certification, ProofBasis, TerminalStorage, TerminalValue};
    use filament_exact::PathSegment;
    use fsl_foundation::{BackendId, RequestIndex};
    use ix_trace_rs::trace;
    use std::sync::Arc;

    struct Authority;

    fn context(value: &TerminalValue) -> Arc<TransferContextInput> {
        let node =
            crate::test_support::fixture_key("fixture", vec![PathSegment::Text("P".to_owned())], 0);
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = filament_semantic_value::declaration::TypeEnvironment::bounded(
            [
                filament_semantic_value::declaration::CompositeDeclaration::new(
                    node.clone(),
                    "Fixture",
                    filament_semantic_value::declaration::CompositeShape::Record(Vec::new()),
                ),
            ],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
        .expect("the fixture type is valid");
        let graph = declarations
            .check(
                filament_semantic_value::checking::CheckMode::Linked,
                filament_semantic_value::checking::CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the empty fixture graph checks");
        Arc::new(TransferContextInput {
            storage: crate::test_support::fixture_storage()
                .reserve(filament_exact::length_amount(
                    super::super::shared_storage_bytes::<TransferContextInput>(),
                ))
                .unwrap(),
            owner: TransferOwner::Source(Arc::new(graph)),
            claim: filament_semantic_value::provenance::OccurrenceKey::new(
                node,
                crate::test_support::fixture_origin("claim", 0),
            ),
            kind: filament_checked::model::capability::Capability::TemporalSatisfaction,
            contract: None,
            contract_query: None,
            initial: Vec::new(),
            universe_selectors: Vec::new(),
            universes: Vec::new(),
            documents: Default::default(),
            abstract_initial: None,
            stutter_closure: true,
            label: super::ItemLabel::of(value),
            certification: value.certification(),
        })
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
        let original = &***record.transfer_context().unwrap() as *const _;
        let (parts, value) = record.into_parts();
        let record: TerminalStorage<Authority, String> = parts
            .with_value(value)
            .map_load_buffering_diagnostics(|_| None);
        let record = record
            .try_map_load_buffering_diagnostics(|_| Ok::<_, (Option<_>, ())>(None::<()>))
            .unwrap_or_else(|_| panic!("diagnostic conversion succeeds"));
        let mut calls = 0;
        let record: TerminalStorage<Authority, u8> =
            record.map_load_buffering_diagnostics(|previous| {
                calls += 1;
                assert!(previous.is_none());
                Some(7)
            });
        assert_eq!(
            calls, 1,
            "the infallible converter sees the absent field once"
        );
        assert_eq!(record.load_buffering_diagnostics(), Some(&7));
        assert_eq!(&***record.transfer_context().unwrap() as *const _, original);
        assert!(record
            .transfer_context()
            .unwrap()
            .matches_value(&record.value));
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
        let (parts, _) = record.into_parts();
        let forged = parts.with_value(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        });
        assert!(
            !forged
                .transfer_context()
                .unwrap()
                .matches_value(forged.value()),
            "parts cannot restore certified authority after a byte read"
        );
    }
}
