// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed linked-proof selection and the sole FSL-issued agreement row.

use super::{ProviderRequest, ProviderTarget};
use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::Category;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::outcome::accounting::AccountingRecord;
use fsl_replay::RecordedWarning;
use fsl_replay::{
    CompositeIdentity, CompositeParityReport, CompositeParityResult, EmittedSourceDigest,
    InconclusiveCause, ReportedInconclusiveCause, ScalarAgreementView, ScalarClaim, ScalarOutcome,
    TerminalRecord, TerminalValue, VerifiedShadowReport, VerifiedShadowResult,
};
use fsl_route::request::RequirementItem;

/// Why an original linked proof selection or its evidence did not match.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProofJobRefusal {
    /// The original request has inconsistent item and target slots.
    #[error("the provider request has inconsistent item and target slots")]
    RequestShape,
    /// The requested original item index is absent.
    #[error("the provider request has no item at that index")]
    MissingItem,
    /// The original item index is ambiguous.
    #[error("the provider request repeats that item index")]
    DuplicateItem,
    /// The selected item's target does not match its original occurrence.
    #[error("the provider item and target occurrences differ")]
    MismatchedOccurrence,
    /// The selected item and its typed target have different capability roles.
    #[error("the provider item and its typed target have different roles")]
    MismatchedTargetRole,
    /// The selected backend was not admitted for this item kind.
    #[error("the selected backend does not advertise this item kind")]
    UnadvertisedKind,
    /// The original selected item has no retained native value limits.
    #[error("the provider request has no value limits for this selected item")]
    MissingValueLimits,
    /// The existing FR-331 terminal names another request index.
    #[error("the terminal result names another request index")]
    MismatchedIndex,
    /// The existing terminal names another backend.
    #[error("the terminal result names another backend")]
    MismatchedBackend,
    /// The typed report is not bound to this original checked occurrence.
    #[error("the confirmation does not name the original checked occurrence")]
    MismatchedSource,
    /// The report does not contain a completed confirmation outcome.
    #[error("the linked result has no completed confirmation")]
    Unconfirmed,
    /// The FR-331 accounting record is not bound to the selected tool run.
    #[error("the FR-331 accounting record is not bound to this selected tool run")]
    MismatchedTool,
}

/// One borrowed view of an original provider request slot.
///
/// The view retains the request borrow, so its target, package closure,
/// descriptor, scope and original item cannot be separated while a proof is
/// selected or settled.
#[derive(Clone, Copy)]
pub struct ProofJob<'s, 'r> {
    request: &'s ProviderRequest<'r>,
    position: usize,
}

impl<'s, 'r> ProofJob<'s, 'r> {
    /// Select one exact original request item and its paired checked target.
    ///
    /// # Errors
    /// Returns a typed refusal for an absent or duplicate index, malformed
    /// item/target projection, occurrence mismatch, or unadvertised item kind.
    pub fn try_new(
        request: &'s ProviderRequest<'r>,
        index: RequestIndex,
    ) -> Result<Self, ProofJobRefusal> {
        if request.items.len() != request.targets.len() {
            return Err(ProofJobRefusal::RequestShape);
        }
        let mut matches = request
            .items
            .iter()
            .enumerate()
            .filter(|(_, item)| item.index() == index);
        let Some((position, item)) = matches.next() else {
            return Err(ProofJobRefusal::MissingItem);
        };
        if matches.next().is_some() {
            return Err(ProofJobRefusal::DuplicateItem);
        }
        let target = request
            .targets
            .get(position)
            .ok_or(ProofJobRefusal::RequestShape)?;
        if target.claim() != item.occurrence() {
            return Err(ProofJobRefusal::MismatchedOccurrence);
        }
        if (item.kind() == Capability::ValueValidity) != matches!(target, ProviderTarget::Value(_))
        {
            return Err(ProofJobRefusal::MismatchedTargetRole);
        }
        if !request
            .descriptor
            .advertises()
            .any(|(kind, _)| kind == item.kind())
        {
            return Err(ProofJobRefusal::UnadvertisedKind);
        }
        if item.kind() == Capability::ValueValidity && !request.value_limits.contains_key(&index) {
            return Err(ProofJobRefusal::MissingValueLimits);
        }
        Ok(Self { request, position })
    }

    /// The original request's selected item.
    pub fn item(&self) -> &'s RequirementItem {
        &self.request.items[self.position]
    }

    /// The exact checked target paired with [`Self::item`].
    pub fn target(&self) -> &'s ProviderTarget<'r> {
        &self.request.targets[self.position]
    }

    /// The item's original provider-local index.
    pub fn index(&self) -> RequestIndex {
        self.item().index()
    }

    /// The one admitted descriptor that owns this selected slot.
    pub fn backend(&self) -> &'r BackendId {
        self.request.descriptor.id()
    }

    /// The exact checked package bytes retained by the original request.
    pub fn package_bytes(&self) -> &'r [u8] {
        self.request.package.bytes()
    }

    /// The exact dependency closure retained beside the package bytes.
    pub fn dependencies(&self) -> &'s [fsl_replay::HybridProcessDependency] {
        &self.request.dependencies
    }

    /// The exact native replay limits retained beside this original value
    /// target, which the typed confirmation must echo unchanged.
    pub fn value_limits(&self) -> Result<&'s filament_exact::ValueLimits, ProofJobRefusal> {
        self.request
            .value_limits
            .get(&self.index())
            .ok_or(ProofJobRefusal::MissingValueLimits)
    }

    /// The run's already-resolved FR-462 provider limits.
    pub const fn provider_limits(&self) -> crate::provider::ProviderLimits {
        self.request.limits
    }

    /// The selected value item's existing case budget, including the
    /// admitted descriptor/default fallback.
    pub fn max_cases(&self) -> std::num::NonZeroU64 {
        self.request
            .value_max_cases
            .get(&self.index())
            .copied()
            .or_else(|| self.request.descriptor.max_cases())
            .unwrap_or(super::manifest::DEFAULT_MAX_CASES)
    }

    /// The original role selected by the admitted request.
    pub fn role(&self) -> Capability {
        self.item().kind()
    }

    /// The original selected source occurrence.
    pub fn occurrence(&self) -> &filament_semantic_value::provenance::OccurrenceKey {
        self.item().occurrence()
    }

    /// The original item's exact scope bounds.
    pub fn proof_bounds(&self) -> &[fsl_foundation::bound::ProofBound] {
        self.item().proof_bounds()
    }

    /// Issue one opaque row only when an existing typed replay confirmation,
    /// terminal record and accounting record all remain bound to this job.
    pub fn agreement_row_for_parity(
        &self,
        terminal: &'s TerminalRecord,
        accounting: &'s AccountingRecord<RecordedWarning>,
        emitted_source: EmittedSourceDigest,
        report: &'s CompositeParityReport,
    ) -> Result<AgreementRow<'s, 'r>, ProofJobRefusal> {
        self.check_terminal(terminal, accounting)?;
        check_identity(
            self.item(),
            self.value_limits()?,
            emitted_source,
            report.claim(),
        )?;
        if !parity_terminal_matches(report, terminal) {
            return Err(ProofJobRefusal::Unconfirmed);
        }
        Ok(AgreementRow {
            job: *self,
            terminal,
            accounting,
            emitted_source,
            confirmation: Confirmation::Parity(report),
        })
    }

    /// Issue one opaque row for the existing tool-independent
    /// [`VerifiedShadowReport`] confirmation contract. Kani and Verus
    /// adapters use this same positive report; tool identity remains bound
    /// by the FR-331 accounting record. `Tested`, vacuous and stopped runs
    /// cannot issue one.
    pub fn agreement_row_for_verified(
        &self,
        terminal: &'s TerminalRecord,
        accounting: &'s AccountingRecord<RecordedWarning>,
        emitted_source: EmittedSourceDigest,
        report: &'s VerifiedShadowReport,
    ) -> Result<AgreementRow<'s, 'r>, ProofJobRefusal> {
        self.check_terminal(terminal, accounting)?;
        check_identity(
            self.item(),
            self.value_limits()?,
            emitted_source,
            report.claim(),
        )?;
        let VerifiedShadowResult::Proved { success_checks } = report.result() else {
            return Err(ProofJobRefusal::Unconfirmed);
        };
        let value = terminal.value();
        if value.category() != Category::Success
            || value.proof_basis()
                != Some(&fsl_replay::ProofBasis::Checks {
                    success_checks: *success_checks,
                })
            || value.certification() != Some(fsl_replay::Certification::Certified)
        {
            return Err(ProofJobRefusal::Unconfirmed);
        }
        Ok(AgreementRow {
            job: *self,
            terminal,
            accounting,
            emitted_source,
            confirmation: Confirmation::Verified(report),
        })
    }

    fn check_terminal(
        &self,
        terminal: &TerminalRecord,
        accounting: &AccountingRecord<RecordedWarning>,
    ) -> Result<(), ProofJobRefusal> {
        check_terminal_binding(
            self.index(),
            self.backend(),
            self.request.tool,
            terminal,
            accounting,
        )
    }
}

fn parity_terminal_matches(report: &CompositeParityReport, terminal: &TerminalRecord) -> bool {
    parity_result_matches_terminal(report.result(), report.claim(), terminal)
}

fn parity_result_matches_terminal(
    result: &CompositeParityResult,
    report_claim: &CompositeIdentity,
    terminal: &TerminalRecord,
) -> bool {
    match result {
        CompositeParityResult::Agrees { agreement } => scalar_agrees_terminal_matches(
            agreement.claim(),
            agreement.outcome(),
            report_claim,
            terminal,
        ),
        CompositeParityResult::Diverged { .. }
        | CompositeParityResult::Disagreed
        | CompositeParityResult::GeneratedFault { .. } => {
            matches!(terminal.value(), TerminalValue::Failed)
        }
        CompositeParityResult::RefusedInput(_)
        | CompositeParityResult::Incomplete { .. }
        | CompositeParityResult::Refused(_) => false,
    }
}

fn scalar_agrees_terminal_matches(
    report_agreement_claim: Option<&ScalarClaim>,
    report_agreement_outcome: Option<&ScalarOutcome>,
    report_claim: &CompositeIdentity,
    terminal: &TerminalRecord,
) -> bool {
    let Some(ReportedInconclusiveCause::Cause(InconclusiveCause::ScalarAgrees(terminal_agreement))) =
        terminal.value().inconclusive_cause()
    else {
        return false;
    };
    let (
        Some(ScalarClaim::CompositeEquality(terminal_claim)),
        Some(ScalarOutcome::Equality(terminal_outcome)),
    ) = (terminal_agreement.claim(), terminal_agreement.outcome())
    else {
        return false;
    };
    matches!(report_agreement_outcome, Some(ScalarOutcome::Equality(report_outcome))
        if report_outcome == terminal_outcome)
        && matches!(report_agreement_claim, Some(ScalarClaim::CompositeEquality(claim))
            if composite_identity_matches(claim, terminal_claim))
        && composite_identity_matches(report_claim, terminal_claim)
}

fn composite_identity_matches(left: &CompositeIdentity, right: &CompositeIdentity) -> bool {
    left.obligation == right.obligation
        && left.node == right.node
        && left.occurrence == right.occurrence
        && left.operator == right.operator
        && left.obligation_kind == right.obligation_kind
        && left.harness_bounds == right.harness_bounds
        && left.evidence == right.evidence
        && left.limits == right.limits
        && left.emitted_source == right.emitted_source
}

fn check_terminal_binding(
    index: RequestIndex,
    backend: &BackendId,
    tool: &fsl_replay::outcome::accounting::BackendTool,
    terminal: &TerminalRecord,
    accounting: &AccountingRecord<RecordedWarning>,
) -> Result<(), ProofJobRefusal> {
    if terminal.request_index() != index {
        return Err(ProofJobRefusal::MismatchedIndex);
    }
    if terminal.backend() != Some(backend) {
        return Err(ProofJobRefusal::MismatchedBackend);
    }
    if accounting.request_index() != u64::try_from(index.get()).unwrap_or(u64::MAX) {
        return Err(ProofJobRefusal::MismatchedIndex);
    }
    if accounting.tool() != Some(tool) {
        return Err(ProofJobRefusal::MismatchedTool);
    }
    Ok(())
}

/// One FSL-issued, immutable row for the existing typed plan agreement slot.
/// Both Kani and Verus use this same associated row: its report is one of
/// the existing tool-independent parity or verified-shadow confirmations,
/// while FR-331 accounting binds the exact tool and version.
///
/// Its fields are private. Callers cannot assemble a success from a terminal
/// label, a raw witness, or an asserted tool identity; only the issuer above
/// can bind the original request to the existing replay report and FR-331
/// terminal/accounting owners.
///
/// ```compile_fail,E0451
/// use fsl_analyze::provider::AgreementRow;
/// fn forge() {
///     let _ = AgreementRow { job: todo!(), terminal: todo!(),
///         accounting: todo!(), confirmation: todo!() };
/// }
/// ```
#[derive(Clone, Copy)]
pub struct AgreementRow<'s, 'r> {
    job: ProofJob<'s, 'r>,
    terminal: &'s TerminalRecord,
    accounting: &'s AccountingRecord<RecordedWarning>,
    emitted_source: EmittedSourceDigest,
    confirmation: Confirmation<'s>,
}

#[derive(Clone, Copy)]
enum Confirmation<'a> {
    Parity(&'a CompositeParityReport),
    Verified(&'a VerifiedShadowReport),
}

impl AgreementRow<'_, '_> {
    /// The original borrowed provider job.
    pub const fn job(&self) -> ProofJob<'_, '_> {
        self.job
    }

    /// The existing FR-331 terminal record admitted for this same request item.
    pub const fn terminal(&self) -> &TerminalRecord {
        self.terminal
    }

    /// The actual tool accounting retained for this terminal.
    pub const fn accounting(&self) -> &AccountingRecord<RecordedWarning> {
        self.accounting
    }

    /// The exact registered tool, including version, that the provider
    /// request and accounting record both named.
    pub fn tool(&self) -> &fsl_replay::outcome::accounting::BackendTool {
        self.job.request.tool
    }

    /// The existing typed composite confirmation that issued this row.
    pub fn parity_report(&self) -> Option<&CompositeParityReport> {
        match self.confirmation {
            Confirmation::Parity(report) => Some(report),
            Confirmation::Verified(_) => None,
        }
    }

    /// The existing typed exhaustive confirmation that issued this row.
    pub fn verified_report(&self) -> Option<&VerifiedShadowReport> {
        match self.confirmation {
            Confirmation::Parity(_) => None,
            Confirmation::Verified(report) => Some(report),
        }
    }

    /// The exact typed identity, including scope, original occurrence and
    /// typed witness/evidence, retained by the confirming replay report.
    pub fn identity(&self) -> &CompositeIdentity {
        match self.confirmation {
            Confirmation::Parity(report) => report.claim(),
            Confirmation::Verified(report) => report.claim(),
        }
    }

    /// The exact emitted-source identity shared by the producer receipt and
    /// the typed confirmation report.
    pub const fn emitted_source(&self) -> EmittedSourceDigest {
        self.emitted_source
    }
}

fn check_identity(
    item: &RequirementItem,
    value_limits: &filament_exact::ValueLimits,
    emitted_source: EmittedSourceDigest,
    identity: &CompositeIdentity,
) -> Result<(), ProofJobRefusal> {
    let expected = fsl_package_base::ObligationIdentity::from_claim_occurrence(item.occurrence())
        .map_err(|_| ProofJobRefusal::MismatchedSource)?;
    check_identity_fields(
        item.kind(),
        item.node(),
        item.occurrence().origin(),
        &expected,
        item.proof_bounds(),
        value_limits,
        emitted_source,
        identity,
    )
}

fn check_identity_fields(
    role: Capability,
    node: &filament_exact::NodeKey,
    occurrence: &filament_exact::Origin,
    obligation: &fsl_package_base::ObligationIdentity,
    proof_bounds: &[fsl_foundation::bound::ProofBound],
    value_limits: &filament_exact::ValueLimits,
    emitted_source: EmittedSourceDigest,
    identity: &CompositeIdentity,
) -> Result<(), ProofJobRefusal> {
    if role != Capability::ValueValidity
        || identity.node != *node
        || identity.occurrence != *occurrence
        || identity.obligation != *obligation
        || identity.obligation_kind != "bounded_shadow"
        || identity.harness_bounds != proof_bounds
        || identity.limits != *value_limits
        || identity.emitted_source != emitted_source
    {
        return Err(ProofJobRefusal::MismatchedSource);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay::outcome::accounting::{AccountingSettlement, BackendTool};

    fn accounting(index: RequestIndex, tool: BackendTool) -> AccountingRecord<RecordedWarning> {
        let mut record = AccountingRecord::new(index, AccountingSettlement::Result)
            .expect("the test request index is representable");
        record
            .set_tool(tool)
            .expect("result accounting admits a tool");
        record
    }

    fn terminal(index: RequestIndex, backend: BackendId) -> TerminalRecord {
        TerminalRecord::inconclusive(
            index,
            backend,
            fsl_replay::InconclusiveCause::KaniVacuousProof,
        )
    }

    #[test]
    fn terminal_binding_rejects_index_backend_and_exact_tool_mutations() {
        let index = RequestIndex::new(3);
        let backend = BackendId::new("provider");
        let tool = BackendTool::new("cvc5", "1.4.2").expect("tool identity");
        let accounting_record = accounting(index, tool.clone());
        assert_eq!(
            check_terminal_binding(
                index,
                &backend,
                &tool,
                &terminal(index, backend.clone()),
                &accounting_record
            ),
            Ok(())
        );
        assert_eq!(
            check_terminal_binding(
                index,
                &backend,
                &tool,
                &terminal(RequestIndex::new(4), backend.clone()),
                &accounting_record
            ),
            Err(ProofJobRefusal::MismatchedIndex)
        );
        assert_eq!(
            check_terminal_binding(
                index,
                &backend,
                &tool,
                &terminal(index, BackendId::new("other")),
                &accounting_record
            ),
            Err(ProofJobRefusal::MismatchedBackend)
        );
        assert_eq!(
            check_terminal_binding(
                index,
                &backend,
                &tool,
                &terminal(index, backend.clone()),
                &accounting(RequestIndex::new(4), tool.clone())
            ),
            Err(ProofJobRefusal::MismatchedIndex)
        );
        for changed in [
            BackendTool::new("cvc5", "1.4.3").expect("tool identity"),
            BackendTool::new("other", "1.4.2").expect("tool identity"),
        ] {
            assert_eq!(
                check_terminal_binding(
                    index,
                    &backend,
                    &changed,
                    &terminal(index, backend.clone()),
                    &accounting_record
                ),
                Err(ProofJobRefusal::MismatchedTool)
            );
        }
    }

    #[test]
    fn identity_binding_rejects_source_and_role_mutations() {
        use filament_semantic_value::declaration::EqualityOperator;

        let node = fsl_replay_base::test_support::fixture_node(7);
        let occurrence = fsl_replay_base::test_support::fixture_origin("claim", 2);
        let limits = fsl_replay_base::limits::default_value_limits();
        let claim = fsl_replay::CompositeParityClaim {
            node: node.clone(),
            occurrence: occurrence.clone(),
            operator: EqualityOperator::Equal,
            obligation_kind: "bounded_shadow".to_owned(),
            harness_bounds: Vec::new(),
            limits,
            emitted_source: EmittedSourceDigest::from_sha256([0x53; 32]),
        };
        let make_identity = || {
            fsl_replay::CompositeIdentity::new(
                fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &claim,
                fsl_replay::CompositeEvidence::Verified(fsl_replay::VerifiedShadow {
                    success_checks: 1,
                    refinement: fsl_replay::Refinement::Exhausted,
                }),
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("fixture identity is admissible")
        };
        assert_eq!(
            check_identity_fields(
                Capability::ValueValidity,
                &node,
                &occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                claim.emitted_source,
                &make_identity(),
            ),
            Ok(())
        );

        let mut changed_source = make_identity();
        changed_source.node = fsl_replay_base::test_support::fixture_node(8);
        assert_eq!(
            check_identity_fields(
                Capability::ValueValidity,
                &node,
                &occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                claim.emitted_source,
                &changed_source,
            ),
            Err(ProofJobRefusal::MismatchedSource)
        );

        let other_occurrence = fsl_replay_base::test_support::fixture_origin("other-role", 2);
        assert_eq!(
            check_identity_fields(
                Capability::ValueValidity,
                &node,
                &other_occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                claim.emitted_source,
                &make_identity(),
            ),
            Err(ProofJobRefusal::MismatchedSource)
        );

        let mut changed_scope = make_identity();
        changed_scope.harness_bounds.push(
            fsl_foundation::bound::ProofBound::new(
                filament_semantic_value::bound::DomainKey::Node {
                    node: node.clone(),
                    path: Vec::new(),
                },
                None,
                fsl_foundation::bound::FiniteBound::variants(["only".to_owned()])
                    .expect("one finite variant"),
            )
            .expect("variant bound has no domain kind"),
        );
        assert_eq!(
            check_identity_fields(
                Capability::ValueValidity,
                &node,
                &occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                claim.emitted_source,
                &changed_scope,
            ),
            Err(ProofJobRefusal::MismatchedSource)
        );

        assert_eq!(
            check_identity_fields(
                Capability::TemporalSatisfaction,
                &node,
                &occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                claim.emitted_source,
                &make_identity(),
            ),
            Err(ProofJobRefusal::MismatchedSource)
        );

        let exact = make_identity();
        let mut changed_artifact = make_identity();
        changed_artifact.emitted_source = EmittedSourceDigest::from_sha256([0x54; 32]);
        assert!(!composite_identity_matches(&exact, &changed_artifact));
        assert_eq!(
            check_identity_fields(
                Capability::ValueValidity,
                &node,
                &occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                EmittedSourceDigest::from_sha256([0x54; 32]),
                &exact,
            ),
            Err(ProofJobRefusal::MismatchedSource)
        );
        let mut changed_proof = make_identity();
        changed_proof.evidence =
            fsl_replay::CompositeEvidence::Verified(fsl_replay::VerifiedShadow {
                success_checks: 2,
                refinement: fsl_replay::Refinement::Exhausted,
            });
        assert!(!composite_identity_matches(&exact, &changed_proof));

        let mut changed_kind = make_identity();
        changed_kind.obligation_kind = "value-validity".to_owned();
        assert_eq!(
            check_identity_fields(
                Capability::ValueValidity,
                &node,
                &occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                claim.emitted_source,
                &changed_kind,
            ),
            Err(ProofJobRefusal::MismatchedSource)
        );

        let mut changed_limits = make_identity();
        changed_limits.limits.integer_bits = changed_limits.limits.integer_bits.saturating_add(1);
        assert_eq!(
            check_identity_fields(
                Capability::ValueValidity,
                &node,
                &occurrence,
                &fsl_package_base::ObligationIdentity::new(node.clone(), None, 2),
                &[],
                &limits,
                claim.emitted_source,
                &changed_limits,
            ),
            Err(ProofJobRefusal::MismatchedSource)
        );
    }

    #[test]
    fn incomplete_and_refused_parity_results_are_not_confirmation() {
        let backend = BackendId::new("provider");
        let terminal = terminal(RequestIndex::new(3), backend);
        let claim = fsl_replay::CompositeIdentity::new(
            fsl_package_base::ObligationIdentity::new(
                fsl_replay_base::test_support::fixture_node(1),
                None,
                0,
            ),
            &fsl_replay::CompositeParityClaim {
                node: fsl_replay_base::test_support::fixture_node(1),
                occurrence: fsl_replay_base::test_support::fixture_origin("claim", 0),
                operator: filament_semantic_value::declaration::EqualityOperator::Equal,
                obligation_kind: "value-validity".to_owned(),
                harness_bounds: Vec::new(),
                limits: fsl_replay_base::limits::default_value_limits(),
                emitted_source: EmittedSourceDigest::from_sha256([0x53; 32]),
            },
            fsl_replay::CompositeEvidence::Verified(fsl_replay::VerifiedShadow {
                success_checks: 1,
                refinement: fsl_replay::Refinement::Exhausted,
            }),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture identity is admissible");
        let incomplete = CompositeParityResult::Incomplete {
            stage: fsl_replay::IncompleteStage::RefinementCeiling,
        };
        let refused = CompositeParityResult::RefusedInput(fsl_replay::OperandRefusal { index: 0 });
        assert!(!parity_result_matches_terminal(
            &incomplete,
            &claim,
            &terminal
        ));
        assert!(!parity_result_matches_terminal(&refused, &claim, &terminal));
        let failed =
            fsl_replay::TerminalRecord::failed(RequestIndex::new(3), BackendId::new("provider"));
        assert!(parity_result_matches_terminal(
            &CompositeParityResult::Disagreed,
            &claim,
            &failed
        ));

        let different_cause = fsl_replay::TerminalRecord::inconclusive(
            RequestIndex::new(3),
            BackendId::new("provider"),
            InconclusiveCause::KaniVacuousProof,
        );
        assert!(!scalar_agrees_terminal_matches(
            None,
            None,
            &claim,
            &different_cause
        ));
    }
}
