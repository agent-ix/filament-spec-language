// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private writes of settlement decisions and their retained evidence.

use crate::TerminalRecord;
use filament_semantic_value::catalog::CatalogCode;
use fsl_replay_base::proof_result::settling::SettlementWrite;
use fsl_replay_base::proof_result::{CrossCheckRun, RetainedWarningSource, TerminalValue};
use fsl_replay_base::proof_result::{InconclusiveCause, RecordWarnings};

/// The only issuer of settlement writes. No instance leaves this module.
#[derive(Debug)]
pub struct Authority(());

/// Original transfer premise identity, sealed by this settlement owner.
pub(crate) type TransferContext =
    fsl_replay_base::proof_result::transfer_context::TransferContextInput;

/// Fund the new context owner and its copied source labels before settlement
/// consumes the original outcome. Node identities clone admitted shared handles.
#[implements("FR-1030-AC-13", "FSpec-FR-331-AC-87")]
pub(crate) fn admit_transfer_context(
    package: &str,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    binding: &fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'_>,
    abstract_initial: Option<&[fsl_semantics::model::observation::DocumentRef]>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(), fsl_foundation::budget::OutputAdmissionFailure> {
    owner.admit_work(1)?;
    let mut bytes = std::mem::size_of::<TransferContext>()
        .saturating_add(2 * std::mem::size_of::<usize>())
        .saturating_add(package.len())
        .saturating_add(claim.origin().role().as_str().len());
    for document in binding
        .initial
        .iter()
        .chain(binding.universe_selectors.iter())
        .chain(abstract_initial.into_iter().flatten())
    {
        owner.admit_work(1)?;
        bytes = bytes
            .saturating_add(std::mem::size_of_val(document))
            .saturating_add(document.authority.len())
            .saturating_add(document.identity.len());
    }
    for (document, value) in binding.snapshots {
        owner.admit_work(1)?;
        bytes = bytes
            .saturating_add(std::mem::size_of_val(document))
            .saturating_add(document.authority.len())
            .saturating_add(document.identity.len())
            .saturating_add(std::mem::size_of_val(value))
            .saturating_add(value.len());
    }
    for universe in &binding.universes {
        owner.admit_work(1)?;
        bytes = bytes
            .saturating_add(std::mem::size_of_val(universe))
            .saturating_add(universe.population.package.len())
            .saturating_add(universe.population.node.len());
        for key in &universe.keys {
            owner.admit_work(1)?;
            bytes = bytes
                .saturating_add(std::mem::size_of_val(key))
                .saturating_add(key.len());
        }
    }
    owner.admit_output_materialization(bytes)
}

#[implements("FR-1030-AC-13")]
pub(crate) fn transfer_context(
    owner: fsl_replay_base::proof_result::transfer_context::TransferOwner,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    binding: &fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'_>,
    abstract_initial: Option<&[fsl_semantics::model::observation::DocumentRef]>,
    stutter_closure: bool,
    value: &TerminalValue,
    kind: filament_checked::model::capability::Capability,
    contract: Option<fsl_replay_base::contract_check::vocabulary::ContractClaim>,
    contract_query: Option<fsl_replay_base::proof_result::certificate_locus::QueryPart>,
) -> std::sync::Arc<TransferContext> {
    std::sync::Arc::new(TransferContext {
        owner,
        claim: claim.clone(),
        kind,
        contract,
        contract_query,
        initial: binding.initial.clone(),
        universe_selectors: binding.universe_selectors.clone(),
        universes: binding.universes.clone(),
        documents: binding
            .snapshots
            .iter()
            .map(|(document, bytes)| (document.clone(), bytes.clone()))
            .collect(),
        abstract_initial: abstract_initial.map(<[_]>::to_vec),
        stutter_closure,
        label: fsl_replay_base::outcome::label::ItemLabel::of(value),
        certification: value.certification(),
    })
}

#[implements("FR-1030-AC-13")]
pub(crate) fn retain_transfer_context(
    mut record: TerminalRecord,
    context: Option<std::sync::Arc<TransferContext>>,
) -> TerminalRecord {
    if let Some(context) = context {
        record.write_settlement(Authority(()), SettlementWrite::TransferContext(context));
    }
    record
}
use fsl_foundation::budget::VerdictCancellation;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::probability_certificate_data::ExactProbabilityCertificate;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream;
use ix_trace_rs::implements;

/// Settle the independent coverage decision against the original request.
pub fn hybrid_plugin_proof_record(
    request_index: RequestIndex,
    plugin: BackendId,
    basis: fsl_replay_base::proof_result::ProofBasis,
    claim: &fsl_semantics::check::CheckedHybridClaim,
) -> Result<TerminalRecord, fsl_replay_base::proof_result::PluginResultRefusal> {
    let decision = fsl_replay_certificate_check::hybrid::hybrid_plugin_proof_record(
        request_index,
        plugin,
        basis,
        claim,
    )?;
    let (index, backend, value) = decision.into_parts();
    Ok(settled_record(
        index,
        backend,
        value,
        SettledEvidence::default(),
    ))
}

/// The evidence a first-party proof carries beside its value: the accepted
/// certificate and the documents the checker accepted.
#[derive(Debug, Default)]
pub(crate) struct SettledEvidence {
    /// The certificate accepted for an exact probabilistic proof.
    pub exact_certificate: Option<Box<ExactProbabilityCertificate>>,
    /// The accepted canonical document of the claim's side.
    pub exact_certificate_document: Option<Box<[u8]>>,
    /// The other side's accepted document of a `ValueBounds` proof.
    pub exact_counterpart_document: Option<Box<[u8]>>,
}

/// What a settlement retains beside its terminal value: the warnings source,
/// the cancellation authority captured at the verdict and the diagnostic
/// stream. Each absent member leaves the record's own member as it was.
#[derive(Debug, Default)]
pub(crate) struct RetainedProvenance {
    /// The admitted load-buffering warning source.
    pub warnings: Option<RetainedWarningSource>,
    /// The cancellation authority of the verdict phase.
    pub verdict_cancellation: Option<VerdictCancellation>,
    /// The original completion and cause stream.
    pub load_buffering_diagnostics: Option<RecordedDiagnosticStream>,
}

/// The record of `value` produced by `backend`, with `evidence`. A `refuted`
/// value is not settled here: the record settles `failed` with the
/// `runtime_invariant` diagnostic, the way an invalid not-Markov cause does.
/// [`refuted_record`] is the only way to a `refuted` record.
#[implements("FR-289-AC-3")]
pub(crate) fn settled_record(
    request_index: RequestIndex,
    backend: BackendId,
    value: TerminalValue,
    evidence: SettledEvidence,
) -> TerminalRecord {
    if matches!(value.native_value(), TerminalValue::Refuted) {
        return TerminalRecord::failed(request_index, backend).with_diagnostic(Some(
            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
        ));
    }
    let mut record = TerminalRecord::failed(request_index, backend);
    record.write_settlement(
        Authority(()),
        SettlementWrite::Verdict(
            value,
            None,
            evidence.exact_certificate,
            evidence.exact_certificate_document,
            evidence.exact_counterpart_document,
        ),
    );
    record
}

/// The `refuted` record of an item produced by `backend`, with the replay
/// result that reproduced it, when the settlement keeps one. The caller holds
/// the evidence that earns the verdict (FSpec FR-483-AC-3, FR-289-AC-3): a
/// reproduced token, the replay of a plugin's counterexample, or a settlement
/// whose counterexample the replay reproduced.
#[implements("FR-289-AC-3")]
pub(crate) fn refuted_record(
    request_index: RequestIndex,
    backend: BackendId,
    replay: Option<ReplayResult>,
) -> TerminalRecord {
    let mut record = TerminalRecord::failed(request_index, backend);
    record.write_settlement(
        Authority(()),
        SettlementWrite::Verdict(TerminalValue::Refuted, replay.map(Box::new), None, None, None),
    );
    record
}

/// Transfer a closed native result's original value without replacing its
/// retained source handle. Callers have already established the refutation
/// under that result's own checked selection.
#[implements("FR-289-AC-3")]
pub(crate) fn checked_record_value(
    request_index: RequestIndex,
    backend: BackendId,
    value: TerminalValue,
) -> TerminalRecord {
    let mut record = TerminalRecord::failed(request_index, backend);
    record.write_settlement(
        Authority(()),
        SettlementWrite::Verdict(value, None, None, None, None),
    );
    record
}

/// Retain native protocol observations without copying its structural key.
#[implements("FR-289-AC-3")]
pub(crate) fn protocol_metadata(
    mut record: TerminalRecord,
    key: std::sync::Arc<fsl_replay_base::proof_result::protocol_key::ProtocolAnalysisKey>,
    root: Option<filament_semantic_value::value_path::RuntimeValuePath>,
) -> TerminalRecord {
    record.write_settlement(Authority(()), SettlementWrite::ProtocolMetadata(key, root));
    record
}

/// `record` with the members `provenance` names.
#[implements(
    "FR-226-AC-6",
    "FR-226-AC-13",
    "FSpec-FR-331-AC-79",
    "FSpec-FR-331-AC-82",
    "FSpec-FR-331-AC-87"
)]
pub(crate) fn record_provenance(
    mut record: TerminalRecord,
    provenance: RetainedProvenance,
) -> TerminalRecord {
    record.write_settlement(
        Authority(()),
        SettlementWrite::Provenance(
            provenance.warnings,
            provenance.verdict_cancellation,
            provenance.load_buffering_diagnostics,
        ),
    );
    record
}

/// Set what the SMT backend reported of its independent cross-check.
#[implements("FR-290-AC-16")]
pub(crate) fn set_cross_check(record: &mut TerminalRecord, run: CrossCheckRun) {
    record.write_settlement(Authority(()), SettlementWrite::CrossCheck(run));
}

/// Keep provenance and discard evidence when the solver reports a disagreement.
#[implements("FR-290-AC-16", "FR-226-AC-6", "FR-226-AC-13")]
pub(crate) fn cross_check_disagreement(
    mut record: TerminalRecord,
    cause: InconclusiveCause,
) -> TerminalRecord {
    record.write_settlement(Authority(()), SettlementWrite::Disagreement(cause));
    record
}

pub(crate) fn attach_warnings(
    warnings: RecordWarnings,
    mut record: TerminalRecord,
) -> TerminalRecord {
    record.write_settlement(Authority(()), SettlementWrite::Warnings(warnings));
    record
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::result::WitnessArmResult;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    fn violating_replay() -> ReplayResult {
        ReplayResult::Witness(WitnessArmResult::settle_range_violation(
            None,
            Vec::new(),
            fsl_replay_base::limits::spine_limits::default_accounting(0),
        ))
    }

    fn refused(value: TerminalValue) {
        let record = settled_record(
            RequestIndex::new(4),
            BackendId::new("kit-backend"),
            value,
            SettledEvidence::default(),
        );
        assert!(matches!(record.value(), TerminalValue::Failed));
        assert_eq!(
            record.diagnostic(),
            Some(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken"
            ))
        );
        assert!(record.replay_result().is_none());
    }

    /// The kit's `settled_record` is not a way to a `refuted` record.
    #[trace("TC-773", "FR-289-AC-3")]
    #[test]
    fn settled_record_refuses_a_plain_refuted_value() {
        refused(TerminalValue::Refuted);
    }

    /// A shared handle to `refuted` is refused the same way as the plain value.
    #[trace("TC-773", "FR-289-AC-3")]
    #[test]
    fn settled_record_refuses_a_shared_refuted_value() {
        refused(TerminalValue::Shared(Arc::new(TerminalValue::Refuted)));
    }

    /// `refuted_record` keeps the replay result it is given.
    #[trace("TC-773", "FR-289-AC-3")]
    #[test]
    fn refuted_record_retains_the_replay_it_receives() {
        let replay = violating_replay();
        let charges = replay.charges();
        let record = refuted_record(
            RequestIndex::new(4),
            BackendId::new("kit-backend"),
            Some(replay),
        );
        assert!(matches!(record.value(), TerminalValue::Refuted));
        assert_eq!(record.backend().map(BackendId::as_str), Some("kit-backend"));
        let Some(ReplayResult::Witness(kept)) = record.replay_result() else {
            panic!("the replay result must be retained");
        };
        assert_eq!(kept.charges(), charges);
    }
}
