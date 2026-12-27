// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private writes of settlement decisions and their retained evidence.

use crate::TerminalRecord;
use filament_semantic_value::catalog::CatalogCode;
use fsl_replay_base::proof_result::settling::SettlementWrite;
use fsl_replay_base::proof_result::{CrossCheckRun, RetainedWarningSource, TerminalValue};
use fsl_replay_base::proof_result::{InconclusiveCause, RecordWarnings};

/// A successful verdict already classified by the linked runtime.
pub enum LinkedMemberSuccess {
    /// Kani completed the member with positive goal evidence.
    Kani(std::num::NonZeroU32),
    /// Verus verified the member with the selected executable and arguments.
    Verus {
        function: Vec<String>,
        tool: fsl_replay_base::proof_result::VerusProofTool,
    },
}

/// Report tied to the linked invocation's original request and emitted member.
pub struct LinkedMemberReport<'a> {
    pub index: fsl_foundation::RequestIndex,
    pub obligation: &'a fsl_package::ObligationIdentity,
    pub position: usize,
    pub artifact: &'a str,
    pub success: LinkedMemberSuccess,
}

/// Consume all successful reports from the linked execution and settle once.
#[implements("FSpec-FR-331-AC-91", "FSpec-FR-331-AC-99")]
pub fn settle_linked_proof(
    scope: fsl_package::AdmittedProofScope<'_>,
    reports: Vec<LinkedMemberReport<'_>>,
) -> Result<TerminalRecord, fsl_replay_base::proof_result::TerminalRecordRefusal> {
    use fsl_replay_base::proof_result::{
        Certification, ProofBasis, TerminalRecordRefusal::WrongLinkedBasis,
    };

    if reports.is_empty() || reports.len() != scope.member_count() {
        return Err(WrongLinkedBasis);
    }
    let mut checks = 0u32;
    let mut verus = None;
    for (position, report) in reports.into_iter().enumerate() {
        if scope.index() != report.index
            || scope.obligation() != report.obligation
            || position != report.position
            || scope.member_artifact(position) != Some(report.artifact)
        {
            return Err(WrongLinkedBasis);
        }
        match (scope.backend().as_str(), report.success) {
            ("kani", LinkedMemberSuccess::Kani(success)) => {
                checks = checks.checked_add(success.get()).ok_or(WrongLinkedBasis)?;
            }
            ("verus", LinkedMemberSuccess::Verus { function, tool })
                if scope.member_count() == 1
                    && scope.matches_verus_function(&function)
                    && tool.name == "verus"
                    && !tool.version.is_empty() =>
            {
                verus = Some(ProofBasis::Verus { function, tool });
            }
            _ => return Err(WrongLinkedBasis),
        }
    }
    let basis = verus.unwrap_or(ProofBasis::Checks {
        success_checks: checks,
    });
    let (index, backend, scope) = scope.into_parts();
    Ok(settled_record(
        index,
        backend,
        TerminalValue::Proved {
            basis: ProofBasis::Linked {
                basis: Box::new(basis),
                scope,
            },
            certification: Certification::Uncertified,
        },
        SettledEvidence::default(),
    ))
}

/// Preserve deadline and caller cancellation in the common stop shape.
pub(crate) fn cancellation_stop(
    cause: filament_exact::CancelCause,
) -> fsl_foundation::stop_record::StopRecord {
    fsl_foundation::stop_record::StopRecord::from_kernel(
        filament_exact::Stop::Cancelled { cause },
        "storage.workspace_bytes",
    )
    .expect("a deadline or cancellation maps to a stop record")
}

/// The only issuer of settlement writes. No instance leaves this module.
#[derive(Debug)]
pub struct Authority(());

/// Original transfer premise identity, sealed by this settlement owner.
pub(crate) type TransferContext =
    fsl_replay_base::proof_result::transfer_context::TransferContextInput;

/// Fund the new context owner and its copied source labels before settlement
/// consumes the original outcome. Node identities clone admitted shared handles.
#[implements("FR-1030-AC-13", "FSpec-FR-331-AC-87")]
pub(crate) fn reserve_transfer_context(
    package: &str,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    binding: &fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'_>,
    abstract_initial: Option<&[fsl_semantics::model::observation::DocumentRef]>,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::StorageLease, filament_exact::Stop> {
    let mut bytes = fsl_replay_base::proof_result::shared_storage_bytes::<TransferContext>()
        .saturating_add(package.len())
        .saturating_add(claim.origin().role().as_str().len());
    for document in binding
        .initial
        .iter()
        .chain(binding.universe_selectors.iter())
        .chain(abstract_initial.into_iter().flatten())
    {
        bytes = bytes
            .saturating_add(std::mem::size_of_val(document))
            .saturating_add(document.authority.len())
            .saturating_add(document.identity.len());
    }
    for (document, value) in binding.snapshots {
        bytes = bytes
            .saturating_add(std::mem::size_of_val(document))
            .saturating_add(document.authority.len())
            .saturating_add(document.identity.len())
            .saturating_add(std::mem::size_of_val(value))
            .saturating_add(value.len());
    }
    for universe in &binding.universes {
        bytes = bytes
            .saturating_add(std::mem::size_of_val(universe))
            .saturating_add(universe.population.package.len())
            .saturating_add(universe.population.node.len());
        for key in &universe.keys {
            bytes = bytes
                .saturating_add(std::mem::size_of_val(key))
                .saturating_add(key.len());
        }
    }
    storage.reserve(filament_exact::length_amount(bytes))
}

/// The checked claim side of a transfer context: the claim, its subject
/// binding, the abstract initial documents of a refinement, and whether the
/// run explored the stutter closure.
pub(crate) struct TransferSubject<'s, 'b> {
    pub(crate) claim: &'s filament_semantic_value::provenance::OccurrenceKey,
    pub(crate) binding: &'s fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'b>,
    pub(crate) abstract_initial: Option<&'s [fsl_semantics::model::observation::DocumentRef]>,
    pub(crate) stutter_closure: bool,
}

#[implements("FR-1030-AC-13")]
pub(crate) fn transfer_context(
    owner: fsl_replay_base::proof_result::transfer_context::TransferOwner,
    subject: TransferSubject<'_, '_>,
    value: &TerminalValue,
    kind: filament_checked::model::capability::Capability,
    contract: Option<fsl_replay_base::contract_check::vocabulary::ContractClaim>,
    contract_query: Option<fsl_replay_base::proof_result::certificate_locus::QueryPart>,
    storage: filament_exact::StorageLease,
) -> std::sync::Arc<TransferContext> {
    let TransferSubject {
        claim,
        binding,
        abstract_initial,
        stutter_closure,
    } = subject;
    std::sync::Arc::new(TransferContext {
        storage,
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

/// Settle the independent coverage decision against the original request,
/// under the replay's `bounds`.
///
/// # Errors
///
/// The outer error is the replay's own refusal or stop, carried as it was
/// met; the inner one is the plugin result's refusal.
pub fn hybrid_plugin_proof_record(
    request_index: RequestIndex,
    plugin: BackendId,
    basis: fsl_replay_base::proof_result::ProofBasis,
    claim: &fsl_semantics::check::CheckedHybridClaim,
    bounds: &fsl_replay_certificate_check::hybrid_replay::HybridReplayBounds,
) -> Result<
    Result<TerminalRecord, fsl_replay_base::proof_result::PluginResultRefusal>,
    fsl_replay_certificate_check::hybrid_replay::HybridReplayRefusal,
> {
    let decision = fsl_replay_certificate_check::hybrid::hybrid_plugin_proof_record(
        request_index,
        plugin,
        basis,
        claim,
        bounds,
    )?;
    Ok(decision.map(|decision| {
        let (index, backend, value) = decision.into_parts();
        settled_record(index, backend, value, SettledEvidence::default())
    }))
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
/// The incomplete cause of a kernel stop the settlement carries: a
/// cancellation as itself, every other route stop as its record, and a
/// failed allocation as resource exhaustion. `None` is a semantic stop,
/// which is no route stop: the caller settles it as the broken invariant
/// it is.
#[implements("FR-255-AC-1")]
pub(crate) fn stop_cause(
    exec: &fsl_foundation::exec::Exec<'_>,
    stop: filament_exact::Stop,
) -> Option<fsl_replay_base::result::terminal_data::IncompleteCause> {
    cause_of(stop, |stop| exec.stop_record(stop))
}

/// [`stop_cause`] for a stop raised under an evaluator context: its record is
/// the context's portable record.
pub(crate) fn ctx_stop_cause(
    ctx: &fsl_eval::context::EvalContext<'_>,
    stop: filament_exact::Stop,
) -> Option<fsl_replay_base::result::terminal_data::IncompleteCause> {
    cause_of(stop, |stop| ctx.portable_stop(stop, None))
}

fn cause_of(
    stop: filament_exact::Stop,
    record: impl FnOnce(
        filament_exact::Stop,
    ) -> Result<
        Box<fsl_foundation::stop_record::StopRecord>,
        fsl_foundation::stop_record::NotAStop,
    >,
) -> Option<fsl_replay_base::result::terminal_data::IncompleteCause> {
    use fsl_replay_base::result::terminal_data::IncompleteCause;
    match stop {
        filament_exact::Stop::Cancelled { cause } => Some(IncompleteCause::Stopped {
            stop: Box::new(cancellation_stop(cause)),
        }),
        other => match record(other) {
            Ok(stop) => Some(IncompleteCause::Stopped { stop }),
            Err(fsl_foundation::stop_record::NotAStop(filament_exact::Stop::Physical(_))) => {
                Some(IncompleteCause::ResourceExhausted)
            }
            Err(_) => None,
        },
    }
}

/// A copy of `subject` for a request that owns its subject: the proof bounds
/// are copied under `ctx`'s bounds and builder storage, reserved before the
/// list grows; the binding and the shared identity ledger handle are the
/// original's.
#[implements("FR-289-AC-3")]
pub(crate) fn copy_subject<'a>(
    subject: &fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'a>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<
    fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'a>,
    filament_exact::Stop,
> {
    let mut proof_bounds = Vec::new();
    proof_bounds
        .try_reserve_exact(subject.proof_bounds.len())
        .map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: subject
                    .proof_bounds
                    .len()
                    .saturating_mul(std::mem::size_of::<fsl_foundation::bound::ProofBound>()),
            })
        })?;
    for bound in &subject.proof_bounds {
        ctx.bounds().poll()?;
        proof_bounds.push(bound.checked_copy(ctx.bounds(), ctx.builder())?);
    }
    Ok(
        fsl_replay_base::certificate::subject::vocabulary::CheckedSubject {
            package: subject.package,
            binding: subject.binding.clone(),
            limits: subject.limits,
            proof_bounds,
            reference_budget: subject.reference_budget.clone(),
            expansions: subject.expansions.clone(),
        },
    )
}

/// A copy of a protocol `subject` whose model subject is copied as
/// [`copy_subject`] copies it.
pub(crate) fn copy_protocol_subject<'a>(
    subject: &fsl_eval::model_subject::ProtocolSubjectData<
        fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'a>,
    >,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<
    fsl_eval::model_subject::ProtocolSubjectData<
        fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'a>,
    >,
    filament_exact::Stop,
> {
    Ok(fsl_eval::model_subject::ProtocolSubjectData {
        model: copy_subject(&subject.model, ctx)?,
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    })
}

/// A copy of a product `subject`: each alias's model subject is copied as
/// [`copy_subject`] copies it, reserved before the list grows.
pub(crate) fn copy_product_subject<'a>(
    subject: &fsl_replay_base::certificate::subject::vocabulary::CheckedProductSubject<'a>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<
    fsl_replay_base::certificate::subject::vocabulary::CheckedProductSubject<'a>,
    filament_exact::Stop,
> {
    let mut subjects = Vec::new();
    subjects
        .try_reserve_exact(subject.subjects.len())
        .map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: subject.subjects.len().saturating_mul(std::mem::size_of::<
                    fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'a>,
                >()),
            })
        })?;
    for alias in &subject.subjects {
        ctx.bounds().poll()?;
        subjects.push(copy_subject(alias, ctx)?);
    }
    Ok(
        fsl_replay_base::certificate::subject::vocabulary::CheckedProductSubject {
            subjects,
            claim: subject.claim.clone(),
            position_limit: subject.position_limit,
        },
    )
}

/// The terminal record of a kernel stop: [`stop_cause`], or `failed` for a
/// stop that is no route stop.
pub(crate) fn stopped_record(
    index: RequestIndex,
    backend: BackendId,
    exec: &fsl_foundation::exec::Exec<'_>,
    stop: filament_exact::Stop,
) -> TerminalRecord {
    match stop_cause(exec, stop) {
        Some(cause) => TerminalRecord::incomplete(index, backend, cause),
        None => TerminalRecord::failed(index, backend),
    }
}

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
        SettlementWrite::Verdict(
            TerminalValue::Refuted,
            replay.map(Box::new),
            None,
            None,
            None,
        ),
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
    key: fsl_replay_base::proof_result::SharedOutput<
        fsl_replay_base::proof_result::protocol_key::ProtocolAnalysisKey,
    >,
    root: Option<(
        filament_semantic_value::value_path::RuntimeValuePath,
        filament_exact::StorageLease,
    )>,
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

    fn violating_replay() -> ReplayResult {
        ReplayResult::Witness(WitnessArmResult::settle_range_violation(None, Vec::new()))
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
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, 1024);
        let lease = fsl_replay_base::proof_result::RetainedOutput::<TerminalValue>::reserve(
            fsl_replay_base::test_support::fixture_bounds(),
            &storage,
        )
        .unwrap();
        refused(TerminalValue::Shared(
            fsl_replay_base::proof_result::RetainedOutput::from_reserved(
                TerminalValue::Refuted,
                lease,
            ),
        ));
    }

    /// `refuted_record` keeps the replay result it is given.
    #[trace("TC-773", "FR-289-AC-3")]
    #[test]
    fn refuted_record_retains_the_replay_it_receives() {
        let replay = violating_replay();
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
        assert_eq!(
            kept.category(),
            filament_semantic_value::catalog::Category::Violation
        );
    }
}
