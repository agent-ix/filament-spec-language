// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hybrid terminal issuance from the original selected checked claim.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::transfer_context::{TransferContextInput, TransferOwner};
use fsl_replay_base::proof_result::{Certification, TerminalValue};
use fsl_replay_certificate_check::hybrid::{CertificateRecord, HybridSettlement, HybridVerdict};
use fsl_replay_certificate_check::hybrid_replay::{
    HybridBounds, HybridCertificate, HybridCounterexample, HybridReplayRefusal,
};

use crate::settling::{refuted_record, retain_transfer_context, settled_record, SettledEvidence};
use crate::TerminalRecord;
use ix_trace_rs::implements;

/// The original checked source owner or strictly admitted package selection.
#[derive(Clone, Copy)]
pub enum HybridTerminalSubject<'a> {
    /// Source selection retains its original graph for transfer custody.
    Source(&'a fsl_package::CheckedPackage),
    /// Package selection retains the native call-free hybrid admission.
    Package(&'a fsl_package::SelectedHybrid),
}

/// The original request or checked result which could not be sealed.
#[derive(Debug)]
pub enum HybridTerminalRefusal {
    /// The requested occurrence is not a hybrid claim of this checked owner.
    ForeignClaim(Box<HybridVerdict>),
    /// Unsupported constructs retain the analyzer's existing located policy.
    Unsupported(Box<fsl_replay_certificate_check::hybrid::UnsupportedConstruct>),
    /// The original native replay or certificate refusal.
    Native(Box<HybridReplayRefusal>),
    /// Provider trust was requested after a shared proof had already been frozen.
    CertificationPhase(Box<HybridSettlement>),
    /// A violated result without its native counterexample is never issued.
    MissingCounterexample(Box<HybridSettlement>),
    /// The invocation owner refused the newly retained original context.
    Retention(Box<HybridSettlement>, filament_exact::Stop),
}

/// Execute the existing hybrid settlement once against the original checked
/// occurrence, then privately seal that result. Prepared values and replay
/// observations are not accepted as terminal authority.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::{TerminalRecord, settle::TerminalRecordSettlement};
/// use fsl_replay_base::proof_result::TerminalValue;
/// use fsl_foundation::{RequestIndex, BackendId};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied() {
///     let _ = TerminalRecord::of_hybrid(RequestIndex::new(0), BackendId::new("provider"), TerminalValue::Refuted, None);
/// }
/// ```
#[allow(
    clippy::too_many_arguments,
    reason = "original hybrid selection, provider data and distinct native resources"
)]
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
pub fn settle_hybrid_answer(
    index: RequestIndex,
    backend: BackendId,
    subject: HybridTerminalSubject<'_>,
    occurrence: &OccurrenceKey,
    verdict: HybridVerdict,
    certificate: Option<&HybridCertificate>,
    party: fsl_route::ProviderParty,
    bounds: HybridBounds<'_>,
    ctx: &EvalContext<'_>,
) -> Result<
    (
        TerminalRecord,
        Option<HybridCounterexample>,
        Option<CertificateRecord>,
    ),
    HybridTerminalRefusal,
> {
    settle_hybrid_answer_with_evidence(
        index,
        backend,
        subject,
        occurrence,
        verdict,
        certificate,
        party,
        fsl_foundation::evidence::EvidenceMode::Checked,
        bounds,
        ctx,
    )
}

/// Settle a provider answer while retaining all answer-establishing replay
/// and certificate checks. The request evidence mode controls whether an
/// accepted provider proof is reported as independently certified and
/// whether the checked certificate record is returned for portable output.
#[implements("FR-750-AC-26", "FR-751-AC-11")]
#[allow(
    clippy::too_many_arguments,
    reason = "the settlement binds the original hybrid occurrence, provider result, evidence mode, and independent bounds"
)]
pub fn settle_hybrid_answer_with_evidence(
    index: RequestIndex,
    backend: BackendId,
    subject: HybridTerminalSubject<'_>,
    occurrence: &OccurrenceKey,
    verdict: HybridVerdict,
    certificate: Option<&HybridCertificate>,
    party: fsl_route::ProviderParty,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    bounds: HybridBounds<'_>,
    ctx: &EvalContext<'_>,
) -> Result<
    (
        TerminalRecord,
        Option<HybridCounterexample>,
        Option<CertificateRecord>,
    ),
    HybridTerminalRefusal,
> {
    let input = match subject {
        HybridTerminalSubject::Source(package) => {
            let graph = package.checker_record();
            let Some(position) = graph.hybrid_claim_sites().iter().position(|site| {
                &site.identity == occurrence.node() && &site.claim == occurrence.origin()
            }) else {
                return Err(HybridTerminalRefusal::ForeignClaim(Box::new(verdict)));
            };
            let Some(claim) = graph.hybrid_claims().get(position) else {
                return Err(HybridTerminalRefusal::ForeignClaim(Box::new(verdict)));
            };
            fsl_replay_certificate_check::hybrid_replay::HybridInput::source(graph, claim)
                .map_err(|refusal| HybridTerminalRefusal::Native(Box::new(refusal)))?
        }
        HybridTerminalSubject::Package(selected) => {
            if selected.occurrence() != occurrence {
                return Err(HybridTerminalRefusal::ForeignClaim(Box::new(verdict)));
            }
            fsl_replay_certificate_check::hybrid_replay::HybridInput::package(selected)
        }
    };
    let settled = match verdict {
        HybridVerdict::Solved(result) => result.settle_certified_for_with_record(
            input,
            certificate,
            bounds,
            evidence_mode.is_checked(),
        ),
        HybridVerdict::Refuted(candidate) => {
            HybridSettlement::from_provider_certified_for_with_record(
                input,
                *candidate,
                certificate,
                bounds,
                evidence_mode.is_checked(),
            )
        }
        HybridVerdict::Unsupported(construct) => {
            return Err(HybridTerminalRefusal::Unsupported(Box::new(construct)))
        }
    }
    .map_err(|refusal| HybridTerminalRefusal::Native(Box::new(refusal)))?;
    let settled = settled
        .for_provider_party(party)
        .map_err(HybridTerminalRefusal::CertificationPhase)?;
    if matches!(settled.value().native_value(), TerminalValue::Refuted)
        && settled.counterexample().is_none()
    {
        return Err(HybridTerminalRefusal::MissingCounterexample(Box::new(
            settled,
        )));
    }
    let decisive = matches!(
        settled.value().native_value(),
        TerminalValue::Proved { .. } | TerminalValue::Refuted
    );
    let storage = if decisive && matches!(subject, HybridTerminalSubject::Source(_)) {
        let bytes = fsl_replay_base::proof_result::shared_storage_bytes::<TransferContextInput>()
            .saturating_add(occurrence.origin().role().as_str().len());
        match ctx
            .bounds()
            .poll()
            .and_then(|()| ctx.builder().reserve(filament_exact::length_amount(bytes)))
        {
            Ok(storage) => Some(storage),
            Err(stop) => return Err(HybridTerminalRefusal::Retention(Box::new(settled), stop)),
        }
    } else {
        None
    };
    let (mut value, counterexample, mut certificate) = settled.into_observations();
    if !evidence_mode.is_checked() {
        value = match value {
            TerminalValue::Proved { basis, .. } => TerminalValue::Proved {
                basis,
                certification: if party == fsl_route::ProviderParty::ThirdParty {
                    Certification::Trusted
                } else {
                    // The mandatory certificate check still guards the
                    // verdict, but Off does not claim independent proof
                    // certification.
                    Certification::Uncertified
                },
            },
            other => other,
        };
        certificate = None;
    }
    let context = match (storage, subject) {
        (Some(storage), HybridTerminalSubject::Source(package)) => Some({
            std::sync::Arc::new(TransferContextInput {
                storage,
                owner: TransferOwner::Source(package.shared_graph()),
                claim: occurrence.clone(),
                kind: filament_checked::model::capability::Capability::TemporalSatisfaction,
                contract: None,
                contract_query: None,
                initial: Vec::new(),
                universe_selectors: Vec::new(),
                universes: Vec::new(),
                documents: Vec::new(),
                abstract_initial: None,
                stutter_closure: false,
                label: fsl_replay_base::outcome::label::ItemLabel::of(&value),
                certification: value.certification(),
            })
        }),
        _ => None,
    };
    let record = if matches!(value.native_value(), TerminalValue::Refuted) {
        refuted_record(index, backend, None)
    } else {
        settled_record(index, backend, value, SettledEvidence::default())
    };
    Ok((
        retain_transfer_context(record, context),
        counterexample,
        certificate,
    ))
}
