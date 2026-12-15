// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hybrid terminal issuance from the original selected checked claim.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_replay_base::proof_result::transfer_context::{TransferContextInput, TransferOwner};
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_certificate_check::hybrid::{CertificateRecord, HybridSettlement, HybridVerdict};
use fsl_replay_certificate_check::hybrid_replay::{
    HybridCertificate, HybridCounterexample, HybridReplayMeter, HybridReplayRefusal,
};

use crate::settling::{refuted_record, retain_transfer_context, settled_record, SettledEvidence};
use crate::TerminalRecord;
use ix_trace_rs::implements;

/// The original request or checked result which could not be sealed.
#[derive(Debug)]
pub enum HybridTerminalRefusal {
    /// The requested occurrence is not a hybrid claim of this checked owner.
    ForeignClaim(HybridVerdict),
    /// Unsupported constructs retain the analyzer's existing located policy.
    Unsupported(fsl_replay_certificate_check::hybrid::UnsupportedConstruct),
    /// The original native replay or certificate refusal.
    Native(HybridReplayRefusal),
    /// Provider trust was requested after a shared proof had already been frozen.
    CertificationPhase(HybridSettlement),
    /// A violated result without its native counterexample is never issued.
    MissingCounterexample(HybridSettlement),
    /// The invocation owner refused the newly retained original context.
    Retention(HybridSettlement, OutputAdmissionFailure),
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
    package: &CheckedPackage,
    occurrence: &OccurrenceKey,
    verdict: HybridVerdict,
    certificate: Option<&HybridCertificate>,
    party: fsl_route::ProviderParty,
    meter: &mut HybridReplayMeter,
    output: &mut OutputAdmission,
) -> Result<
    (
        TerminalRecord,
        Option<HybridCounterexample>,
        Option<CertificateRecord>,
    ),
    HybridTerminalRefusal,
> {
    let graph = package.checker_record();
    let Some(position) = graph
        .hybrid_claim_sites()
        .iter()
        .position(|site| &site.identity == occurrence.node() && &site.claim == occurrence.origin())
    else {
        return Err(HybridTerminalRefusal::ForeignClaim(verdict));
    };
    let Some(claim) = graph.hybrid_claims().get(position) else {
        return Err(HybridTerminalRefusal::ForeignClaim(verdict));
    };
    let settled = match verdict {
        HybridVerdict::Solved(result) => {
            result.settle_certified(graph, claim, certificate, meter, output)
        }
        HybridVerdict::Refuted(candidate) => HybridSettlement::from_provider_certified(
            graph,
            claim,
            *candidate,
            certificate,
            meter,
            output,
        ),
        HybridVerdict::Unsupported(construct) => {
            return Err(HybridTerminalRefusal::Unsupported(construct))
        }
    }
    .map_err(HybridTerminalRefusal::Native)?;
    let settled = settled
        .for_provider_party(party)
        .map_err(HybridTerminalRefusal::CertificationPhase)?;
    if matches!(settled.value().native_value(), TerminalValue::Refuted)
        && settled.counterexample().is_none()
    {
        return Err(HybridTerminalRefusal::MissingCounterexample(settled));
    }
    let decisive = matches!(
        settled.value().native_value(),
        TerminalValue::Proved { .. } | TerminalValue::Refuted
    );
    let admitted = if decisive {
        output.admit_work(1).and_then(|()| {
            output.admit_output_materialization(
                std::mem::size_of::<TransferContextInput>()
                    .saturating_add(2 * std::mem::size_of::<usize>())
                    .saturating_add(occurrence.origin().role().as_str().len()),
            )
        })
    } else {
        Ok(())
    };
    if let Err(failure) = admitted {
        return Err(HybridTerminalRefusal::Retention(settled, failure));
    }
    let (value, counterexample, certificate) = settled.into_observations();
    let context = decisive.then(|| {
        std::sync::Arc::new(TransferContextInput {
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
    });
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
