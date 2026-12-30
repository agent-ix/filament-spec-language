// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native digital holding records consume their original immutable completion.

use fsl_eval::context::EvalContext;
use fsl_foundation::evidence::EvidenceMode;
use fsl_replay_base::proof_result::{Certification, ProofBasis, SettlementBasis};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_replay_engine::model_check::digital_graph_execution::DigitalGraphHolding;
use ix_trace_rs::implements;

use super::graph_settle::{record_of, retain_graph_binding_context, StateGraphRecord};
use super::settle::{row_inconclusive, row_proof};

/// Retain the digital engine's actual all-instances holding completion.
/// The caller cannot supply a basis, certification, verdict or replay result.
///
/// # Errors
/// Returns the SAME completion with its original typed retention refusal.
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
#[implements("FR-126-AC-33")]
pub fn settle_digital_graph_completion<'r, 'p>(
    completion: DigitalGraphHolding<'r, 'p>,
    evidence_mode: EvidenceMode,
    ctx: &EvalContext<'_>,
) -> Result<
    (StateGraphRecord, DigitalGraphHolding<'r, 'p>),
    Box<(DigitalGraphHolding<'r, 'p>, ReplayRefusal)>,
> {
    let request = completion.request();
    // Only the immutable native completion supplies the inexact search facts.
    // Reproduced refutations take the candidate route and remain decisive.
    let row = match completion.fingerprint() {
        Some((fingerprint_bits, fingerprint_seed, fingerprint_key_inputs)) => row_inconclusive(
            fsl_replay_base::proof_result::InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
            },
        ),
        None => row_proof(
            ProofBasis::Exhaustive,
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
    };
    let mut record = record_of(row, 0, request.method, None, None);
    record.witness_samples = request.witness_samples;
    record.independently_checked = completion.replay_reproduced();
    record.replay_reproduced = completion.replay_reproduced();
    if !evidence_mode.is_checked() {
        return Ok((record, completion));
    }
    match retain_graph_binding_context(
        &mut record,
        request.package,
        request.binding,
        request.proof_bounds,
        request.claim,
        ctx,
    ) {
        Ok(()) => Ok((record, completion)),
        Err(refusal) => Err(Box::new((completion, refusal))),
    }
}
