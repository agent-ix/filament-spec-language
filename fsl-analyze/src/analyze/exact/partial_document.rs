// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own `lower` proof over a partial product (FR-1051 P-3,
//! FSpec FR-411 "Evidence on a partial product", FR-1042 "Document"): where
//! the whole document fits it ranks the named states alone; where
//! `max_states` stops the whole graph it is the document over the states
//! the certificate names and their successors, ranked from that explored
//! part. The checker reads the same part with its own code; neither calls
//! the other.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use fsl_engine_probabilistic::exact_probabilistic::{Fail, ItemExec};
use fsl_eval::simulation::model::ModelSystem;
use fsl_package::ObligationIdentity;
use fsl_replay::{
    ExactProbabilityCertificate, ExactProbabilityGraphError, ExactProbabilityValue,
    ProbabilityCertificateDocument, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityDocumentLimits, ProbabilityProofDocument, ProofProfile,
};
use ix_trace_rs::implements;

use super::model_graph::{poll, Graph};
use super::proof_document::{charged_members, proof_base, subject, Cx};

/// The first `cyclic_dtmc` flag a partial product's `lower` document tries:
/// the cyclic chain for an `eventually`, the acyclic profile for an expected
/// reward. A cyclic reward may retry the cyclic chain profile.
#[implements("FR-1042-AC-11", "FR-1042-AC-25")]
pub(super) fn chain_of(claim: fsl_replay::ClaimRef<'_>) -> Option<bool> {
    match claim.form() {
        ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        } => Some(true),
        ProbForm::ExpectedReward { .. } => Some(false),
        _ => None,
    }
}

test_support_public!(pub(super),
    /// The producer's `lower` proof of `claim` over a partial product.
    ///
    /// # Errors
    /// The whole document's refusal other than the states ceiling; that
    /// ceiling where the explored part cannot show the document (more named
    /// states than `max_states`, a form with no partial base, or a named state
    /// the part does not reach); and as the explored part's graph build.
    #[implements(
    "FR-1042-AC-11",
    "FR-1042-AC-25",
    "FR-1042-AC-26",
    "FR-203-AC-29",
    "FR-203-AC-38",
    "FR-203-AC-39"
    )]
fn partial_lower_proof_document<'exec>(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    limits: ProbabilityDocumentLimits,
    exec: &'exec ItemExec<'exec>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    // Both attempts share one execution context and storage ledger.
    let mut cx = Cx::new(limits, exec);
    let exhausted = match proof_base(system, claim, item, certificate, &[], &mut cx) {
        Err(
            error @ ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                ..
            },
        ) => error,
        Ok(mut base) => {
            // The whole document fits: a `lower` ranks the named states
            // alone; the cyclic and fair MDP profiles keep their ranks.
            if base.profile == ProofProfile::Exact {
                let named: BTreeSet<_> = base
                    .document
                    .values
                    .iter()
                    .map(|row| row.state.clone())
                    .collect();
                base.document
                    .ranking
                    .retain(|(state, _)| named.contains(state));
            }
            return Ok(base.assemble());
        }
        Err(error) => return Err(error),
    };
    if certificate.values.len() > limits.states {
        return Err(exhausted);
    }
    if matches!(claim.scheduler(), ProbScheduler::Every)
        && matches!(
            claim.form(),
            ProbForm::Reach {
                target: ReachTarget::Eventually(_),
                ..
            } | ProbForm::ExpectedReward { .. }
        )
    {
        return super::proof_mdp::partial_lower(system, claim, item, certificate, &mut cx);
    }
    let Some(mut chain) = chain_of(claim) else {
        return Err(exhausted);
    };
    let mut named = BTreeSet::new();
    for row in &certificate.values {
        poll(exec.cancel())?;
        cx.charge(
            row.state
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<fsl_replay::ProbabilityProductKey>()),
        )?;
        named.insert(row.state.as_bytes().to_vec());
    }
    let first = subject(system, claim, &mut cx, chain, Some(&named));
    let part = match first {
        Err(
            ProbabilityDocumentError::Unsupported
            | ProbabilityDocumentError::Graph(ExactProbabilityGraphError::Cycle),
        ) if matches!(claim.form(), ProbForm::ExpectedReward { .. }) => {
            chain = true;
            subject(system, claim, &mut cx, chain, Some(&named))?
        }
        Err(
            ProbabilityDocumentError::Unsupported
            | ProbabilityDocumentError::Graph(ExactProbabilityGraphError::Cycle),
        ) => return Err(exhausted),
        other => other?,
    };
    if named
        .iter()
        .any(|label| !part.graph.states.contains_key(label))
    {
        return Err(exhausted);
    }
    let ranks = if matches!(claim.form(), ProbForm::ExpectedReward { .. }) {
        // A lower reward needs no properness witness: a non-reaching run has
        // infinite reward, and omitted successors contribute zero.
        BTreeMap::new()
    } else if chain {
        named_progress(&part.graph, &certificate.values, &mut cx)?
    } else {
        let heights = part
            .ranks
            .as_ref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        certificate
            .values
            .iter()
            .map(|row| {
                heights
                    .get(row.state.as_bytes())
                    .map(|height| (row.state.as_bytes().to_vec(), *height))
                    .ok_or(ProbabilityDocumentError::Malformed)
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?
    };
    let retained = charged_members(&part.graph, &[], &certificate.values, ranks, &mut cx)?;
    Ok(fsl_replay::assemble_probability_proof_document(
        ProbabilityCertificateDocument {
            cyclic_dtmc: chain,
            identity: item.clone(),
            targets: retained.targets,
            event: None,
            failures: Vec::new(),
            reward: part.reward,
            optimization: part.optimization,
            timed: None,
            values: retained.values,
            ranking: retained.ranking,
            policy: None,
        },
        ProofProfile::Exact,
        Vec::new(),
    ))
}
);

/// Each named state's distance to a named target through named states of
/// positive value, and 0 where none leads to one: a `lower` shows progress
/// through those alone, since an unnamed successor counts as 0.
#[implements("FR-1042-AC-25")]
fn named_progress(
    graph: &Graph,
    rows: &[ExactProbabilityValue],
    cx: &mut Cx<'_>,
) -> Result<BTreeMap<Vec<u8>, u64>, ProbabilityDocumentError> {
    let mut reverse = BTreeMap::<&[u8], Vec<&[u8]>>::new();
    let mut distances = BTreeMap::<&[u8], u64>::new();
    let mut pending = VecDeque::new();
    let zero = super::proof_document::rational(0, cx)?;
    for row in rows {
        let positive = match super::arithmetic::compare(cx.exec, &row.value, &zero) {
            Ok(ordering) => ordering == std::cmp::Ordering::Greater,
            Err(Fail::Stopped(record)) => {
                return Err(ProbabilityDocumentError::Stopped(record))
            }
            Err(Fail::Kernel(_)) => {
                return Err(ProbabilityDocumentError::Malformed)
            }
        };
        if !positive {
            continue;
        }
        let label = row.state.as_bytes();
        let node = graph
            .states
            .get(label)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if node.terminal == Some(true) {
            distances.insert(label, 0);
            pending.push_back((label, 0_u64));
        }
        for edge in node.choices.iter().flatten() {
            cx.tick()?;
            reverse
                .entry(edge.target.as_slice())
                .or_default()
                .push(label);
        }
    }
    while let Some((label, distance)) = pending.pop_front() {
        let next = distance.saturating_add(1);
        for previous in reverse.get(label).into_iter().flatten() {
            cx.tick()?;
            if !distances.contains_key(previous) {
                distances.insert(previous, next);
                pending.push_back((previous, next));
            }
        }
    }
    Ok(rows
        .iter()
        .map(|row| {
            let label = row.state.as_bytes();
            (label.to_vec(), distances.get(label).copied().unwrap_or(0))
        })
        .collect())
}
