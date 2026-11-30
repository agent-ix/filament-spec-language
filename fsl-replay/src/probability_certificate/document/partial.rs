// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claim-side lower documents read their named states and successors,
//! independently of whether the caller can enumerate the whole product.

use super::*;

/// Whether the base has a named-state checking scope for a lower document.
#[implements("FR-201-AC-66", "FR-201-AC-68")]
pub(super) fn admits(claim: &CheckedProbabilisticClaim, cyclic_dtmc: bool) -> bool {
    if fsl_semantics::check::TemporalProfile::from_identity(claim.profile.identity())
        != Some(fsl_semantics::check::TemporalProfile::InfiniteTrace)
    {
        return false;
    }
    match claim.form {
        ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        } => true,
        ProbForm::ExpectedReward { .. } => !cyclic_dtmc,
        _ => false,
    }
}

/// The graph of the states `rows` name and their successors.
/// `exhausted` stands wherever that part
/// cannot show the document: more states named than `max_states` admits, a
/// base with no partial form, or a named or listed target key the part does
/// not reach.
#[allow(clippy::too_many_arguments)]
#[implements("FR-201-AC-66", "FR-201-AC-67", "FR-201-AC-68")]
pub(super) fn explored_subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    cyclic_dtmc: bool,
    rows: &[ExactProbabilityValue],
    targets: &[ProbabilityProductKey],
    exhausted: ProbabilityDocumentError,
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
    control: &super::super::reward::RewardControl<'_>,
) -> Result<SubjectGraph, ProbabilityDocumentError> {
    if rows.len() > limits.states {
        return Err(exhausted);
    }
    let mut named = BTreeSet::new();
    for row in rows {
        poll(cancel)?;
        super::super::cyclic::charge(
            storage,
            limits.storage_bytes,
            row.state
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
        )?;
        named.insert(row.state.clone());
    }
    let subject = match subject_graph_with_identity(
        system,
        claims,
        item,
        limits,
        cancel,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        cyclic_dtmc,
        false,
        Some(&named),
        meter,
        storage,
        control,
    ) {
        Err(
            ProbabilityDocumentError::Unsupported
            | ProbabilityDocumentError::Graph(ExactProbabilityGraphError::Cycle),
        ) => return Err(exhausted),
        other => other?,
    };
    let graph = &subject.0;
    if named
        .iter()
        .chain(targets)
        .any(|key| !graph.states.contains_key(key))
    {
        return Err(exhausted);
    }
    Ok(subject)
}
