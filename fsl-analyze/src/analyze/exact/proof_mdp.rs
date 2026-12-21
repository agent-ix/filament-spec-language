// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own cyclic MDP proof document (FR-1051 P-3, FR-201
//! "cyclic MDP", FR-200, FR-1041): the stopped graph over every action, the
//! offered values checked against each action's exact sum, and the progress
//! ranks derived from those sums, with a fair minimum's zero states `U`
//! (the non-target states of a maximal fair end component) ranked zero. The
//! checker derives and checks the same members with its own code; neither
//! calls the other.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use filament_exact::Rational;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, ScheduledIdentity};
use fsl_package_base::ObligationIdentity;
use fsl_replay::{
    ExactProbabilityCertificate, ExactProbabilityValue, ProbabilityCertificateDocument,
    ProbabilityDocumentError, ProbabilityObjective, ProbabilityProductKey,
};
use ix_trace_rs::implements;

use super::model_graph::{poll, Graph};
use super::proof_document::{
    arithmetic, claim_bound, claim_optimization, compare, graph, infinite_trace, key, rank_limit,
    rational, state_classes, state_event, untimed, violated_values, Ask, Cx, MAX_RANK,
};
use super::reward_admission::{self, Profile};

type Values = BTreeMap<Vec<u8>, Rational>;
type Sums = BTreeMap<Vec<u8>, Vec<Rational>>;

fn owned_copy(value: &Rational, cx: &Cx<'_, '_>) -> Result<Rational, ProbabilityDocumentError> {
    super::arithmetic::owned_copy(cx.exec, value).map_err(|fail| match fail {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    })
}

fn copy_boxed(
    value: &filament_exact::StorageBox<Rational>,
    cx: &Cx<'_, '_>,
) -> Result<Rational, ProbabilityDocumentError> {
    super::arithmetic::copy_boxed(cx.exec, value).map_err(|fail| match fail {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    })
}

fn claim_subject_error(error: super::claim_subject::ClaimSubjectError) -> ProbabilityDocumentError {
    match error {
        super::claim_subject::ClaimSubjectError::Graph(error) => {
            ProbabilityDocumentError::Graph(error)
        }
        super::claim_subject::ClaimSubjectError::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        super::claim_subject::ClaimSubjectError::Kernel(stop) => {
            ProbabilityDocumentError::Kernel(stop)
        }
    }
}

/// The flags the profile reads.
#[derive(Clone, Copy)]
struct Mode {
    reward: bool,
    fair: bool,
}

/// The cyclic MDP document of `claim` for `certificate`'s values; `fair`
/// selects FR-200's fair reachability reading of an `eventually` claim.
///
/// # Errors
/// `Unsupported` outside the profile or where no progress order exists;
/// `MalformedMember("values")` for rows that do not cover the stopped graph
/// or do not meet its equations; and as the graph build.
#[implements(
    "FR-201-AC-39",
    "FR-201-AC-42",
    "FR-1041-AC-3",
    "FR-203-AC-38",
    "FR-203-AC-39"
)]
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
pub(super) fn construct(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    positive_infinity_values: &[ProbabilityProductKey],
    cx: &mut Cx<'_, '_>,
    fair: bool,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let mode = Mode {
        reward: matches!(claim.form(), ProbForm::ExpectedReward { .. }),
        fair,
    };
    let found = subject(system, claim, cx, mode, None)?;
    let converted;
    let certificate = if found.event {
        converted = ExactProbabilityCertificate {
            values: violated_values(&found.graph, certificate, claim_bound(claim.claim())?, cx)?,
        };
        &converted
    } else {
        certificate
    };
    let infinite = positive_infinity_values
        .iter()
        .map(|key| key.as_bytes().to_vec())
        .collect::<BTreeSet<_>>();
    if !mode.reward && !infinite.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let values = rows(&found.graph, certificate, mode, false, &infinite, cx)?;
    let zero = if fair && found.optimization == ProbabilityObjective::Minimum {
        Some(fair_zero_states(
            system,
            claim,
            &found.graph,
            &found.models,
            cx,
        )?)
    } else {
        None
    };
    let ranks = if mode.reward {
        reward_ranks(
            &found.graph,
            &values,
            found
                .costs
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?,
            found.optimization,
            &infinite,
            cx,
        )?
    } else {
        let sums = sums(&found.graph, &values, None, cx)?;
        if !equations_hold(&found.graph, &values, &sums, found.optimization, mode, cx)? {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        ranks(
            &found.graph,
            &values,
            &sums,
            found.optimization,
            zero.as_ref(),
            mode,
            cx,
        )?
    };
    let (targets, values, ranking) = members(&found.graph, values, ranks, cx)?;
    Ok(ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: item.clone(),
        targets,
        event: state_event(claim),
        failures: Vec::new(),
        reward: found.reward,
        optimization: found.optimization,
        timed: None,
        values,
        ranking,
        policy: None,
    })
}

type Members = (
    Vec<ProbabilityProductKey>,
    Vec<ExactProbabilityValue>,
    Vec<(ProbabilityProductKey, u64)>,
);

/// The targets, value rows and ranking of a cyclic MDP document: one unit
/// for each graph state, value row and rank taken up, and each retained
/// entry's key bytes and inline size charged before it is made. A value's
/// rational was charged when the row was admitted.
#[implements("FR-203-AC-38", "FR-203-AC-39")]
fn members(
    graph: &Graph,
    values: Values,
    ranks: BTreeMap<Vec<u8>, u64>,
    cx: &mut Cx<'_, '_>,
) -> Result<Members, ProbabilityDocumentError> {
    let targets = super::proof_document::charged_targets(graph, cx)?;
    let mut rows = Vec::new();
    for (label, value) in values {
        cx.tick()?;
        cx.charge(std::mem::size_of::<ExactProbabilityValue>().saturating_add(label.len()))?;
        rows.push(ExactProbabilityValue {
            state: key(&label),
            value,
        });
    }
    let ranking = super::proof_document::charged_ranking(ranks, cx)?;
    Ok((targets, rows, ranking))
}

/// A lower document whose named states alone are expanded. Unnamed
/// successors contribute zero, and fairness is retained as source data.
///
/// # Errors
/// The subject's admission refusal, a named key outside the rebuilt graph,
/// or a missing progress witness required by the ordinary MDP profile.
#[implements(
    "FSpec-FR-411-AC-8",
    "FSpec-FR-412-AC-5",
    "FR-203-AC-38",
    "FR-203-AC-39"
)]
pub(super) fn partial_lower(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    cx: &mut Cx<'_, '_>,
) -> Result<fsl_replay::ProbabilityProofDocument, ProbabilityDocumentError> {
    let mode = Mode {
        reward: matches!(claim.form(), ProbForm::ExpectedReward { .. }),
        fair: !claim.fairness().is_empty(),
    };
    let mut named = BTreeSet::new();
    for row in &certificate.values {
        cx.tick()?;
        cx.charge(std::mem::size_of::<Vec<u8>>().saturating_add(row.state.as_bytes().len()))?;
        named.insert(row.state.as_bytes().to_vec());
    }
    let found = subject(system, claim, cx, mode, Some(&named))?;
    if named
        .iter()
        .any(|key| !found.graph.states.contains_key(key))
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let values = rows(&found.graph, certificate, mode, true, &BTreeSet::new(), cx)?;
    let ranks = if mode.reward || mode.fair && found.optimization == ProbabilityObjective::Minimum {
        BTreeMap::new()
    } else {
        let sums = sums(&found.graph, &values, None, cx)?;
        ranks(
            &found.graph,
            &values,
            &sums,
            found.optimization,
            None,
            mode,
            cx,
        )?
    };
    let fairness = if mode.fair {
        super::proof_document::records(system, claim, cx)?
    } else {
        Vec::new()
    };
    let retained = super::proof_document::charged_members(
        &found.graph,
        &[],
        &certificate.values,
        ranks.into_iter().filter(|(key, _)| named.contains(key)),
        cx,
    )?;
    Ok(fsl_replay::assemble_probability_proof_document(
        ProbabilityCertificateDocument {
            cyclic_dtmc: false,
            identity: item.clone(),
            targets: retained.targets,
            event: None,
            failures: Vec::new(),
            reward: found.reward,
            optimization: found.optimization,
            timed: None,
            values: retained.values,
            ranking: retained.ranking,
            policy: None,
        },
        if mode.fair {
            fsl_replay::ProofProfile::FairMdp
        } else {
            fsl_replay::ProofProfile::CyclicMdp
        },
        fairness,
    ))
}

struct Found {
    graph: Graph,
    optimization: ProbabilityObjective,
    reward: Option<fsl_replay::ProbabilityRewardObjective>,
    costs: Option<BTreeMap<Vec<u8>, Vec<Vec<Rational>>>>,
    event: bool,
    models: BTreeMap<Vec<u8>, ModelSimState>,
}

#[implements("FSpec-FR-412-AC-5")]
fn subject(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    cx: &mut Cx<'_, '_>,
    mode: Mode,
    expand: Option<&BTreeSet<Vec<u8>>>,
) -> Result<Found, ProbabilityDocumentError> {
    poll(cx.exec.cancel())?;
    if let ProbForm::ExpectedReward { bound, .. } = &claim.form() {
        if !matches!(claim.scheduler(), ProbScheduler::Every)
            || !claim.fairness().is_empty()
            || !infinite_trace(claim)
            || !cx.with_scope(|scope| untimed(system, claim, scope.item.ctx()))
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let (limits, cancel, identity) = (cx.limits, cx.exec.cancel(), cx.identity);
        let found = cx.with_scope(|scope| {
            reward_admission::reward_subject(
                system,
                claim,
                Profile::CyclicMdp,
                limits,
                cancel,
                identity,
                scope,
                expand,
            )
        })?;
        let objective = found
            .objective
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        return Ok(Found {
            graph: found.graph,
            optimization: claim_optimization(claim.scheduler(), bound),
            reward: Some(objective),
            costs: found
                .costs
                .map(|costs| {
                    costs
                        .into_iter()
                        .map(|(label, rows)| {
                            let rows = rows
                                .into_iter()
                                .map(|row| {
                                    row.into_iter()
                                        .map(|value| copy_boxed(&value, cx))
                                        .collect::<Result<Vec<_>, _>>()
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            Ok((label, rows))
                        })
                        .collect::<Result<BTreeMap<_, _>, ProbabilityDocumentError>>()
                })
                .transpose()?,
            event: false,
            models: BTreeMap::new(),
        });
    }
    let binding =
        super::claim_subject::claim_binding(system, claim, cx.exec).map_err(claim_subject_error)?;
    let reference = binding.as_ref().map(|bound| &bound.reference);
    if state_event(claim).is_some() {
        let workload = super::claim_subject::claim_workload(system, claim)?;
        let found = state_classes(system, claim, reference, &[], workload, true, cx)?;
        return Ok(Found {
            graph: found.graph,
            optimization: found.optimization,
            reward: None,
            costs: None,
            event: true,
            models: BTreeMap::new(),
        });
    }
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(predicate),
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !matches!(claim.scheduler(), ProbScheduler::Every)
        || !claim.fairness().is_empty() && !mode.fair
        || !infinite_trace(claim)
        || !cx.with_scope(|scope| untimed(system, claim, scope.item.ctx()))
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let (Bound::AtLeast(threshold) | Bound::AtMost(threshold)) = bound;
    if compare(threshold, &rational(0, cx)?, cx)? != std::cmp::Ordering::Greater
        || compare(threshold, &rational(1, cx)?, cx)? != std::cmp::Ordering::Less
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    // The original model, before the query is read: every distribution is
    // a probability distribution.
    let (original, _) = graph(
        system,
        Ask {
            target: None,
            binding: reference,
            additional_bindings: &[],
            workload: None,
            stop_at_target: false,
            full: expand.is_some(),
            capture: false,
            expand,
        },
        cx,
    )?;
    for node in original.states.values() {
        for choice in &node.choices {
            let mut mass = rational(0, cx)?;
            for edge in choice {
                cx.tick()?;
                if compare(&edge.probability, &rational(0, cx)?, cx)? == std::cmp::Ordering::Less {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                super::cyclic_admission::scalar(&edge.probability, cx.limits.scalar_bits)?;
                mass = arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
                    cx,
                )?;
                super::cyclic_admission::scalar(&mass, cx.limits.scalar_bits)?;
            }
            if compare(&mass, &rational(1, cx)?, cx)? != std::cmp::Ordering::Equal {
                return Err(ProbabilityDocumentError::Malformed);
            }
        }
    }
    drop(original);
    let (graph, models) = graph(
        system,
        Ask {
            target: Some(predicate),
            binding: reference,
            additional_bindings: &[],
            workload: None,
            stop_at_target: true,
            full: true,
            // Only a fair minimum reads the captured states (its zero
            // states); a fair maximum stores none.
            capture: mode.fair
                && claim_optimization(claim.scheduler(), bound) == ProbabilityObjective::Minimum,
            expand,
        },
        cx,
    )?;
    Ok(Found {
        graph,
        optimization: claim_optimization(claim.scheduler(), bound),
        reward: None,
        costs: None,
        event: false,
        models,
    })
}

/// The offered rows, in range and ascending. A partial lower completes every
/// unnamed successor with zero; other documents name the whole stopped graph.
#[implements("FSpec-FR-412-AC-5")]
fn rows(
    graph: &Graph,
    certificate: &ExactProbabilityCertificate,
    mode: Mode,
    partial: bool,
    positive_infinity_values: &BTreeSet<Vec<u8>>,
    cx: &mut Cx<'_, '_>,
) -> Result<Values, ProbabilityDocumentError> {
    let mut values = BTreeMap::new();
    let mut previous: Option<&[u8]> = None;
    for row in &certificate.values {
        cx.tick()?;
        cx.charge(
            std::mem::size_of::<(Vec<u8>, Rational)>()
                .saturating_add(row.state.as_bytes().len())
                .saturating_add(super::candidate::rational_bytes(&row.value)),
        )?;
        super::cyclic_admission::scalar(&row.value, cx.limits.scalar_bits)?;
        if compare(&row.value, &rational(0, cx)?, cx)? == std::cmp::Ordering::Less
            || !mode.reward
                && compare(&row.value, &rational(1, cx)?, cx)? == std::cmp::Ordering::Greater
        {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let label = row.state.as_bytes();
        if previous.is_some_and(|previous| previous >= label)
            || !graph.states.contains_key(label)
            || positive_infinity_values.contains(label)
        {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        previous = Some(label);
        values.insert(label.to_vec(), owned_copy(&row.value, cx)?);
    }
    if partial {
        for key in graph.states.keys() {
            cx.tick()?;
            // Entry owns its key even when the offered row already exists.
            cx.charge(std::mem::size_of::<Vec<u8>>().saturating_add(key.len()))?;
            if let std::collections::btree_map::Entry::Vacant(row) = values.entry(key.clone()) {
                let zero = rational(0, cx)?;
                cx.charge(
                    std::mem::size_of::<Rational>()
                        .saturating_add(super::candidate::rational_bytes(&zero)),
                )?;
                row.insert(zero);
            }
        }
    } else if values.len().saturating_add(positive_infinity_values.len()) != graph.states.len()
        || positive_infinity_values
            .iter()
            .any(|key| !graph.states.contains_key(key))
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    Ok(values)
}

/// Each action's exact sum: its probability-weighted successor values, plus
/// each draw's cost for an expected reward.
fn sums(
    graph: &Graph,
    values: &Values,
    costs: Option<&BTreeMap<Vec<u8>, Vec<Vec<Rational>>>>,
    cx: &mut Cx<'_, '_>,
) -> Result<Sums, ProbabilityDocumentError> {
    let bits = cx.limits.scalar_bits;
    let mut sums = BTreeMap::new();
    for (label, node) in &graph.states {
        cx.tick()?;
        cx.charge(
            std::mem::size_of::<(Vec<u8>, Vec<Rational>)>()
                .saturating_add(label.len())
                .saturating_add(
                    node.choices
                        .len()
                        .saturating_mul(std::mem::size_of::<Rational>()),
                ),
        )?;
        let mut actions = Vec::with_capacity(node.choices.len());
        for (at, choice) in node.choices.iter().enumerate() {
            cx.tick()?;
            let mut sum = rational(0, cx)?;
            let mut mass = rational(0, cx)?;
            for (edge_at, edge) in choice.iter().enumerate() {
                let next = values
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let next = match costs {
                    Some(costs) => {
                        let cost = costs
                            .get(label)
                            .and_then(|rows| rows.get(at))
                            .and_then(|row| row.get(edge_at))
                            .ok_or(ProbabilityDocumentError::Malformed)?;
                        arithmetic(filament_exact::RationalArithmetic::Add(cost, next), cx)?
                    }
                    None => owned_copy(next, cx)?,
                };
                super::cyclic_admission::scalar(&next, bits)?;
                let term = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&edge.probability, &next),
                    cx,
                )?;
                mass = arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
                    cx,
                )?;
                sum = arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term), cx)?;
                super::cyclic_admission::scalar(&sum, bits)?;
            }
            if compare(&mass, &rational(1, cx)?, cx)? != std::cmp::Ordering::Equal {
                return Err(ProbabilityDocumentError::Malformed);
            }
            cx.charge(super::candidate::rational_bytes(&sum))?;
            actions.push(sum);
        }
        sums.insert(label.clone(), actions);
    }
    Ok(sums)
}

/// Whether every value is its state's Bellman value: 1 or 0 at a decided
/// state (0 for a reward), the selected action sum elsewhere.
fn equations_hold(
    graph: &Graph,
    values: &Values,
    sums: &Sums,
    optimization: ProbabilityObjective,
    mode: Mode,
    cx: &mut Cx<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    for (label, node) in &graph.states {
        cx.tick()?;
        let value = values
            .get(label)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let expected = match node.terminal {
            Some(_) if mode.reward => rational(0, cx)?,
            Some(target) => rational(i64::from(target), cx)?,
            None => {
                let mut selected: Option<Rational> = None;
                for sum in sums.get(label).ok_or(ProbabilityDocumentError::Malformed)? {
                    cx.tick()?;
                    selected = Some(match (selected, optimization) {
                        (None, _) => owned_copy(sum, cx)?,
                        (Some(previous), ProbabilityObjective::Minimum) => {
                            if compare(&previous, sum, cx)? == std::cmp::Ordering::Greater {
                                owned_copy(sum, cx)?
                            } else {
                                previous
                            }
                        }
                        (Some(previous), ProbabilityObjective::Maximum) => {
                            if compare(&previous, sum, cx)? == std::cmp::Ordering::Less {
                                owned_copy(sum, cx)?
                            } else {
                                previous
                            }
                        }
                        _ => return Err(ProbabilityDocumentError::Unsupported),
                    });
                }
                selected.ok_or(ProbabilityDocumentError::Unsupported)?
            }
        };
        if compare(value, &expected, cx)? != std::cmp::Ordering::Equal {
            return Ok(false);
        }
    }
    Ok(true)
}

/// FR-201's progress witness. Rank 0 at a target and at a probability-zero
/// state (for a fair minimum, a zero state of `U` only); elsewhere one more
/// than the least successor rank: over a minimum probability every action
/// must lower it (and over a maximum reward), otherwise a tight action
/// does.
#[implements("FR-201-AC-42", "FR-1041-AC-3")]
fn ranks(
    graph: &Graph,
    values: &Values,
    sums: &Sums,
    optimization: ProbabilityObjective,
    zero: Option<&BTreeSet<Vec<u8>>>,
    mode: Mode,
    cx: &mut Cx<'_, '_>,
) -> Result<BTreeMap<Vec<u8>, u64>, ProbabilityDocumentError> {
    if !matches!(
        optimization,
        ProbabilityObjective::Minimum | ProbabilityObjective::Maximum
    ) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut ranks = BTreeMap::new();
    for (label, node) in &graph.states {
        cx.tick()?;
        let zero_value = if !mode.reward {
            match values.get(label) {
                Some(value) => compare(value, &rational(0, cx)?, cx)? == std::cmp::Ordering::Equal,
                None => false,
            }
        } else {
            false
        };
        if node.terminal == Some(true)
            || zero_value
                && (!mode.fair
                    || optimization == ProbabilityObjective::Maximum
                    || zero.is_some_and(|states| states.contains(label)))
        {
            cx.charge(std::mem::size_of::<(Vec<u8>, u64)>() + label.len())?;
            ranks.insert(label.clone(), 0);
        }
    }
    let universal = (optimization == ProbabilityObjective::Minimum && !mode.reward && !mode.fair)
        || (optimization == ProbabilityObjective::Maximum && mode.reward);
    while ranks.len() < graph.states.len() {
        let mut changed = false;
        for (label, node) in &graph.states {
            cx.tick()?;
            if ranks.contains_key(label) {
                continue;
            }
            let value = values
                .get(label)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let action_sums = sums.get(label).ok_or(ProbabilityDocumentError::Malformed)?;
            let mut candidate: Option<u64> = None;
            let mut all = !node.choices.is_empty();
            for (at, choice) in node.choices.iter().enumerate() {
                let mut lower: Option<u64> = None;
                for edge in choice {
                    cx.tick()?;
                    if compare(&edge.probability, &rational(0, cx)?, cx)?
                        == std::cmp::Ordering::Greater
                    {
                        if let Some(rank) = ranks.get(&edge.target) {
                            lower = Some(lower.map_or(*rank, |previous| previous.min(*rank)));
                        }
                    }
                }
                if universal {
                    match lower {
                        Some(rank) => candidate = Some(candidate.map_or(rank, |c| c.max(rank))),
                        None => all = false,
                    }
                } else if action_sums.get(at) == Some(value) {
                    if let Some(rank) = lower {
                        candidate = Some(candidate.map_or(rank, |c| c.min(rank)));
                    }
                }
            }
            if let Some(candidate) = candidate.filter(|_| !universal || all) {
                let rank = candidate
                    .checked_add(1)
                    .filter(|rank| *rank <= MAX_RANK)
                    .ok_or_else(|| rank_limit(MAX_RANK + 1))?;
                cx.charge(std::mem::size_of::<(Vec<u8>, u64)>() + label.len())?;
                ranks.insert(label.clone(), rank);
                changed = true;
            }
        }
        if !changed {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    Ok(ranks)
}

/// Derive expected-reward progress ranks from finite exact values. Minimum
/// proofs need one tight progressing action; maximum proofs need progress
/// under every action.
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
fn reward_ranks(
    graph: &Graph,
    values: &Values,
    costs: &BTreeMap<Vec<u8>, Vec<Vec<Rational>>>,
    optimization: ProbabilityObjective,
    infinite: &BTreeSet<Vec<u8>>,
    cx: &mut Cx<'_, '_>,
) -> Result<BTreeMap<Vec<u8>, u64>, ProbabilityDocumentError> {
    if !matches!(
        optimization,
        ProbabilityObjective::Minimum | ProbabilityObjective::Maximum
    ) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut ranks = BTreeMap::new();
    for (label, node) in &graph.states {
        cx.tick()?;
        if node.terminal == Some(true) || infinite.contains(label) {
            cx.charge(std::mem::size_of::<(Vec<u8>, u64)>().saturating_add(label.len()))?;
            ranks.insert(label.clone(), 0);
        }
    }

    let universal = optimization == ProbabilityObjective::Maximum;
    while ranks.len() < graph.states.len() {
        let mut changed = false;
        for (label, node) in &graph.states {
            cx.tick()?;
            if ranks.contains_key(label) {
                continue;
            }
            let value = values
                .get(label)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let mut candidate: Option<u64> = None;
            let mut selected: Option<Option<Rational>> = None;
            let mut all = !node.choices.is_empty();
            for (choice_index, choice) in node.choices.iter().enumerate() {
                let mut sum = rational(0, cx)?;
                let mut infinite_sum = false;
                let mut lower: Option<u64> = None;
                for (edge_index, edge) in choice.iter().enumerate() {
                    cx.tick()?;
                    if compare(&edge.probability, &rational(0, cx)?, cx)?
                        != std::cmp::Ordering::Greater
                    {
                        continue;
                    }
                    if infinite.contains(&edge.target) {
                        infinite_sum = true;
                        continue;
                    }
                    let continuation = values
                        .get(&edge.target)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    let cost = costs
                        .get(label)
                        .and_then(|choices| choices.get(choice_index))
                        .and_then(|draws| draws.get(edge_index))
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    let continuation_cost = arithmetic(
                        filament_exact::RationalArithmetic::Add(cost, continuation),
                        cx,
                    )?;
                    let weighted = arithmetic(
                        filament_exact::RationalArithmetic::Multiply(
                            &edge.probability,
                            &continuation_cost,
                        ),
                        cx,
                    )?;
                    sum = arithmetic(filament_exact::RationalArithmetic::Add(&sum, &weighted), cx)?;
                    if !infinite.contains(&edge.target) {
                        if let Some(rank) = ranks.get(&edge.target) {
                            lower = Some(lower.map_or(*rank, |previous| previous.min(*rank)));
                        }
                    }
                }
                let action_value = (!infinite_sum).then_some(sum);
                let replace = match selected.as_ref() {
                    None => true,
                    Some(previous) => {
                        let ordering = extended_reward_cmp(&action_value, previous, cx)?;
                        match optimization {
                            ProbabilityObjective::Minimum => ordering.is_lt(),
                            ProbabilityObjective::Maximum => ordering.is_gt(),
                            _ => return Err(ProbabilityDocumentError::Unsupported),
                        }
                    }
                };
                let equal = match selected.as_ref() {
                    Some(previous) => {
                        extended_reward_cmp(&action_value, previous, cx)?
                            == std::cmp::Ordering::Equal
                    }
                    None => false,
                };
                if replace {
                    selected = Some(action_value);
                    if !universal {
                        candidate = lower;
                    }
                } else if equal && !universal {
                    if let Some(rank) = lower {
                        candidate = Some(candidate.map_or(rank, |previous| previous.min(rank)));
                    }
                }
                if universal {
                    match lower {
                        Some(rank) => {
                            candidate = Some(candidate.map_or(rank, |previous| previous.max(rank)))
                        }
                        None => all = false,
                    }
                }
            }
            let selected_equal = match selected.as_ref() {
                Some(Some(selected)) => compare(selected, value, cx)? == std::cmp::Ordering::Equal,
                _ => false,
            };
            if !selected_equal {
                return Err(ProbabilityDocumentError::MalformedMember("values"));
            }
            if let Some(previous_rank) = candidate.filter(|_| !universal || all) {
                let rank = previous_rank
                    .checked_add(1)
                    .filter(|rank| *rank <= MAX_RANK)
                    .ok_or_else(|| rank_limit(MAX_RANK + 1))?;
                cx.charge(std::mem::size_of::<(Vec<u8>, u64)>().saturating_add(label.len()))?;
                ranks.insert(label.clone(), rank);
                changed = true;
            }
        }
        if !changed {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    Ok(ranks)
}

fn extended_reward_cmp(
    left: &Option<Rational>,
    right: &Option<Rational>,
    cx: &Cx<'_, '_>,
) -> Result<std::cmp::Ordering, ProbabilityDocumentError> {
    match (left, right) {
        (Some(left), Some(right)) => compare(left, right, cx),
        (Some(_), None) => Ok(std::cmp::Ordering::Less),
        (None, Some(_)) => Ok(std::cmp::Ordering::Greater),
        (None, None) => Ok(std::cmp::Ordering::Equal),
    }
}

/// One state of the fair action graph: each enabled action's identity
/// (none for a terminal stutter) and successor indexes.
struct FairState {
    actions: Vec<(Option<ScheduledIdentity>, Vec<usize>)>,
    enabled: Vec<ScheduledIdentity>,
}

/// `U` of FR-200: the non-target states of the stopped graph's maximal
/// fair end components. A candidate component is kept when every weak
/// constraint whose operation is enabled throughout it, and every strong
/// constraint enabled somewhere in it, has an action taken inside it; a
/// strong constraint left untaken splits the component without its enabled
/// states, and a weak one rejects it.
#[implements("FR-1041-AC-3", "FR-200-AC-5", "FR-203-AC-38", "FR-203-AC-39")]
fn fair_zero_states(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    graph: &Graph,
    models: &BTreeMap<Vec<u8>, ModelSimState>,
    cx: &mut Cx<'_, '_>,
) -> Result<BTreeSet<Vec<u8>>, ProbabilityDocumentError> {
    let binding =
        super::claim_subject::claim_binding(system, claim, cx.exec).map_err(claim_subject_error)?;
    let reference = binding.as_ref().map(|bound| &bound.reference);
    let labels: Vec<&Vec<u8>> = graph.states.keys().collect();
    let index: BTreeMap<&Vec<u8>, usize> = labels
        .iter()
        .enumerate()
        .map(|(at, label)| (*label, at))
        .collect();
    let mut nodes = Vec::with_capacity(labels.len());
    for (at, (label, node)) in graph.states.iter().enumerate() {
        poll(cx.exec.cancel())?;
        if node.terminal == Some(true) {
            nodes.push(FairState {
                actions: Vec::new(),
                enabled: Vec::new(),
            });
            continue;
        }
        if node.choices.is_empty() {
            nodes.push(FairState {
                actions: vec![(None, vec![at])],
                enabled: Vec::new(),
            });
            continue;
        }
        let state = models
            .get(label)
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        let identity = cx.identity;
        let actions = cx.with_scope(|scope| {
            match system.actions_with_budget(state, identity, scope.item.ctx_mut()) {
                Ok(Ok(actions)) => Ok(actions),
                Ok(Err(_)) => Err(ProbabilityDocumentError::Unsupported),
                Err(error) => Err(super::candidate::expansion_refusal(scope.item.ctx(), error)),
            }
        })?;
        let mut rows = Vec::new();
        let mut enabled: Vec<ScheduledIdentity> = Vec::new();
        for action in actions {
            let mut successors = BTreeSet::new();
            for draw in action.draws {
                if compare(&draw.probability, &rational(0, cx)?, cx)? == std::cmp::Ordering::Equal {
                    continue;
                }
                for (_, successor) in draw.successors {
                    let label = cx.with_scope(|scope| {
                        system
                            .state_key_bytes_with_budget(&successor, identity, scope.item.ctx_mut())
                            .and_then(|raw| {
                                super::keys::model_state_key_with_budget(
                                    reference, &raw, identity, scope.item.ctx_mut(),
                                )
                            })
                            .map_err(|error| super::candidate::key_refusal(scope.item.ctx(), error))
                    })?;
                    successors.insert(
                        *index
                            .get(&label.as_bytes().to_vec())
                            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?,
                    );
                }
            }
            if successors.is_empty() {
                continue;
            }
            if !enabled.contains(&action.identity) {
                let copied = cx.with_scope(|scope| {
                    system
                        .clone_scheduled_identity_with_budget(
                            &action.identity,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            scope.item.ctx_mut(),
                        )
                        .map_err(|error| super::candidate::key_refusal(scope.item.ctx(), error))
                })?;
                enabled.push(copied);
            }
            rows.push((Some(action.identity), successors.into_iter().collect()));
        }
        nodes.push(FairState {
            actions: rows,
            enabled,
        });
    }
    let mut obligations = Vec::new();
    for constraint in claim.fairness() {
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or(ProbabilityDocumentError::Unsupported)?
            .to_owned();
        if constraint.granularity() == FairnessGranularity::Whole {
            obligations.push((text, constraint.kind(), None));
        } else {
            let mut identities: Vec<ScheduledIdentity> = Vec::new();
            for node in &nodes {
                for identity in &node.enabled {
                    if identity.operation == text && !identities.contains(identity) {
                        let copied = cx.with_scope(|scope| {
                            system
                                .clone_scheduled_identity_with_budget(
                                    identity,
                                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                                    scope.item.ctx_mut(),
                                )
                                .map_err(|error| super::candidate::key_refusal(scope.item.ctx(), error))
                        })?;
                        identities.push(copied);
                    }
                }
            }
            for identity in identities {
                obligations.push((text.clone(), constraint.kind(), Some(identity)));
            }
        }
    }
    let universe: BTreeSet<usize> = graph
        .states
        .values()
        .enumerate()
        .filter(|(_, node)| node.terminal != Some(true))
        .map(|(at, _)| at)
        .collect();
    fair_zero_components(&nodes, &obligations, universe, &labels, cx)
}

/// A fairness constraint instance: the operation, the kind and, for a
/// per-identity constraint, the scheduled identity.
type Obligation = (String, FairnessKind, Option<ScheduledIdentity>);

/// The states of the maximal fair end components over `nodes` within
/// `universe`. One unit for each state read into the action graph, each
/// candidate component and each (obligation, candidate state) pair checked;
/// each zero state's key copy is charged before it is kept.
#[implements("FR-203-AC-38", "FR-203-AC-39", "FR-1041-AC-3", "FR-200-AC-5")]
fn fair_zero_components(
    nodes: &[FairState],
    obligations: &[Obligation],
    universe: BTreeSet<usize>,
    labels: &[&Vec<u8>],
    cx: &mut Cx<'_, '_>,
) -> Result<BTreeSet<Vec<u8>>, ProbabilityDocumentError> {
    let mut actions: Vec<Vec<Vec<usize>>> = Vec::with_capacity(nodes.len());
    for node in nodes {
        cx.tick()?;
        actions.push(node.actions.iter().map(|(_, next)| next.clone()).collect());
    }
    let mut pending: VecDeque<_> =
        super::proof_document::maximal_end_components(&actions, universe, &mut |_| true, cx)?
            .into();
    let mut zero = BTreeSet::new();
    while let Some(candidate) = pending.pop_front() {
        cx.tick()?;
        let mut rejected = false;
        let mut split = None;
        for (operation, kind, identity) in obligations {
            let names = |action: &ScheduledIdentity| {
                &action.operation == operation
                    && (identity.is_none() || identity.as_ref() == Some(action))
            };
            let mut enabled = Vec::new();
            for state in &candidate {
                cx.tick()?;
                enabled.push(nodes[*state].enabled.iter().any(names));
            }
            let taken = candidate.iter().any(|state| {
                nodes[*state].actions.iter().any(|(action, next)| {
                    action.as_ref().is_some_and(names) && next.iter().all(|n| candidate.contains(n))
                })
            });
            if taken {
                continue;
            }
            match kind {
                FairnessKind::Weak if enabled.iter().all(|on| *on) => {
                    rejected = true;
                    break;
                }
                FairnessKind::Strong if enabled.iter().any(|on| *on) => {
                    let retained = candidate
                        .iter()
                        .zip(&enabled)
                        .filter(|(_, on)| !**on)
                        .map(|(state, _)| *state)
                        .collect();
                    split = Some(super::proof_document::maximal_end_components(
                        &actions,
                        retained,
                        &mut |_| true,
                        cx,
                    )?);
                    break;
                }
                _ => {}
            }
        }
        if rejected {
            continue;
        }
        match split {
            Some(children) => pending.extend(children),
            None => {
                for at in candidate {
                    cx.charge(
                        labels[at]
                            .len()
                            .saturating_add(std::mem::size_of::<Vec<u8>>()),
                    )?;
                    zero.insert(labels[at].clone());
                }
            }
        }
    }
    Ok(zero)
}

#[cfg(test)]
mod charge_tests {
    use super::super::proof_document::pass_fixtures::{graph, keys, labelled, storage_limit};
    use super::*;
    use ix_trace_rs::trace;

    /// Assembly over targets `a` and non-target `bb`.
    fn assemble(cx: &mut Cx<'_, '_>) -> Result<(), ProbabilityDocumentError> {
        let found = graph(&[("a", Some(true), &[]), ("bb", None, &["a"])]);
        let values = labelled([
            ("a", fsl_replay::test_support::fixture_rational(1, 1)),
            ("bb", fsl_replay::test_support::fixture_rational(1, 1)),
        ]);
        let ranks = labelled([("a", 0_u64), ("bb", 1)]);
        let (targets, rows, ranking) = members(&found, values, ranks, cx)?;
        assert_eq!((targets.len(), rows.len(), ranking.len()), (1, 2, 2));
        Ok(())
    }

    /// Two graph states, two value rows and two ranks; one target entry of
    /// one key byte, and rows and ranks of one and two key bytes.
    #[trace("FR-203-AC-39")]
    #[test]
    fn assembly_charges_each_row_and_rank() {
        let target = std::mem::size_of::<ProbabilityProductKey>() + 1;
        let rows = 2 * std::mem::size_of::<ExactProbabilityValue>() + 1 + 2;
        let ranks = 2 * std::mem::size_of::<(ProbabilityProductKey, u64)>() + 1 + 2;
        storage_limit(target + rows + ranks, &assemble);
    }

    /// States `a` and `b`, each with one action to the other, under two weak
    /// obligations no action takes and no state enables.
    fn cycle(cx: &mut Cx<'_, '_>) -> Result<(), ProbabilityDocumentError> {
        let nodes = [1_usize, 0].map(|next| FairState {
            actions: vec![(None, vec![next])],
            enabled: Vec::new(),
        });
        let obligations = ["x", "y"].map(|name| (name.to_owned(), FairnessKind::Weak, None));
        let (a, b) = (b"a".to_vec(), b"b".to_vec());
        let zero =
            fair_zero_components(&nodes, &obligations, BTreeSet::from([0, 1]), &[&a, &b], cx)?;
        assert_eq!(zero, keys(&["a", "b"]));
        Ok(())
    }

    /// Two states in a cycle under two weak obligations no action takes are
    /// both zero states.
    #[trace("FR-203-AC-41")]
    #[test]
    fn fair_zero_states_of_a_cycle_are_every_state() {
        super::super::proof_document::pass_fixtures::run(u64::MAX, &cycle)
            .unwrap_or_else(|error| std::panic::panic_any(error));
    }

    /// Two zero-state key copies of one byte each.
    #[trace("FR-203-AC-39")]
    #[test]
    fn fair_zero_states_charge_each_retained_key() {
        storage_limit(2 * (1 + std::mem::size_of::<Vec<u8>>()), &cycle);
    }
}
