// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently derived zero subcomponents, scalar bound and witness policy.
use super::*;
use ix_trace_rs::implements;

type Actions = [Vec<Vec<(usize, Rational)>>];

#[implements("FR-199-AC-6", "FR-201-AC-92")]
pub(super) fn components(
    keys: &[&ProbabilityProductKey],
    actions: &Actions,
    mecs: &[Vec<usize>],
    weights: Option<&BTreeMap<ProbabilityProductKey, Vec<Rational>>>,
    all_zero: &[bool],
    cx: &mut Context<'_>,
) -> Result<Vec<Vec<Vec<usize>>>, ProbabilityDocumentError> {
    cx.reserve(
        mecs.len()
            .saturating_mul(std::mem::size_of::<Vec<Vec<usize>>>()),
    )?;
    let mut result = vec![Vec::new(); mecs.len()];
    let Some(weights) = weights else {
        return Ok(result);
    };
    for (index, mec) in mecs.iter().enumerate() {
        if all_zero[index] {
            continue;
        }
        cx.reserve(mec.len().saturating_mul(
            std::mem::size_of::<(usize, usize)>() + std::mem::size_of::<Vec<Vec<usize>>>(),
        ))?;
        let local = mec
            .iter()
            .enumerate()
            .map(|(i, state)| (*state, i))
            .collect::<BTreeMap<_, _>>();
        let mut shape = vec![Vec::new(); mec.len()];
        for (at, state) in mec.iter().enumerate() {
            let per_action = weights
                .get(keys[*state])
                .ok_or(ProbabilityDocumentError::Malformed)?;
            for (action, successors) in actions[*state].iter().enumerate() {
                cx.work(1)?;
                if per_action.get(action).is_none_or(Rational::is_zero)
                    && successors.iter().all(|(next, _)| local.contains_key(next))
                {
                    cx.reserve(
                        successors
                            .len()
                            .saturating_mul(std::mem::size_of::<usize>()),
                    )?;
                    shape[at].push(successors.iter().map(|(next, _)| local[next]).collect());
                }
            }
        }
        result[index] = maximal_end_components(&shape, cx)?
            .into_iter()
            .map(|part| part.into_iter().map(|state| mec[state]).collect())
            .collect();
    }
    Ok(result)
}

pub(super) struct Evidence<'a> {
    pub(super) system: &'a ModelSystem<'a>,
    pub(super) component: &'a LongRunProbabilityComponent,
    pub(super) graph: &'a CheckerGraph,
    pub(super) parts: &'a [Vec<usize>],
    pub(super) keys: &'a [&'a ProbabilityProductKey],
    pub(super) actions: &'a Actions,
    pub(super) weights: Option<&'a BTreeMap<ProbabilityProductKey, Vec<Rational>>>,
    pub(super) schedules: &'a BTreeMap<ProbabilityProductKey, Vec<crate::Schedule>>,
    pub(super) minimum: bool,
}

fn value<'a>(
    rows: &'a [ExactProbabilityValue],
    key: &ProbabilityProductKey,
) -> Option<&'a Rational> {
    rows.binary_search_by(|row| row.state.cmp(key))
        .ok()
        .and_then(|position| rows.get(position))
        .map(|row| &row.value)
}

#[implements("FR-201-AC-92")]
pub(super) fn combined(component: &LongRunProbabilityComponent, minimum: bool) -> Rational {
    match &component.zero_weight {
        None => component.value.clone(),
        Some(pair) if minimum => component.value.clone().min(pair.value.clone()),
        Some(pair) => component.value.clone().max(pair.value.clone()),
    }
}

#[implements("FR-201-AC-92")]
fn selected(
    choice: &LongRunPolicyChoice,
    offered: Option<&Vec<crate::Schedule>>,
) -> Option<Vec<usize>> {
    let index = |action: &crate::ProductAction| match (action, offered) {
        (crate::ProductAction::TerminalStutter, None) => Some(0),
        (crate::ProductAction::Identity(schedule), Some(offered)) => {
            offered.iter().position(|row| row == schedule)
        }
        _ => None,
    };
    match choice {
        LongRunPolicyChoice::Deterministic(action) => Some(vec![index(action)?]),
        LongRunPolicyChoice::Randomized(rows) => {
            rows.iter().map(|(action, _)| index(action)).collect()
        }
    }
}

#[implements("FR-199-AC-6", "FR-201-AC-92")]
pub(super) fn check(
    e: Evidence<'_>,
    cx: &mut Context<'_>,
) -> Result<Option<ExactProbabilityCertificateCheck>, ProbabilityDocumentError> {
    if e.parts.is_empty() {
        return Ok(e
            .component
            .zero_weight
            .as_ref()
            .map(|_| malformed_member("components")));
    }
    let Some(pair) = &e.component.zero_weight else {
        return Ok(Some(malformed_member("components")));
    };
    cx.reserve(
        e.parts
            .iter()
            .map(Vec::len)
            .sum::<usize>()
            .saturating_mul(std::mem::size_of::<usize>()),
    )?;
    cx.reserve(
        pair.policy
            .len()
            .saturating_mul(std::mem::size_of::<(usize, Vec<usize>)>()),
    )?;
    let union = e
        .parts
        .iter()
        .flatten()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    if pair.bias.len() != union.len()
        || union
            .iter()
            .any(|state| value(&pair.bias, e.keys[*state]).is_none())
    {
        return Ok(Some(malformed_member("components")));
    }
    let witness = e.parts.iter().find(|part| {
        part.len() == pair.policy.len()
            && part
                .iter()
                .all(|state| pair.policy.iter().any(|row| &row.state == e.keys[*state]))
    });
    let Some(witness) = witness else {
        return Ok(Some(malformed_member("policy")));
    };
    let mut policy = BTreeMap::new();
    for row in &pair.policy {
        cx.work(1)?;
        let Some(state) = witness.iter().find(|state| e.keys[**state] == &row.state) else {
            return Ok(Some(malformed_member("policy")));
        };
        let restored = super::ordinary_choice::restore(&row.choice, e.system, cx)?;
        let Some(indices) = selected(&restored, e.schedules.get(&row.state)) else {
            return Ok(Some(malformed_member("policy")));
        };
        for action in &indices {
            cx.work(1)?;
            let zero = e
                .weights
                .and_then(|weights| weights.get(e.keys[*state]))
                .and_then(|row| row.get(*action))
                .is_none_or(Rational::is_zero);
            if !zero
                || !e.actions[*state].get(*action).is_some_and(|successors| {
                    successors.iter().all(|(next, _)| witness.contains(next))
                })
            {
                return Ok(Some(malformed_member("policy")));
            }
        }
        if policy.insert(*state, indices).is_some() {
            return Ok(Some(malformed_member("policy")));
        }
    }
    let first = pair
        .bias
        .first()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    if !pair.gain.is_zero() {
        return Ok(Some(rejected(
            ProbabilityCertificateRule::InequalityFails,
            first.state.clone(),
        )));
    }
    for part in e.parts {
        for state in part {
            cx.work(1)?;
            let own =
                value(&pair.bias, e.keys[*state]).ok_or(ProbabilityDocumentError::Malformed)?;
            let indicator = if e.graph.states[e.keys[*state]].terminal == Some(true) {
                rational(1)
            } else {
                rational(0)
            };
            let reward = cx.arithmetic(filament_exact::RationalArithmetic::Subtract(
                &indicator,
                &pair.value,
            ))?;
            for (action, successors) in e.actions[*state].iter().enumerate() {
                let weight = e
                    .weights
                    .and_then(|weights| weights.get(e.keys[*state]))
                    .and_then(|weights| weights.get(action));
                if weight.is_some_and(|weight| !weight.is_zero())
                    || !successors.iter().all(|(next, _)| part.contains(next))
                {
                    continue;
                }
                let mut sum = reward.clone();
                for (next, probability) in successors {
                    cx.work(1)?;
                    let next = value(&pair.bias, e.keys[*next])
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        probability,
                        next,
                    ))?;
                    sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
                }
                let on_side = if e.minimum { own <= &sum } else { own >= &sum };
                if !on_side
                    || (policy
                        .get(state)
                        .is_some_and(|selected| selected.contains(&action))
                        && *own != sum)
                {
                    return Ok(Some(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        e.keys[*state].clone(),
                    )));
                }
            }
        }
    }
    Ok(None)
}
