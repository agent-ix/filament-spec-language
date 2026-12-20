// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently derived zero subcomponents, scalar bound and witness policy.
use super::*;
use ix_trace_rs::implements;

type Actions = [Vec<Vec<(usize, Rational)>>];

#[implements("FR-201-AC-92")]
fn all_inside(
    successors: &[(usize, Rational)],
    contains: impl Fn(usize) -> bool,
    cx: &mut Context<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    for (next, _) in successors {
        cx.work(1)?;
        if !contains(*next) {
            return Ok(false);
        }
    }
    Ok(true)
}

#[implements("FR-199-AC-6", "FR-201-AC-92")]
pub(super) fn components(
    keys: &[&ProbabilityProductKey],
    actions: &Actions,
    mecs: &[Vec<usize>],
    weights: Option<&BTreeMap<ProbabilityProductKey, Vec<Rational>>>,
    all_zero: &[bool],
    cx: &mut Context<'_, '_>,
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
                    && all_inside(successors, |next| local.contains_key(&next), cx)?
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
pub(super) fn combined(
    component: &LongRunProbabilityComponent,
    minimum: bool,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    match &component.zero_weight {
        None => meter.copy(&component.value),
        Some(pair) if minimum => meter.min(&component.value, &pair.value),
        Some(pair) => meter.max(&component.value, &pair.value),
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

/// Component coverage of the auxiliary pair: present exactly when the
/// component has zero-weight subcomponents, with bias on exactly their states.
/// Decided for every component before any equation of any component (FR-412).
#[implements("FR-199-AC-6", "FR-201-AC-92")]
pub(super) fn coverage(
    component: &LongRunProbabilityComponent,
    parts: &[Vec<usize>],
    keys: &[&ProbabilityProductKey],
    cx: &mut Context<'_, '_>,
) -> Result<Option<ExactProbabilityCertificateCheck>, ProbabilityDocumentError> {
    if parts.is_empty() {
        return Ok(component
            .zero_weight
            .as_ref()
            .map(|_| malformed_member("components")));
    }
    let Some(pair) = &component.zero_weight else {
        return Ok(Some(malformed_member("components")));
    };
    cx.reserve(
        parts
            .iter()
            .map(Vec::len)
            .sum::<usize>()
            .saturating_mul(std::mem::size_of::<usize>()),
    )?;
    let union = parts
        .iter()
        .flatten()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    if pair.bias.len() != union.len() {
        return Ok(Some(malformed_member("components")));
    }
    for state in &union {
        cx.work(1)?;
        if value(&pair.bias, keys[*state]).is_none() {
            return Ok(Some(malformed_member("components")));
        }
    }
    Ok(None)
}

#[implements("FR-199-AC-6", "FR-201-AC-92")]
pub(super) fn check(
    e: Evidence<'_>,
    cx: &mut Context<'_, '_>,
) -> Result<Option<ExactProbabilityCertificateCheck>, ProbabilityDocumentError> {
    let Some(pair) = &e.component.zero_weight else {
        return Ok(None);
    };
    cx.reserve(
        pair.policy
            .len()
            .saturating_mul(std::mem::size_of::<(usize, Vec<usize>)>()),
    )?;
    let mut witness = None;
    for part in e.parts {
        cx.work(1)?;
        if part.len() != pair.policy.len() {
            continue;
        }
        let mut matches = true;
        for state in part {
            cx.work(1)?;
            matches &= pair
                .policy
                .binary_search_by(|row| row.state.cmp(e.keys[*state]))
                .is_ok();
        }
        if matches {
            witness = Some(part);
            break;
        }
    }
    let Some(witness) = witness else {
        return Ok(Some(malformed_member("policy")));
    };
    let witness = witness
        .iter()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let mut policy = BTreeMap::new();
    for row in &pair.policy {
        cx.work(1)?;
        let Ok(state) = e.keys.binary_search(&&row.state) else {
            return Ok(Some(malformed_member("policy")));
        };
        let restored = match super::ordinary_choice::restore(&row.choice, e.system, cx) {
            Ok(choice) => choice,
            Err(error) => return super::super::document_admission_error(error).map(Some),
        };
        let Some(indices) = selected(&restored, e.schedules.get(&row.state)) else {
            return Ok(Some(malformed_member("policy")));
        };
        for action in &indices {
            cx.work(1)?;
            let zero = e
                .weights
                .and_then(|weights| weights.get(e.keys[state]))
                .and_then(|row| row.get(*action))
                .is_none_or(Rational::is_zero);
            let Some(successors) = e.actions[state].get(*action) else {
                return Ok(Some(malformed_member("policy")));
            };
            if !zero || !all_inside(successors, |next| witness.contains(&next), cx)? {
                return Ok(Some(malformed_member("policy")));
            }
        }
        if policy.insert(state, indices).is_some() {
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
        cx.reserve(part.len().saturating_mul(std::mem::size_of::<usize>()))?;
        let members = part
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        for state in part {
            cx.work(1)?;
            let own =
                value(&pair.bias, e.keys[*state]).ok_or(ProbabilityDocumentError::Malformed)?;
            let indicator = cx.meter.integer(i64::from(
                e.graph.states[e.keys[*state]].terminal == Some(true),
            ))?;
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
                    || !all_inside(successors, |next| members.contains(&next), cx)?
                {
                    continue;
                }
                let mut sum = cx.meter.copy(&reward)?;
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
                let on_side = if e.minimum {
                    cx.meter.le(own, &sum)?
                } else {
                    cx.meter.ge(own, &sum)?
                };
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

#[implements("FR-201-AC-92")]
pub(super) fn read_pair(
    pair: WireClassPair,
    cx: &mut Context<'_, '_>,
) -> Result<LongRunClassPair, ProbabilityDocumentError> {
    let value = ratio(pair.value, cx.limits.scalar_bits, cx.meter, cx.cancel)?;
    let gain = ratio_checked(
        pair.gain,
        cx.limits.scalar_bits,
        cx.meter,
        cx.cancel,
        false,
    )?;
    let bias = read_rows(pair.bias, false, cx)?;
    let mut policy: Vec<LongRunPolicyRow> = Vec::new();
    for row in pair
        .policy
        .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?
    {
        cx.work(1)?;
        let state = decode_key(&row.state, cx.limits)?;
        if policy.last().is_some_and(|last| last.state >= state) {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
        policy.push(LongRunPolicyRow {
            state,
            choice: parse_long_run_policy_choice(row.choice.get(), cx)?,
        });
    }
    cx.rows(policy.len())?;
    Ok(LongRunClassPair {
        value,
        gain,
        bias,
        policy,
    })
}
