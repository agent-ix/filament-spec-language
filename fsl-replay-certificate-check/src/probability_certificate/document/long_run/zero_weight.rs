// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent zero-action end components and their unweighted potentials.
use super::*;
use ix_trace_rs::implements;

type Actions = [Vec<Vec<(usize, Rational)>>];

#[implements("FR-199-AC-6", "FR-201-AC-33", "FR-201-AC-92")]
pub(super) fn components(
    keys: &[&ProbabilityProductKey],
    actions: &Actions,
    mecs: &[Vec<usize>],
    weights: Option<&BTreeMap<ProbabilityProductKey, Vec<Rational>>>,
    all_zero: &[bool],
    cx: &mut Context<'_>,
) -> Result<Vec<Vec<Vec<usize>>>, ProbabilityDocumentError> {
    let mut result = vec![Vec::new(); mecs.len()];
    let Some(weights) = weights else {
        return Ok(result);
    };
    for (index, mec) in mecs.iter().enumerate() {
        if all_zero[index] {
            continue;
        }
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
                let zero = per_action.get(action).is_none_or(Rational::is_zero);
                if zero && successors.iter().all(|(next, _)| local.contains_key(next)) {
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
    pub(super) component: &'a LongRunProbabilityComponent,
    pub(super) graph: &'a CheckerGraph,
    pub(super) parts: &'a [Vec<usize>],
    pub(super) parent: &'a [usize],
    pub(super) keys: &'a [&'a ProbabilityProductKey],
    pub(super) actions: &'a Actions,
    pub(super) weights: Option<&'a BTreeMap<ProbabilityProductKey, Vec<Rational>>>,
    pub(super) policy: &'a BTreeMap<usize, std::collections::BTreeSet<usize>>,
    pub(super) zero_recurrent: &'a [bool],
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

#[implements("FR-199-AC-6", "FR-201-AC-33", "FR-201-AC-92")]
pub(super) fn check(
    e: Evidence<'_>,
    cx: &mut Context<'_>,
) -> Result<Option<ExactProbabilityCertificateCheck>, ProbabilityDocumentError> {
    let mut entries = vec![None; e.parts.len()];
    for rows in &e.component.zero_weight_bias {
        let part = e.parts.iter().position(|part| {
            part.len() == rows.len()
                && part
                    .iter()
                    .all(|state| value(rows, e.keys[*state]).is_some())
        });
        let Some(part) = part else {
            return Ok(Some(malformed_member("components")));
        };
        if entries[part].replace(rows).is_some() {
            return Ok(Some(malformed_member("components")));
        }
    }
    if entries.iter().any(Option::is_none) {
        return Ok(Some(malformed_member("components")));
    }
    for (part, rows) in e.parts.iter().zip(entries.into_iter().flatten()) {
        let first = rows.first().ok_or(ProbabilityDocumentError::Malformed)?;
        if !first.value.is_zero() {
            return Ok(Some(rejected(
                ProbabilityCertificateRule::InequalityFails,
                first.state.clone(),
            )));
        }
        for state in part {
            cx.work(1)?;
            let own = value(rows, e.keys[*state]).ok_or(ProbabilityDocumentError::Malformed)?;
            let indicator = if e.graph.states[e.keys[*state]].terminal == Some(true) {
                rational(1)
            } else {
                rational(0)
            };
            let reward = cx.arithmetic(filament_exact::RationalArithmetic::Subtract(
                &indicator,
                &e.component.value,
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
                    let next =
                        value(rows, e.keys[*next]).ok_or(ProbabilityDocumentError::Malformed)?;
                    let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        probability,
                        next,
                    ))?;
                    sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
                }
                let on_side = if e.minimum { own <= &sum } else { own >= &sum };
                let recurrent = e
                    .parent
                    .iter()
                    .position(|offered| offered == state)
                    .is_some_and(|local| e.zero_recurrent[local]);
                let selected = e
                    .policy
                    .get(state)
                    .is_some_and(|policy| policy.contains(&action));
                if !on_side || (recurrent && selected && *own != sum) {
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
