// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole original free/Given proposal completions before physical waiting.

use super::{
    given, law_cell, physical_choices, physical_templates, unavailable, Budget, Error, Frame,
    PhysicalChoice,
};
use crate::{ClockPlace, Schedule};
use fsl_eval::simulation::model::TimedSystem;
use ix_trace_rs::implements;

pub(super) struct Plan {
    pub(super) frame: Frame,
    pub(super) tie: Vec<Schedule>,
    pub(super) choices: Vec<PhysicalChoice>,
    pub(super) cell: law_cell::LawCell,
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn windows(
    initial: &law_cell::LawCell,
    ages: &[law_cell::Age],
    racer: usize,
    template: &PhysicalChoice,
    ready: &Frame,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<law_cell::LawCell>, Error> {
    let super::SourceContext { timed, scale, .. } = *source;
    let invariants = timed
        .invariants(&ready.state)
        .map_err(super::reset_long_run::timed_stop)?;
    let urgent = timed
        .is_urgent(&ready.state)
        .map_err(super::reset_long_run::timed_stop)?;
    let live = timed
        .places()
        .iter()
        .map(|place| timed.live(place, &ready.state))
        .collect::<Vec<_>>();
    budget.retain(live.len())?;
    let mut first = initial.fork(budget)?;
    if urgent {
        first.given(racer, 0, budget)?;
    }
    if !first.constraints(Some(racer), ages, &invariants, scale, budget)? {
        return Ok(Vec::new());
    }
    let mut cells = vec![first];
    // One post choice per possible current draw is a causal completion,
    // selected as a function of that public draw, never a probability over
    // distinct free assignments or a draw sampled before the physical wait.
    for draw in &template.draws {
        let mut next = Vec::new();
        for before in cells {
            for post in &draw.posts {
                let after = law_cell::post_ages(timed, &live, ages, post, scale, budget)?;
                let post_invariants = timed
                    .invariants(post.post())
                    .map_err(super::reset_long_run::timed_stop)?;
                for part in post.parts() {
                    budget.work(1)?;
                    let mut branch = before.fork(budget)?;
                    if branch.constraints(Some(racer), ages, part, scale, budget)?
                        && branch.constraints(
                            Some(racer),
                            &after,
                            &post_invariants,
                            scale,
                            budget,
                        )?
                    {
                        budget.retain(std::mem::size_of::<law_cell::LawCell>())?;
                        next.push(branch);
                    }
                }
            }
        }
        cells = next;
        if cells.is_empty() {
            break;
        }
    }
    Ok(cells)
}

/// Enumerate original actual regions/corners with the existing primitive
/// owner. A repeated saturated unit point is retained once as a target; the
/// committed-wait graph retains its positive unit self-loop separately.
#[implements("FR-921-AC-33", "FR-922-AC-13", "FSpec-FR-725-AC-16")]
fn targets(
    ready: &Frame,
    bound: u64,
    deadline: bool,
    caps: &[u64],
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<Frame>, Error> {
    let mut frame = ready.begin_plan(caps, bound, budget)?;
    let mut result: Vec<Frame> = Vec::new();
    loop {
        budget.work(result.len().saturating_add(1))?;
        if result
            .iter()
            .any(|old| old.region == frame.region && old.corner == frame.corner)
        {
            break;
        }
        if deadline && frame.region.places().last() == Some(&ClockPlace::Saturated) {
            break;
        }
        budget.retain(
            std::mem::size_of::<Frame>().saturating_add(frame.corner.len().saturating_mul(128)),
        )?;
        result.push(frame.clone());
        let Some((next, _)) = frame.wait_successor(timed, scale, budget)? else {
            break;
        };
        frame = next;
    }
    Ok(result)
}

/// Complete original legal racer inventory before a minimum or tie is selected.
#[implements(
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-20"
)]
pub(super) fn eligible_racers(
    ready: &Frame,
    given: &[(Schedule, u64)],
    timed: &TimedSystem<'_, '_>,
    caps: &[u64],
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    let live_caps = ready
        .live_slots
        .iter()
        .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
        .collect::<Result<Vec<_>, _>>()?;
    let mut eligible = Vec::new();
    for template in physical_templates(ready, timed, budget)? {
        if given::is_given(timed, &template.identity.operation) {
            if given
                .iter()
                .any(|(schedule, _)| schedule == &template.schedule)
            {
                eligible.push(template);
            }
            continue;
        }
        let (test, ages) = law_cell::LawCell::new(
            &ready.region,
            &ready.live_slots,
            &live_caps,
            caps.len(),
            1,
            budget,
        )?;
        let mut legal = false;
        if let Some(candidate) = windows(
            &test,
            &ages,
            0,
            &template,
            ready,
            &super::SourceContext { timed, caps, scale },
            budget,
        )?
        .into_iter()
        .next()
        {
            if candidate.covers_ready(
                &ready.region,
                &ready.live_slots,
                &live_caps,
                caps.len(),
                budget,
            )? {
                legal = true;
            } else {
                // Nonempty availability that cuts the original ordinary source
                // region requires further exact source refinement, never omission.
                return Err(unavailable());
            }
        }
        if legal {
            eligible.push(template);
        }
    }
    eligible.sort_by(|left, right| left.schedule.cmp(&right.schedule));
    if given
        .iter()
        .any(|(schedule, _)| !eligible.iter().any(|racer| &racer.schedule == schedule))
    {
        return Err(unavailable());
    }
    Ok(eligible)
}

/// Each returned Fire target has a full strictly lawful assignment to EVERY
/// eligible original racer. All original minimum ties and every ordered
/// current-draw/post tree are fixed before closure. Candidate cells sharing
/// the same complete Fire law use the first canonical feasible completion.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn enumerate(
    ready: &Frame,
    given: &[(Schedule, u64)],
    timed: &TimedSystem<'_, '_>,
    caps: &[u64],
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<Plan>, Error> {
    if ready.commit.is_some() {
        return Err(unavailable());
    }
    let eligible = eligible_racers(ready, given, timed, caps, scale, budget)?;
    if eligible.is_empty() {
        return Ok(Vec::new());
    }
    let live_caps = ready
        .live_slots
        .iter()
        .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
        .collect::<Result<Vec<_>, _>>()?;
    let (base, ages) = law_cell::LawCell::new(
        &ready.region,
        &ready.live_slots,
        &live_caps,
        caps.len(),
        eligible.len(),
        budget,
    )?;
    let mut cells = vec![base];
    for (index, racer) in eligible.iter().enumerate() {
        let mut next = Vec::new();
        for mut cell in cells {
            if let Some((_, ticks)) = given
                .iter()
                .find(|(schedule, _)| schedule == &racer.schedule)
            {
                cell.given(index, *ticks, budget)?;
            }
            next.extend(windows(
                &cell,
                &ages,
                index,
                racer,
                ready,
                &super::SourceContext { timed, caps, scale },
                budget,
            )?);
        }
        cells = next;
        if cells.is_empty() {
            return Err(unavailable());
        }
    }
    let deadline = !given.is_empty();
    let bound = given.iter().map(|(_, ticks)| *ticks).min().unwrap_or(0);
    let destinations = targets(ready, bound, deadline, caps, timed, scale, budget)?;
    let mut result = Vec::new();
    for target in destinations {
        let actual = physical_choices(&target, timed, scale, budget)?;
        let mut selected = vec![false; eligible.len()];
        loop {
            let mut at = 0;
            while at < selected.len() && selected[at] {
                selected[at] = false;
                at += 1;
            }
            if at == selected.len() {
                break;
            }
            selected[at] = true;
            budget.work(selected.len())?;
            let tie_indices = selected
                .iter()
                .enumerate()
                .filter_map(|(index, selected)| selected.then_some(index))
                .collect::<Vec<_>>();
            let tie = tie_indices
                .iter()
                .map(|index| eligible[*index].schedule.clone())
                .collect::<Vec<_>>();
            if tie
                .iter()
                .any(|schedule| !actual.iter().any(|choice| &choice.schedule == schedule))
            {
                continue;
            }
            let mut certified = None;
            for cell in &cells {
                let mut branch = cell.fork(budget)?;
                branch.minimum(&tie_indices, budget)?;
                let mut target_caps = live_caps.clone();
                target_caps.push(bound.checked_add(1).ok_or_else(unavailable)?);
                if !branch.prefire_region(
                    &target.region,
                    &ready.live_slots,
                    &target_caps,
                    &ages,
                    bound,
                    budget,
                )? {
                    continue;
                }
                if !given::ordered_tree(
                    &mut branch,
                    &target,
                    &ages,
                    &tie,
                    &super::SourceContext { timed, caps, scale },
                    budget,
                )? {
                    continue;
                }
                if !branch.covers_ready(
                    &ready.region,
                    &ready.live_slots,
                    &live_caps,
                    caps.len(),
                    budget,
                )? {
                    continue;
                }
                if !branch.operation_corners(&ages, ready, &target, deadline, budget)? {
                    continue;
                }
                certified = Some(branch);
                break;
            }
            if let Some(cell) = certified {
                let choices = actual
                    .iter()
                    .filter(|choice| tie.binary_search(&choice.schedule).is_ok())
                    .cloned()
                    .collect();
                budget.retain(
                    std::mem::size_of::<Plan>().saturating_add(
                        tie.iter()
                            .map(|schedule| schedule.as_bytes().len())
                            .sum::<usize>(),
                    ),
                )?;
                result.push(Plan {
                    frame: target.clone(),
                    tie,
                    choices,
                    cell,
                });
            }
        }
    }
    if result.is_empty() {
        return Err(unavailable());
    }
    Ok(result)
}

/// Admit only a complete lawful Fire law at the current canonical Free
/// point. Before the first public draw, virtual choices can be sampled by
/// the original controller before it starts the corresponding physical wait.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn fire_at_current(
    graph: &mut super::SourceGraph,
    current_key: &crate::ProbabilityProductKey,
    current: &super::SourceNode,
    ready_key: &crate::ProbabilityProductKey,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    let super::SourceContext { timed, caps, scale } = *source;
    let ready = graph.nodes.get(ready_key).ok_or_else(unavailable)?;
    if !matches!(ready.control, super::GeneralLongRunControl::Ready { .. })
        || ready.binding != current.binding
        || ready.activation != current.activation
        || ready.control.held() != current.control.held()
    {
        return Err(unavailable());
    }
    if !graph.ready_plans.contains_key(ready_key) {
        let plans = enumerate(&ready.frame, &[], timed, caps, scale, budget)?;
        budget.retain(
            ready_key
                .as_bytes()
                .len()
                .saturating_add(128)
                .saturating_add(
                    plans
                        .len()
                        .saturating_mul(std::mem::size_of::<crate::ProbabilityProductKey>()),
                ),
        )?;
        let mut fires = Vec::with_capacity(plans.len());
        // targets() used the same lawful wait primitives that expand Free.
        // Every registered target will therefore receive its original Free
        // edge. Authentication is performed once for the whole Ready law,
        // before any candidate cell is reused by a later accounting point.
        for plan in plans {
            let fire = graph.admit(
                timed,
                caps,
                scale,
                super::SourceNode {
                    frame: plan.frame,
                    control: super::GeneralLongRunControl::Fire {
                        held: current.control.held(),
                        ready: ready_key.clone(),
                        given: Vec::new(),
                        tie: plan.tie,
                    },
                    binding: current.binding.clone(),
                    activation: current.activation.clone(),
                    pending: None,
                    tail: super::DigitalTail::Running,
                    payload: super::Payload::Fire(plan.choices),
                    actions: Vec::new(),
                },
                budget,
            )?;
            if !graph.law_cells.contains_key(&fire) {
                budget.retain(
                    fire.as_bytes()
                        .len()
                        .saturating_add(std::mem::size_of::<law_cell::LawCell>())
                        .saturating_add(128),
                )?;
                graph.law_cells.insert(fire.clone(), plan.cell);
            }
            budget.retain(fire.as_bytes().len())?;
            fires.push(fire);
        }
        graph.ready_plans.insert(ready_key.clone(), fires);
    }
    let count = graph
        .ready_plans
        .get(ready_key)
        .ok_or_else(unavailable)?
        .len();
    for index in 0..count {
        budget.work(1)?;
        let fire = graph
            .ready_plans
            .get(ready_key)
            .and_then(|keys| keys.get(index))
            .ok_or_else(unavailable)?;
        let target = graph.nodes.get(fire).ok_or_else(unavailable)?;
        if target.frame.region != current.frame.region
            || target.frame.corner != current.frame.corner
        {
            continue;
        }
        budget.retain(fire.as_bytes().len().saturating_mul(2))?;
        let fire = fire.clone();
        graph.action(
            current_key,
            super::SourceAction::deterministic(
                crate::ProductAction::PostState(fire.clone()),
                fire,
                filament_exact::Rational::from_integer(filament_exact::Integer::from(0_u64)),
                None,
                false,
            ),
            budget,
        )?;
    }
    Ok(())
}
