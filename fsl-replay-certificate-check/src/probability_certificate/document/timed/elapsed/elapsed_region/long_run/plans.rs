// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole original free/Given proposal completions before physical waiting.

use super::{
    given, law_cell, physical_choices_from_templates, physical_templates, unavailable, Budget,
    Error, Frame, PhysicalChoice,
};
use crate::{ClockPlace, Schedule};
use filament_exact::Rational;
use fsl_eval::simulation::model::{TimedState, TimedSystem};
use ix_trace_rs::implements;

type CompletedCells = (Vec<law_cell::LawCell>, Vec<law_cell::Age>, Vec<u64>);

pub(super) struct Plan {
    /// Numerical plans retain an abstract Fire target. Actual-point plans
    /// retain their original Ready; `_actual_ready` supplies its exact clocks.
    pub(super) frame: Frame,
    pub(super) tie: Vec<Schedule>,
    pub(super) choices: Vec<PhysicalChoice>,
    pub(super) cell: law_cell::LawCell,
    // Retained original-law payload: production keeps its ownership and charges;
    // the adversarial controls also inspect these fields directly.
    pub(super) _alternatives: Vec<law_cell::LawCell>,
    pub(super) _given_probability: Rational,
    pub(super) _actual_ready: Option<fsl_eval::simulation::model::ClockValuation>,
    pub(super) _given: Vec<(Schedule, u64)>,
    pub(super) _inventory: Vec<PhysicalChoice>,
    pub(super) _remaining: Vec<Schedule>,
    pub(super) _elapsed: Option<Rational>,
    pub(super) _current_ages: Vec<law_cell::Age>,
}

/// Authenticate the native live order and region using the actual clock tuple.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
#[cfg(test)]
pub(super) fn authenticate_ready(
    ready: &Frame,
    actual: &TimedState,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let super::SourceContext {
        timed, caps, scale, ..
    } = *source;
    if ready.commit.is_some()
        || scale == 0
        || caps.len() != timed.places().len()
        || actual.clocks().values().len() != caps.len()
        || super::discrete_key(timed, &ready.state, budget)?
            != super::discrete_key(timed, actual.discrete(), budget)?
    {
        return Err(unavailable());
    }
    let live = budget.live_places(timed, actual.discrete())?;
    let mut slots = budget.vector(live.len())?;
    let mut values = budget.vector(live.len())?;
    let mut live_caps = budget.vector(live.len())?;
    for (slot, present) in live.into_iter().enumerate() {
        budget.work(1)?;
        if present {
            let value = actual.clocks().get(slot).ok_or_else(unavailable)?;
            crate::probability_certificate::document::check_scalar(value, budget.limits)?;
            if value.numerator().is_negative() {
                return Err(unavailable());
            }
            slots.push(slot);
            values.push(budget.rational_copy(value)?);
            live_caps.push(caps[slot]);
        }
    }
    if slots != ready.live_slots
        || super::CheckerRegion::from_valuation(&values, &live_caps, scale, budget.meter)?.as_ref()
            != Some(&ready.region)
    {
        return Err(unavailable());
    }
    for invariant in budget.invariants(timed, actual.discrete())? {
        budget.work(1)?;
        if !super::holds(&invariant, actual.clocks(), budget.meter)? {
            return Err(unavailable());
        }
    }
    Ok(())
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn windows(
    initial: &law_cell::LawCell,
    ages: &[law_cell::Age],
    racer: usize,
    template: &PhysicalChoice,
    ready: &Frame,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<law_cell::LawCell>, Error> {
    let super::SourceContext { timed, scale, .. } = *source;
    let invariants = budget.invariants(timed, &ready.state)?;
    let urgent = budget.urgent(timed, &ready.state)?;
    let live = budget.live_places(timed, &ready.state)?;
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
                let post_invariants = budget.invariants(timed, post.post())?;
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
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Frame>, Error> {
    let mut frame = ready.begin_plan(timed, caps, bound, budget)?;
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
        result.push(frame.fork(timed, budget)?);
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
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    eligible_racers_with(ready, None, given, source, budget)
}

/// Whether some free original racer, taken alone, may legally fire in the
/// wait region `target` of its original Ready. A wait that no complete race
/// reaches although a free racer is legal there lies behind a mandatory
/// earlier proposal: the free source cannot continue past that proposal, so it
/// is not a complete source race (FR-204-AC-44). Given racers are not free.
#[implements("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn free_racer_legal_at(
    ready: &Frame,
    target: &Frame,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    let eligible = eligible_racers(ready, &[], source, budget)?;
    for racer in &eligible {
        budget.work(1)?;
        let (cells, ages, live_caps) =
            complete_cells(ready, &[], std::slice::from_ref(racer), source, budget)?;
        for cell in &cells {
            let mut branch = cell.fork(budget)?;
            branch.minimum(&[0], budget)?;
            let mut target_caps = live_caps.clone();
            target_caps.push(1);
            if branch.prefire_region(
                &target.region,
                &ready.live_slots,
                &target_caps,
                &ages,
                0,
                budget,
            )? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Eligibility uses every complete window branch on this actual Ready fiber.
#[implements(
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-20"
)]
#[cfg(test)]
pub(super) fn eligible_racers_at_point(
    ready: &Frame,
    actual: &TimedState,
    given: &[(Schedule, u64)],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    authenticate_ready(ready, actual, source, budget)?;
    eligible_racers_with(ready, Some(actual), given, source, budget)
}

#[implements(
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-20"
)]
fn eligible_racers_with(
    ready: &Frame,
    actual: Option<&TimedState>,
    given: &[(Schedule, u64)],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    let super::SourceContext { timed, caps, .. } = *source;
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
        let constructor = if actual.is_some() {
            law_cell::LawCell::new_for_actual_ready
        } else {
            law_cell::LawCell::new
        };
        let (test, ages) = constructor(
            &ready.region,
            &ready.live_slots,
            &live_caps,
            caps.len(),
            1,
            budget,
        )?;
        let mut legal = false;
        let candidates = windows(&test, &ages, 0, &template, ready, source, budget)?;
        if let Some(actual) = actual {
            for candidate in candidates {
                if candidate.contains_ready(actual.clocks(), source.scale, budget)? {
                    legal = true;
                    break;
                }
            }
        } else if let Some(candidate) = candidates.into_iter().next() {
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

/// Complete every original racer's no-operation window before fixing a minimum.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn complete_cells(
    ready: &Frame,
    given: &[(Schedule, u64)],
    eligible: &[PhysicalChoice],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<CompletedCells, Error> {
    complete_cells_with(ready, given, eligible, false, source, budget)
}

/// The same original windows, retaining signed saturated source origins for
/// the exact authenticated Ready fiber instead of forgetting their identity.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
#[cfg(test)]
pub(super) fn complete_cells_at_ready(
    ready: &Frame,
    actual: &TimedState,
    given: &[(Schedule, u64)],
    eligible: &[PhysicalChoice],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<CompletedCells, Error> {
    authenticate_ready(ready, actual, source, budget)?;
    complete_cells_with(ready, given, eligible, true, source, budget)
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn complete_cells_with(
    ready: &Frame,
    given: &[(Schedule, u64)],
    eligible: &[PhysicalChoice],
    actual: bool,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<CompletedCells, Error> {
    let caps = source.caps;
    let live_caps = ready
        .live_slots
        .iter()
        .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
        .collect::<Result<Vec<_>, _>>()?;
    let constructor = if actual {
        law_cell::LawCell::new_for_actual_ready
    } else {
        law_cell::LawCell::new
    };
    let (base, ages) = constructor(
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
            next.extend(windows(&cell, &ages, index, racer, ready, source, budget)?);
        }
        cells = next;
        if cells.is_empty() {
            break;
        }
    }
    Ok((cells, ages, live_caps))
}

/// Retain existential laws for one original Given/minimum history at an exact
/// physical point. These alternatives carry no additional probability mass.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
#[cfg(test)]
pub(super) fn laws_at_fire(
    ready: &Frame,
    actual_ready: &TimedState,
    given: &[(Schedule, u64)],
    elapsed: &Rational,
    due: &[Schedule],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Plan>, Error> {
    authenticate_ready(ready, actual_ready, source, budget)?;
    crate::probability_certificate::document::check_scalar(elapsed, budget.limits)?;
    if elapsed.numerator().is_negative() {
        return Ok(Vec::new());
    }
    if due.is_empty()
        || due.windows(2).any(|pair| pair[0] >= pair[1])
        || given.windows(2).any(|pair| pair[0].0 >= pair[1].0)
    {
        return Err(unavailable());
    }
    let conditioned = given::conditioned_racers_at_point(ready, actual_ready, source, budget)?;
    if conditioned.len() != given.len()
        || conditioned
            .iter()
            .zip(given)
            .any(|(racer, (schedule, ticks))| {
                &racer.schedule != schedule
                    || !racer
                        .support
                        .iter()
                        .any(|(value, mass)| value == ticks && !mass.is_zero())
            })
    {
        return Ok(Vec::new());
    }
    let mut given_probability = budget.meter.integer(1)?;
    for (racer, (_, ticks)) in conditioned.iter().zip(given) {
        let (_, mass) = racer
            .support
            .iter()
            .find(|(value, _)| value == ticks)
            .ok_or_else(unavailable)?;
        given_probability = crate::probability_certificate::document::arithmetic(
            filament_exact::RationalArithmetic::Multiply(&given_probability, mass),
            budget.meter,
            budget.cancel,
        )?;
        crate::probability_certificate::document::check_scalar(&given_probability, budget.limits)?;
    }
    let eligible = eligible_racers_at_point(ready, actual_ready, given, source, budget)?;
    let mut tied = budget.vector(due.len())?;
    for schedule in due {
        let Some(index) = eligible
            .iter()
            .position(|racer| &racer.schedule == schedule)
        else {
            return Ok(Vec::new());
        };
        tied.push(index);
    }
    let Some(fire) = source
        .timed
        .delay(actual_ready, elapsed, &mut budget.meter.ctx_mut())
        .map_err(|stop| super::timed_stop_error(budget.meter, stop))?
    else {
        return Ok(Vec::new());
    };
    let actual = super::physical_choices_at_point(&fire, &eligible, source.timed, budget)?;
    if due
        .iter()
        .any(|schedule| !actual.iter().any(|choice| &choice.schedule == schedule))
    {
        return Ok(Vec::new());
    }
    let (cells, ages, _) =
        complete_cells_at_ready(ready, actual_ready, given, &eligible, source, budget)?;
    let mut alternatives = Vec::new();
    for mut cell in cells {
        cell.minimum(&tied, budget)?;
        if !cell.contains_ready_fire(actual_ready.clocks(), elapsed, source.scale, budget)? {
            continue;
        }
        for cell in given::ordered_trees_with(
            cell,
            ready,
            given::OrderedTreeObservation::Actual {
                point: &fire,
                choices: &actual,
            },
            &ages,
            due,
            source,
            budget,
        )? {
            if !cell.contains_ready_fire(actual_ready.clocks(), elapsed, source.scale, budget)? {
                continue;
            }
            budget.reserve_vector(&mut alternatives, 1)?;
            alternatives.push(cell);
        }
    }
    let mut result = budget.vector(1)?;
    if alternatives.is_empty() {
        return Ok(result);
    }
    let cell = alternatives.remove(0);
    let mut choices = budget.vector(due.len())?;
    for choice in &actual {
        if due.binary_search(&choice.schedule).is_ok() {
            choices.push(choice.fork(source.timed, budget)?);
        }
    }
    let mut tie = budget.vector(due.len())?;
    let mut remaining = budget.vector(due.len())?;
    for schedule in due {
        tie.push(super::SourceAction::fork_schedule(schedule, budget)?);
        remaining.push(super::SourceAction::fork_schedule(schedule, budget)?);
    }
    let mut saved_given = budget.vector(given.len())?;
    for (schedule, ticks) in given {
        saved_given.push((
            super::SourceAction::fork_schedule(schedule, budget)?,
            *ticks,
        ));
    }
    let mut clocks = budget.vector(actual_ready.clocks().values().len())?;
    for value in actual_ready.clocks().values() {
        clocks.push(budget.rational_copy(value)?);
    }
    result.push(Plan {
        frame: ready.fork(source.timed, budget)?,
        tie,
        choices,
        cell,
        _alternatives: alternatives,
        _given_probability: given_probability,
        _actual_ready: Some(
            fsl_eval::simulation::model::ClockValuation::new(
                clocks,
                budget.meter.bounds(),
                budget.meter.storage(),
            )
            .map_err(|stop| budget.meter.stop_error(stop))?,
        ),
        _given: saved_given,
        _inventory: eligible,
        _remaining: remaining,
        _elapsed: Some(budget.rational_copy(elapsed)?),
        _current_ages: ages,
    });
    Ok(result)
}

/// Each returned Fire target has a full strictly lawful assignment to EVERY
/// eligible original racer. All original minimum ties and every ordered
/// current-draw/post tree are fixed before closure. Candidate cells sharing
/// the same complete Fire law use the first canonical feasible completion.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn enumerate(
    ready: &Frame,
    given: &[(Schedule, u64)],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Plan>, Error> {
    let super::SourceContext {
        timed, caps, scale, ..
    } = *source;
    if ready.commit.is_some() {
        return Err(unavailable());
    }
    let eligible = eligible_racers(ready, given, source, budget)?;
    if eligible.is_empty() {
        return Ok(Vec::new());
    }
    let (cells, ages, live_caps) = complete_cells(ready, given, &eligible, source, budget)?;
    if cells.is_empty() {
        return Err(unavailable());
    }
    let deadline = !given.is_empty();
    let bound = given.iter().map(|(_, ticks)| *ticks).min().unwrap_or(0);
    let destinations = targets(ready, bound, deadline, caps, timed, scale, budget)?;
    let mut result = Vec::new();
    for target in destinations {
        let actual = physical_choices_from_templates(&target, &eligible, timed, scale, budget)?;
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
                if !given::ordered_tree(&mut branch, &target, &ages, &tie, &actual, source, budget)?
                {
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
                let mut choices = budget.vector(actual.len())?;
                for choice in actual
                    .iter()
                    .filter(|choice| tie.binary_search(&choice.schedule).is_ok())
                {
                    choices.push(choice.fork(timed, budget)?);
                }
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
                    _alternatives: Vec::new(),
                    _given_probability: budget
                        .meter
                        .from_integer(&filament_exact::Integer::from(1_u64))?,
                    _actual_ready: None,
                    _given: Vec::new(),
                    _inventory: Vec::new(),
                    _remaining: Vec::new(),
                    _elapsed: None,
                    _current_ages: Vec::new(),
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
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let ready = graph.nodes.get(ready_key).ok_or_else(unavailable)?;
    if !matches!(ready.control, super::GeneralLongRunControl::Ready { .. })
        || ready.binding != current.binding
        || ready.activation != current.activation
        || ready.control.held() != current.control.held()
    {
        return Err(unavailable());
    }
    if !graph.ready_plans.contains_key(ready_key) {
        let plans = enumerate(&ready.frame, &[], source, budget)?;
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
                source,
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
                budget.meter.integer(0)?,
                None,
                false,
                budget.meter,
            )?,
            budget,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
    use fsl_eval::simulation::model::ClockValuation;
    use ix_trace_rs::trace;

    fn fraction(numerator: u64, denominator: u64) -> Rational {
        crate::exec_fixture::fixture_rational(
            i64::try_from(numerator).unwrap(),
            i64::try_from(denominator).unwrap(),
        )
    }

    fn timed_for_subject<'s, 'a>(
        system: &'s fsl_eval::simulation::model::ModelSystem<'a>,
        subject: &filament_checked::model::probabilistic::ModelSubjectRef,
    ) -> TimedSystem<'s, 'a> {
        let root = crate::exec_fixture::Root::new();
        TimedSystem::for_subject(system, subject, &root.ctx()).unwrap()
    }

    fn delayed(
        timed: &TimedSystem<'_, '_>,
        state: &TimedState,
        amount: &Rational,
        meter: &ProbabilityCheck<'_>,
    ) -> TimedState {
        let mut ctx = meter.ctx_mut();
        timed.delay(state, amount, &mut ctx).unwrap().unwrap()
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[test]
    fn actual_nonintegral_ready_keeps_strict_minimum_and_original_region() {
        let document = crate::timed_world::document(&["x"], &[("a", &[]), ("b", &[])]);
        let body = format!(
            "{}\
            pre A using v on M::Call::a {{ self.x < 1 ms }}\n\
            post ASame using v on M::Call::a {{ true }}\n\
            pre B using v on M::Call::b {{ self.x = 1 ms }}\n\
            post BSame using v on M::Call::b {{ true }}\n\
            probabilistic Law using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let timed = timed_for_subject(&system, claim.subject());
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let actual = delayed(&timed, &initial, &fraction(1, 4), meter);
        let caps = [2];
        let source = super::super::SourceContext::new(&timed, &caps, 1);
        let frame = Frame {
            state: budget.state_copy(&timed, actual.discrete()).unwrap(),
            live_slots: vec![0],
            region: super::super::CheckerRegion::from_valuation(&[fraction(1, 4)], &caps, 1, meter)
                .unwrap()
                .expect("the actual point is represented in the checker region"),
            corner: vec![0],
            commit: None,
        };
        let templates = physical_templates(&frame, &timed, &mut budget).unwrap();
        let a = templates
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/a"))
            .unwrap()
            .schedule
            .clone();
        let b = templates
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/b"))
            .unwrap()
            .schedule
            .clone();
        let valid = laws_at_fire(
            &frame,
            &actual,
            &[],
            &fraction(1, 2),
            std::slice::from_ref(&a),
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(
            valid.len(),
            1,
            "a physical fractional winner has a complete original law"
        );
        assert_eq!(valid[0]._given_probability, fraction(1, 1));
        assert!(
            laws_at_fire(
                &frame,
                &actual,
                &[],
                &fraction(3, 4),
                std::slice::from_ref(&a),
                &source,
                &mut budget
            )
            .unwrap()
            .is_empty(),
            "strict A endpoint cannot fire"
        );
        assert!(
            laws_at_fire(
                &frame,
                &actual,
                &[],
                &fraction(3, 4),
                std::slice::from_ref(&b),
                &source,
                &mut budget
            )
            .unwrap()
            .is_empty(),
            "B cannot postpone the mandatory bounded A racer past its window"
        );
        let other_region = TimedState::new(
            actual.discrete().clone(),
            ClockValuation::new(vec![fraction(5, 4)], meter.bounds(), meter.storage()).unwrap(),
        );
        assert!(
            laws_at_fire(
                &frame,
                &other_region,
                &[],
                &fraction(0, 1),
                &[a],
                &source,
                &mut budget
            )
            .is_err(),
            "the original source region is authenticated independently"
        );
    }

    #[trace("FR-196-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn actual_given_conditions_whole_window_before_the_observed_winner() {
        let document = crate::timed_world::document(&["x"], &[("a", &[]), ("b", &[])]);
        let body = format!(
            "{}\
            pre A using v on M::Call::a {{ self.x < 2 ms }}\n\
            post ASame using v on M::Call::a {{ true }}\n\
            pre B using v on M::Call::b {{ self.x >= 0 ms }}\n\
            post BSame using v on M::Call::b {{ true }}\n\
            delay M::Call::a ~ discrete {{ 0 ms: 1, 1 ms: 3, 2 ms: 9 }};\n\
            delay M::Call::b ~ discrete {{ 0 ms: 1, 2 ms: 1 }};\n\
            probabilistic Law using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let timed = timed_for_subject(&system, claim.subject());
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let actual = delayed(&timed, &initial, &fraction(1, 4), meter);
        let caps = [3];
        let source = super::super::SourceContext::new(&timed, &caps, 1);
        let frame = Frame {
            state: actual.discrete().clone(),
            live_slots: vec![0],
            region: super::super::CheckerRegion::from_valuation(&[fraction(1, 4)], &caps, 1, meter)
                .unwrap()
                .expect("the actual point is represented in the checker region"),
            corner: vec![0],
            commit: None,
        };
        let racers =
            given::conditioned_racers_at_point(&frame, &actual, &source, &mut budget).unwrap();
        let templates = physical_templates(&frame, &timed, &mut budget).unwrap();
        let a_schedule = &templates
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/a"))
            .unwrap()
            .schedule;
        let a = racers
            .iter()
            .find(|racer| &racer.schedule == a_schedule)
            .unwrap();
        assert_eq!(
            a.support,
            vec![(0, fraction(1, 4)), (1, fraction(3, 4))],
            "raw positive tick 2 is excluded by the original strict window"
        );
        let b = racers
            .iter()
            .find(|racer| racer.schedule != a.schedule)
            .unwrap();
        let mut vector = vec![(a.schedule.clone(), 1), (b.schedule.clone(), 0)];
        vector.sort_by(|left, right| left.0.cmp(&right.0));
        let plans = laws_at_fire(
            &frame,
            &actual,
            &vector,
            &fraction(0, 1),
            std::slice::from_ref(&b.schedule),
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(plans.len(), 1);
        assert_eq!(
            plans[0]._given_probability,
            fraction(3, 8),
            "A's later legal support keeps its whole-window conditioned mass when B fires first"
        );
        vector
            .iter_mut()
            .find(|(schedule, _)| schedule == &a.schedule)
            .unwrap()
            .1 = 2;
        assert!(
            laws_at_fire(
                &frame,
                &actual,
                &vector,
                &fraction(0, 1),
                std::slice::from_ref(&b.schedule),
                &source,
                &mut budget
            )
            .unwrap()
            .is_empty(),
            "an ineligible raw Given point contributes no history"
        );
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18", "FSpec-FR-725-AC-20")]
    #[test]
    fn actual_free_assignment_precedes_every_positive_current_draw() {
        for compatible in [false, true] {
            let modified: &[&str] = if compatible {
                &["phase", "retried", "x"]
            } else {
                &["phase"]
            };
            let mut document: serde_json::Value = serde_json::from_slice(
                &crate::timed_world::document(&["x"], &[("choose", modified)]),
            )
            .unwrap();
            document["types"][1]["operations"][0]["params"] =
                serde_json::json!([crate::timed_world::boolean_parameter("choose", "hit")]);
            let post = if compatible {
                "(if hit then self.phase = 1 else self.phase = 2) and self.x = 0 ms"
            } else {
                "if hit then self.phase = 1 else self.phase = 2"
            };
            let invariants = "time invariant First when { self.phase = 1 } { self.x <= 1 ms }\n\
                            time invariant Second when { self.phase = 2 } { self.x <= 0 ms }\n";
            let body = format!(
                "{}\
                pre Ready using v on M::Call::choose {{ self.x >= 0 ms }}\n\
                post Chosen using v on M::Call::choose {{ {post} }}\n\
                {invariants}\
                random M::Call::choose(hit) ~ {{ true: 1, false: 1 }};\n\
                probabilistic Law using inf on M under every scheduler on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE
            );
            let world = crate::timed_world::world(
                &serde_json::to_vec(&document).unwrap(),
                crate::timed_hand_models::PROFILES,
                &body,
            );
            let system = world.system();
            let claim = &world.package.checked().probabilistic_model().claims()[0];
            let timed = timed_for_subject(&system, claim.subject());
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let initial = budget.initial_states(&timed).unwrap().remove(0);
            let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let frame = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
            let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
            let templates = physical_templates(&frame, &timed, &mut budget).unwrap();
            assert_eq!(templates.len(), 1);
            assert_eq!(
                templates[0].draws.len(),
                2,
                "the proof sees both positive current draws"
            );
            let plans = laws_at_fire(
                &frame,
                &initial,
                &[],
                &fraction(1, 2),
                std::slice::from_ref(&templates[0].schedule),
                &source,
                &mut budget,
            )
            .unwrap();
            if compatible {
                assert_eq!(
                    plans.len(),
                    1,
                    "one fixed pre-wait law permits draw-dependent legal post effects"
                );
                assert_eq!(plans[0].choices[0].draws.len(), 2);
                for draw in &plans[0].choices[0].draws {
                    let data = draw
                        .posts
                        .iter()
                        .map(|post| {
                            super::super::discrete_key(&timed, post.post(), &mut budget).unwrap()
                        })
                        .collect::<std::collections::BTreeSet<_>>();
                    assert!(data.len()>=2,"each public draw permits genuine native data post alternatives without changing its pre-wait proposal");
                    assert!(
                        draw.posts.iter().all(|post| post
                            .resets()
                            .iter()
                            .all(|(_, value)| value == &fraction(0, 1))),
                        "the admitted reset remains one common top-level constant assignment"
                    );
                }
                assert_eq!(
                    plans[0]._given_probability,
                    fraction(1, 1),
                    "post/law alternatives introduce no probability"
                );
                assert!(!plans[0]._alternatives.is_empty(),"all legal causal post completions remain existential alternatives in the same history");
            } else {
                let half = delayed(&timed, &initial, &fraction(1, 2), meter);
                // The borrow must end here: the plans below read the context.
                assert!(
                    !timed.steps(&half, &mut meter.ctx_mut()).unwrap().is_empty(),
                    "the favourable actual draw has a genuine physical post at1/2"
                );
                assert!(plans.is_empty(),"the fixed observed proposal1/2 cannot satisfy the other positive draw, whose post invariant requires proposal0");
                assert!(!laws_at_fire(&frame,&initial,&[],&fraction(0,1),std::slice::from_ref(&templates[0].schedule),&source,&mut budget).unwrap().is_empty(),"a proposal0 law exists; the rejection concerns the observed fixed assignment, not all proposal values");
            }
        }
    }

    #[trace(
        "FR-196-AC-31",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn symbolic_ready_completion_checks_each_given_row_without_observed_fire() {
        let document = crate::timed_world::document(&["x"], &[("a", &[])]);
        let body = format!(
            "{}\
            pre A using v on M::Call::a {{ self.x < 2 ms }}\n\
            post Same using v on M::Call::a {{ true }}\n\
            delay M::Call::a ~ discrete {{ 0 ms: 1, 1 ms: 3 }};\n\
            probabilistic Law using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let timed = timed_for_subject(&system, claim.subject());
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 17;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let actual = delayed(&timed, &initial, &fraction(1, 4), meter);
        let caps = [3];
        let frame = Frame::at_point(&timed, &actual, &caps, 1, &mut budget).unwrap();
        let source = super::super::SourceContext::new(&timed, &caps, 1);
        let racers =
            given::conditioned_racers_at_point(&frame, &actual, &source, &mut budget).unwrap();
        assert_eq!(racers.len(), 1);
        assert_eq!(
            racers[0].support,
            vec![(0, fraction(1, 4)), (1, fraction(3, 4))]
        );
        let mut checked = Vec::new();
        given::public_vectors(&racers, &mut budget, |vector, mass, budget| {
            let inventory = eligible_racers_at_point(&frame, &actual, &vector, &source, budget)?;
            let (cells, ages, _) =
                complete_cells_at_ready(&frame, &actual, &vector, &inventory, &source, budget)?;
            let due = vec![inventory[0].schedule.clone()];
            let mut completions = Vec::new();
            for mut cell in cells {
                cell.minimum(&[0], budget)?;
                // A supplied policy can also be inconsistent on a positive
                // row that the observed prefix never selected.
                let mut forged = cell.fork(budget)?;
                forged.given(0, 1 - vector[0].1, budget)?;
                assert!(given::ordered_trees_at_ready(
                    forged,
                    &frame,
                    (&actual, &inventory, claim.scheduler()),
                    &ages,
                    &due,
                    &source,
                    budget
                )?
                .is_empty());
                completions.extend(given::ordered_trees_at_ready(
                    cell,
                    &frame,
                    (&actual, &inventory, claim.scheduler()),
                    &ages,
                    &due,
                    &source,
                    budget,
                )?);
            }
            assert!(
                !completions.is_empty(),
                "every positive G row has a causal completion at the same actual Ready"
            );
            let delay = fraction(vector[0].1, 1);
            for cell in completions {
                assert!(cell.contains_ready(actual.clocks(), 1, budget)?);
                assert!(cell.contains_ready_fire(actual.clocks(), &delay, 1, budget)?);
                assert!(!cell.contains_ready_fire(actual.clocks(), &fraction(2, 1), 1, budget)?);
            }
            checked.push((vector[0].1, mass));
            Ok(())
        })
        .unwrap();
        assert_eq!(checked, vec![(0, fraction(1, 4)), (1, fraction(3, 4))]);
        assert_eq!(actual.clocks().get(0), Some(&fraction(1, 4)));
        assert_eq!(
            frame.corner,
            vec![0],
            "the closure corner is not the actual clock tuple"
        );
    }

    #[trace(
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20",
        "FR-204-AC-20"
    )]
    #[test]
    fn symbolic_ready_completion_conjoins_draws_and_keeps_native_post_choices_existential() {
        for (reset, unique) in [(false, true), (true, false), (true, true)] {
            let modified: &[&str] = if reset {
                &["phase", "retried", "x"]
            } else {
                &["phase"]
            };
            let mut document: serde_json::Value = serde_json::from_slice(
                &crate::timed_world::document(&["x"], &[("choose", modified)]),
            )
            .unwrap();
            document["types"][1]["operations"][0]["params"] =
                serde_json::json!([crate::timed_world::boolean_parameter("choose", "hit")]);
            let reset_post = if reset { " and self.x = 0 ms" } else { "" };
            let unique_post = if reset && unique {
                " and self.retried = true"
            } else {
                ""
            };
            let body = format!("{}\
                pre Ready using v on M::Call::choose {{ self.x >= 0 ms }}\n\
                post Chosen using v on M::Call::choose {{ (if hit then self.phase = 1 else self.phase = 2){reset_post}{unique_post} }}\n\
                time invariant First when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
                time invariant Second when {{ self.phase = 2 }} {{ self.x <= 0 ms }}\n\
                random M::Call::choose(hit) ~ {{ true: 1, false: 1 }};\n\
                workload W on M {{ weight Call::choose = 1; }}\n\
                probabilistic Law using inf on M under every scheduler on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE);
            let world = crate::timed_world::world(
                &serde_json::to_vec(&document).unwrap(),
                crate::timed_hand_models::PROFILES,
                &body,
            );
            let system = world.system();
            let claim = &world.package.checked().probabilistic_model().claims()[0];
            let timed = timed_for_subject(&system, claim.subject());
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 31;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let initial = budget.initial_states(&timed).unwrap().remove(0);
            let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let frame = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
            let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
            let inventory = physical_templates(&frame, &timed, &mut budget).unwrap();
            assert_eq!(inventory.len(), 1);
            assert_eq!(inventory[0].draws.len(), 2);
            let due = vec![inventory[0].schedule.clone()];
            let (mut cell, ages) = law_cell::LawCell::new_for_actual_ready(
                &frame.region,
                &frame.live_slots,
                &grid.caps,
                grid.caps.len(),
                1,
                &mut budget,
            )
            .unwrap();
            cell.minimum(&[0], &mut budget).unwrap();
            cell.given(0, grid.scale, &mut budget).unwrap();
            // Raw native source relation intentionally leaves post legality
            // to this owner, so it must inspect both positive current draws.
            let every = given::ordered_trees_at_ready(
                cell.fork(&mut budget).unwrap(),
                &frame,
                (&initial, &inventory, claim.scheduler()),
                &ages,
                &due,
                &source,
                &mut budget,
            )
            .unwrap();
            assert_eq!(!every.is_empty(), reset,
                "one favourable draw at fixed proposal1 is insufficient; admitted reset0 makes every draw legal");
            let workload = given::ordered_trees_at_ready(
                cell.fork(&mut budget).unwrap(),
                &frame,
                (
                    &initial,
                    &inventory,
                    &filament_checked::model::probabilistic::ProbScheduler::Workload("W".into()),
                ),
                &ages,
                &due,
                &source,
                &mut budget,
            );
            if !reset {
                assert!(matches!(workload, Err(Error::Build(issue)) if matches!(*issue,
                    crate::ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::DelayWeightedFraction))),
                    "a selected positive zero-post draw retains the original workload typed unavailable boundary");
            } else {
                assert_eq!(!workload.unwrap().is_empty(), unique,
                    "Every may select native data posts, while PM3 must inspect the whole enabled post set per draw");
            }
            if reset && !unique {
                assert!(
                    every.len() > 1,
                    "genuine data post alternatives remain existential causal laws"
                );
                let point = delayed(&timed, &initial, &fraction(1, 1), meter);
                let actual = super::super::physical_choices_at_point(
                    &point,
                    &inventory,
                    &timed,
                    &mut budget,
                )
                .unwrap();
                for draw in &actual[0].draws {
                    let keys = draw
                        .posts
                        .iter()
                        .map(|post| {
                            super::super::discrete_key(&timed, post.post(), &mut budget).unwrap()
                        })
                        .collect::<std::collections::BTreeSet<_>>();
                    assert!(keys.len() > 1);
                }
            }
            let spent = *budget.storage;
            cancel.cancel(filament_exact::CancelCause::Deadline);
            budget.limits.storage_bytes = spent;
            assert!(matches!(
                given::ordered_trees_at_ready(
                    cell,
                    &frame,
                    (&initial, &inventory, claim.scheduler()),
                    &ages,
                    &due,
                    &source,
                    &mut budget
                ),
                Err(Error::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::Deadline
            ));
            assert_eq!(*budget.storage, spent);
        }
    }
    #[trace(
        "FR-204-AC-19",
        "FR-204-AC-20",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20"
    )]
    #[test]
    fn symbolic_workload_completion_keeps_original_inventory_across_due_posts() {
        let world = crate::timed_world::general_original_share_world(
            false,
            ">= rational(1,10)",
            "<= rational(1,4)",
        );
        let system = world.system();
        let claim = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let timed = timed_for_subject(&system, claim.subject());
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let ready = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
        let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
        let racers =
            given::conditioned_racers_at_point(&ready, &initial, &source, &mut budget).unwrap();
        let vector = racers
            .iter()
            .map(|racer| (racer.schedule.clone(), grid.scale))
            .collect::<Vec<_>>();
        let inventory =
            eligible_racers_at_point(&ready, &initial, &vector, &source, &mut budget).unwrap();
        assert_eq!(inventory.len(), 3);
        assert_eq!(
            inventory
                .iter()
                .filter(|choice| choice.identity.operation.contains("Call/a"))
                .count(),
            2
        );
        let due = inventory
            .iter()
            .map(|choice| choice.schedule.clone())
            .collect::<Vec<_>>();
        let (cells, ages, _) =
            complete_cells_at_ready(&ready, &initial, &vector, &inventory, &source, &mut budget)
                .unwrap();
        let mut complete = Vec::new();
        for mut cell in cells {
            cell.minimum(&[0, 1, 2], &mut budget).unwrap();
            complete.extend(
                given::ordered_trees_at_ready(
                    cell,
                    &ready,
                    (&initial, &inventory, claim.scheduler()),
                    &ages,
                    &due,
                    &source,
                    &mut budget,
                )
                .unwrap(),
            );
        }
        assert!(!complete.is_empty(), "every positive native PM2/current-draw history has a causal response under one common law");
        for cell in complete {
            assert!(cell
                .contains_ready_fire(initial.clocks(), &fraction(1, 1), grid.scale, &mut budget)
                .unwrap());
            assert!(!cell
                .contains_ready_fire(initial.clocks(), &fraction(0, 1), grid.scale, &mut budget)
                .unwrap());
        }
        assert_eq!(
            inventory.len(),
            3,
            "hypothetical posts cannot replace the immutable Ready population"
        );
    }
    #[trace(
        "FR-196-AC-31",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn actual_saturated_ready_keeps_native_source_age_through_conditioning_and_plan() {
        let document = crate::timed_world::document(&["x"], &[("a", &[])]);
        let body = format!(
            "{}\
            pre A using v on M::Call::a {{ self.x >= 0 ms }}\n\
            post Same using v on M::Call::a {{ true }}\n\
            delay M::Call::a ~ discrete {{ 0 ms: 1, 1 ms: 3 }};\n\
            probabilistic Law using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.checked().probabilistic_model().claims()[0];
        let timed = timed_for_subject(&system, claim.subject());
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let age = fraction(1001, 4);
        let actual = delayed(&timed, &initial, &age, meter);
        let ready = Frame::at_point(&timed, &actual, &grid.caps, grid.scale, &mut budget).unwrap();
        assert_eq!(ready.region.places(), vec![ClockPlace::Saturated]);
        let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
        let racers =
            given::conditioned_racers_at_point(&ready, &actual, &source, &mut budget).unwrap();
        assert_eq!(racers.len(), 1);
        assert_eq!(
            racers[0].support,
            vec![(0, fraction(1, 4)), (grid.scale, fraction(3, 4))]
        );
        let vector = vec![(racers[0].schedule.clone(), grid.scale)];
        let plans = laws_at_fire(
            &ready,
            &actual,
            &vector,
            &fraction(1, 1),
            std::slice::from_ref(&racers[0].schedule),
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(plans.len(), 1);
        assert_eq!(plans[0]._given_probability, fraction(3, 4));
        assert!(plans[0]._current_ages.iter().all(|age| matches!(age, law_cell::Age::Origin(_))),
            "actual-only conditioning and complete-cell construction retain every old saturated source origin");
        assert_eq!(plans[0]._actual_ready.as_ref().unwrap().get(0), Some(&age));
        assert!(plans[0]
            .cell
            .contains_ready_fire(actual.clocks(), &fraction(1, 1), grid.scale, &mut budget)
            .unwrap());
    }
    fn later_mixed_draw_world(reset: bool) -> crate::timed_world::World {
        crate::timed_world::mixed_due_draw_world(crate::timed_hand_models::PROFILES, reset)
    }

    #[trace(
        "FR-196-AC-28",
        "FR-204-AC-20",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20"
    )]
    #[test]
    fn symbolic_later_tie_keeps_mixed_positive_draws_as_causal_obligations() {
        for reset in [false, true] {
            let world = later_mixed_draw_world(reset);
            let system = world.system();
            let claim = &world.package.checked().probabilistic_model().claims()[0];
            let timed = timed_for_subject(&system, claim.subject());
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            // The reset branch retains 8,042,973 bytes, above the shared 8,000,000-byte test
            // default; that default is a test constant, not a spec value.
            limits.storage_bytes = 512_000_000;
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let initial = budget.initial_states(&timed).unwrap().remove(0);
            let ready = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
            let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
            let racers =
                given::conditioned_racers_at_point(&ready, &initial, &source, &mut budget).unwrap();
            assert_eq!(racers.len(), 3);
            let vector = racers
                .iter()
                .map(|racer| {
                    assert_eq!(racer.support, vec![(grid.scale, fraction(1, 1))]);
                    (racer.schedule.clone(), grid.scale)
                })
                .collect::<Vec<_>>();
            let inventory =
                eligible_racers_at_point(&ready, &initial, &vector, &source, &mut budget).unwrap();
            assert_eq!(inventory.len(), 3);
            let due = inventory
                .iter()
                .map(|choice| choice.schedule.clone())
                .collect::<Vec<_>>();
            let fire = delayed(&timed, &initial, &fraction(1, 1), meter);
            let first =
                super::super::physical_choices_at_point(&fire, &inventory, &timed, &mut budget)
                    .unwrap();
            assert_eq!(
                first.len(),
                3,
                "every original due identity has all positive draws feasible at the first Fire"
            );
            let a = first
                .iter()
                .find(|choice| choice.identity.operation.contains("Call/a"))
                .unwrap();
            let reached = timed
                .steps_over_candidates(
                    vec![a.draws[0].posts[0].clone()],
                    &fire,
                    &mut budget.meter.ctx_mut(),
                )
                .unwrap()
                .remove(0)
                .1;
            let later =
                Frame::at_point(&timed, &reached, &grid.caps, grid.scale, &mut budget).unwrap();
            let later_templates = physical_templates(&later, &timed, &mut budget).unwrap();
            let b = later_templates
                .iter()
                .find(|choice| choice.identity.operation.contains("Call/b"))
                .unwrap();
            let mut feasible = b
                .draws
                .iter()
                .map(|draw| {
                    assert!(!draw.probability.is_zero());
                    super::super::qualify_physical_draw(
                        &reached,
                        draw,
                        &timed,
                        &mut budget,
                        |_, _| Ok(()),
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>();
            feasible.sort();
            assert_eq!(feasible, if reset { vec![true,true] } else { vec![false,true] },
                "the later native B identity has two positive draws; zero post mass is not whole-identity disabledness");
            let c = later_templates
                .iter()
                .find(|choice| choice.identity.operation.contains("Call/c"))
                .unwrap();
            assert!(
                c.draws
                    .iter()
                    .all(|draw| super::super::qualify_physical_draw(
                        &reached,
                        draw,
                        &timed,
                        &mut budget,
                        |_, _| Ok(())
                    )
                    .unwrap()),
                "another original remaining due identity is enabled while B has a mixed draw law"
            );
            let (cells, ages, _) = complete_cells_at_ready(
                &ready,
                &initial,
                &vector,
                &inventory,
                &source,
                &mut budget,
            )
            .unwrap();
            assert!(!cells.is_empty());
            for mut cell in cells {
                cell.minimum(&[0, 1, 2], &mut budget).unwrap();
                let completed = given::ordered_trees_at_ready(
                    cell,
                    &ready,
                    (&initial, &inventory, claim.scheduler()),
                    &ages,
                    &due,
                    &source,
                    &mut budget,
                );
                if reset {
                    assert!(
                        !completed.unwrap().is_empty(),
                        "a native common reset makes every later positive B draw feasible"
                    );
                } else {
                    let error = completed.err().expect("mixed B draw cannot be discharged as disabled during the A-first positive workload history");
                    assert!(matches!(error, Error::Build(issue) if matches!(*issue,
                        crate::ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::DelayWeightedFraction))),
                        "the original workload qualifier preserves its typed unavailable refusal for a positive zero-post draw");
                }
            }
        }
    }
    #[trace(
        "FR-196-AC-28",
        "FR-204-AC-19",
        "FR-204-AC-20",
        "FR-204-AC-45",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20"
    )]
    #[test]
    fn actual_current_selection_preserves_mixed_inventory_until_positive_choice() {
        for reset in [false, true] {
            let world = later_mixed_draw_world(reset);
            let system = world.system();
            let claim = &world.package.checked().probabilistic_model().claims()[0];
            let timed = timed_for_subject(&system, claim.subject());
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 61;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let initial = budget.initial_states(&timed).unwrap().remove(0);
            let ready = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
            let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
            let racers =
                given::conditioned_racers_at_point(&ready, &initial, &source, &mut budget).unwrap();
            let vector = racers
                .iter()
                .map(|racer| (racer.schedule.clone(), grid.scale))
                .collect::<Vec<_>>();
            let inventory =
                eligible_racers_at_point(&ready, &initial, &vector, &source, &mut budget).unwrap();
            assert_eq!(inventory.len(), 3);
            let original = inventory
                .iter()
                .map(|choice| choice.schedule.clone())
                .collect::<Vec<_>>();
            let fire = delayed(&timed, &initial, &fraction(1, 1), meter);
            let ordinary =
                super::super::physical_choices_at_point(&fire, &inventory, &timed, &mut budget)
                    .unwrap();
            let selected = super::super::current_physical_choices_at_point(
                &fire,
                &inventory,
                &original,
                &timed,
                &mut budget,
            )
            .unwrap();
            assert_eq!(ordinary.len(), 3);
            assert_eq!(selected.len(), ordinary.len());
            for (left, right) in ordinary.iter().zip(&selected) {
                assert_eq!(left.schedule, right.schedule);
                assert_eq!(left.draws.len(), right.draws.len());
                for (left, right) in left.draws.iter().zip(&right.draws) {
                    assert_eq!(left.probability, right.probability);
                    assert_eq!(
                        left.pending, right.pending,
                        "complete rows retain original canonical draw bytes"
                    );
                    assert_eq!(left.posts.len(), right.posts.len());
                    for (left, right) in left.posts.iter().zip(&right.posts) {
                        let root = crate::exec_fixture::Root::new();
                        let ctx = root.ctx();
                        assert_eq!(
                            left.reset(fire.clocks(), ctx.bounds(), ctx.builder())
                                .unwrap(),
                            right
                                .reset(fire.clocks(), ctx.bounds(), ctx.builder())
                                .unwrap()
                        );
                        assert_eq!(
                            super::super::discrete_key(&timed, left.post(), &mut budget).unwrap(),
                            super::super::discrete_key(&timed, right.post(), &mut budget).unwrap()
                        );
                    }
                }
            }
            let a = ordinary
                .iter()
                .find(|choice| choice.identity.operation.contains("Call/a"))
                .unwrap();
            let point = timed
                .steps_over_candidates(
                    vec![a.draws[0].posts[0].clone()],
                    &fire,
                    &mut budget.meter.ctx_mut(),
                )
                .unwrap()
                .remove(0)
                .1;
            let later =
                Frame::at_point(&timed, &point, &grid.caps, grid.scale, &mut budget).unwrap();
            let remaining = original
                .iter()
                .filter(|schedule| *schedule != &a.schedule)
                .cloned()
                .collect::<Vec<_>>();
            let templates = physical_templates(&later, &timed, &mut budget).unwrap();
            let (potential, disabled) = given::remaining_choices(
                &later,
                Some(&point),
                &original,
                &remaining,
                true,
                &source,
                &mut budget,
            )
            .unwrap();
            assert_eq!(
                potential.len(),
                2,
                "preselection discovery must retain the mixed identity"
            );
            assert!(disabled.is_empty());
            let b = potential
                .iter()
                .find(|choice| choice.identity.operation.contains("Call/b"))
                .unwrap();
            let c = potential
                .iter()
                .find(|choice| choice.identity.operation.contains("Call/c"))
                .unwrap();
            assert_eq!(b.draws.len(), 2);
            assert!(b
                .draws
                .iter()
                .all(|draw| draw.probability == fraction(1, 2)));
            assert_eq!(
                b.draws.iter().filter(|draw| draw.posts.is_empty()).count(),
                usize::from(!reset)
            );
            let (_, every_disabled) = given::remaining_choices(
                &later,
                Some(&point),
                &original,
                &remaining,
                false,
                &source,
                &mut budget,
            )
            .unwrap();
            assert!(
                every_disabled.is_empty(),
                "an unselected Every mixed identity has no disabled-neutral discharge"
            );
            let all =
                super::super::physical_choices_at_point(&point, &templates, &timed, &mut budget)
                    .unwrap();
            let fair =
                super::super::enabled_physical_identities(&later, &timed, grid.scale, &mut budget)
                    .unwrap();
            let all_ids = all
                .iter()
                .map(|choice| choice.schedule.clone())
                .collect::<Vec<_>>();
            assert_eq!(
                fair.iter()
                    .map(|(schedule, _)| schedule.clone())
                    .collect::<Vec<_>>(),
                all_ids,
                "the original fairness ALL-complete theorem is unchanged"
            );
            assert_eq!(all.len(), if reset { 2 } else { 1 });
            let shares = super::super::workload::selection_probabilities(
                &inventory,
                &remaining,
                &potential,
                "Quiet",
                &source,
                &mut budget,
            )
            .unwrap();
            let positive = potential
                .iter()
                .zip(&shares)
                .filter_map(|(choice, share)| {
                    if choice.schedule == b.schedule {
                        assert_eq!(*share, fraction(0, 1));
                    }
                    if choice.schedule == c.schedule {
                        assert_eq!(*share, fraction(1, 1));
                    }
                    (!share.is_zero()).then(|| choice.schedule.clone())
                })
                .collect::<Vec<_>>();
            assert_eq!(positive, vec![c.schedule.clone()]);
            let current = super::super::current_physical_choices_at_point(
                &point,
                &templates,
                &positive,
                &timed,
                &mut budget,
            )
            .unwrap();
            assert_eq!(
                current.len(),
                1,
                "zero-share B must not trigger a selected-law refusal"
            );
            assert_eq!(current[0].schedule, c.schedule);
            let before_refusal = *budget.storage;
            let b_selected = super::super::current_physical_choices_at_point(
                &point,
                &templates,
                std::slice::from_ref(&b.schedule),
                &timed,
                &mut budget,
            );
            if reset {
                let b_selected = b_selected.unwrap();
                assert_eq!(b_selected.len(), 1);
                assert!(b_selected[0]
                    .draws
                    .iter()
                    .all(|draw| !draw.posts.is_empty()));
            } else {
                assert!(matches!(b_selected, Err(Error::Build(issue)) if matches!(*issue,
                    crate::ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::DelayWeightedFraction))),
                    "actually selecting mixed B must preserve the existing typed unavailable boundary");
                assert!(
                    *budget.storage > before_refusal && before_refusal > 61,
                    "a semantic refusal retains the original spent request prefix"
                );
            }
            let after_c = timed
                .steps_over_candidates(
                    vec![current[0].draws[0].posts[0].clone()],
                    &point,
                    &mut budget.meter.ctx_mut(),
                )
                .unwrap()
                .remove(0)
                .1;
            let after_c_frame =
                Frame::at_point(&timed, &after_c, &grid.caps, grid.scale, &mut budget).unwrap();
            let after_c_templates =
                physical_templates(&after_c_frame, &timed, &mut budget).unwrap();
            let after_b = super::super::current_physical_choices_at_point(
                &after_c,
                &after_c_templates,
                std::slice::from_ref(&b.schedule),
                &timed,
                &mut budget,
            )
            .unwrap();
            let (after_potential, after_disabled) = given::remaining_choices(
                &after_c_frame,
                Some(&after_c),
                &original,
                std::slice::from_ref(&b.schedule),
                true,
                &source,
                &mut budget,
            )
            .unwrap();
            if reset {
                assert_eq!(after_b.len(), 1);
                assert_eq!(after_potential.len(), 1);
                assert!(after_disabled.is_empty());
            } else {
                let native_b = after_c_templates
                    .iter()
                    .find(|choice| choice.schedule == b.schedule)
                    .unwrap();
                assert_eq!(native_b.draws.len(), 2);
                for draw in &native_b.draws {
                    assert!(!draw.probability.is_zero());
                    assert!(!super::super::qualify_physical_draw(
                        &after_c,
                        draw,
                        &timed,
                        &mut budget,
                        |_, _| Ok(())
                    )
                    .unwrap());
                }
                assert!(
                    after_b.is_empty(),
                    "a genuine all-empty identity is omitted instead of refused"
                );
                assert!(after_potential.is_empty());
                assert_eq!(
                    after_disabled,
                    vec![b.schedule.clone()],
                    "Every may select C first and its real native post then disables unselected B"
                );
            }
            let spent = *budget.storage;
            cancel.cancel(filament_exact::CancelCause::Deadline);
            budget.limits.storage_bytes = spent;
            assert!(matches!(
                super::super::current_physical_choices_at_point(
                    &point,
                    &templates,
                    &positive,
                    &timed,
                    &mut budget
                ),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            assert!(matches!(
                super::super::physical_choices_at_point(&point, &templates, &timed, &mut budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            cancel.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                super::super::potential_physical_choices_at_point(
                    &point,
                    &templates,
                    &remaining,
                    &timed,
                    &mut budget
                ),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            assert_eq!(*budget.storage, spent);
        }
    }
}
