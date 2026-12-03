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
use num_traits::ToPrimitive;

pub(super) struct Plan {
    /// Numerical plans retain an abstract Fire target. Actual-point plans
    /// retain their original Ready; `actual_ready` supplies its exact clocks.
    pub(super) frame: Frame,
    pub(super) tie: Vec<Schedule>,
    pub(super) choices: Vec<PhysicalChoice>,
    pub(super) cell: law_cell::LawCell,
    pub(super) alternatives: Vec<law_cell::LawCell>,
    pub(super) given_probability: Rational,
    pub(super) actual_ready: Option<fsl_eval::simulation::model::ClockValuation>,
    pub(super) given: Vec<(Schedule, u64)>,
    pub(super) inventory: Vec<PhysicalChoice>,
    pub(super) remaining: Vec<Schedule>,
    pub(super) elapsed: Option<Rational>,
    pub(super) current_ages: Vec<law_cell::Age>,
}

/// Authenticate the native live order and region using the actual clock tuple.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn authenticate_ready(
    ready: &Frame,
    actual: &TimedState,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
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
            values.push(budget.rational_copy(timed, value)?);
            live_caps.push(caps[slot]);
        }
    }
    if slots != ready.live_slots
        || super::CheckerRegion::from_valuation(&values, &live_caps, scale).as_ref()
            != Some(&ready.region)
    {
        return Err(unavailable());
    }
    for invariant in budget.invariants(timed, actual.discrete())? {
        budget.work(1)?;
        if !invariant.holds(actual.clocks()) {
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
    budget: &mut Budget<'_>,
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
    budget: &mut Budget<'_>,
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
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    eligible_racers_with(ready, None, given, source, budget)
}

/// Eligibility uses every complete window branch on this actual Ready fiber.
#[implements(
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-20"
)]
pub(super) fn eligible_racers_at_point(
    ready: &Frame,
    actual: &TimedState,
    given: &[(Schedule, u64)],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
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
    budget: &mut Budget<'_>,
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
    budget: &mut Budget<'_>,
) -> Result<(Vec<law_cell::LawCell>, Vec<law_cell::Age>, Vec<u64>), Error> {
    complete_cells_with(ready, given, eligible, false, source, budget)
}

/// The same original windows, retaining signed saturated source origins for
/// the exact authenticated Ready fiber instead of forgetting their identity.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn complete_cells_at_ready(
    ready: &Frame,
    actual: &TimedState,
    given: &[(Schedule, u64)],
    eligible: &[PhysicalChoice],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<(Vec<law_cell::LawCell>, Vec<law_cell::Age>, Vec<u64>), Error> {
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
    budget: &mut Budget<'_>,
) -> Result<(Vec<law_cell::LawCell>, Vec<law_cell::Age>, Vec<u64>), Error> {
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
pub(super) fn laws_at_fire(
    ready: &Frame,
    actual_ready: &TimedState,
    given: &[(Schedule, u64)],
    elapsed: &Rational,
    due: &[Schedule],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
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
    let mut given_probability = Rational::from_integer(filament_exact::Integer::from(1_u64));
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
        .delay(actual_ready, elapsed)
        .map_err(super::reset_long_run::timed_stop)?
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
        for cell in
            given::ordered_trees_at_point(cell, ready, &fire, &ages, due, &actual, source, budget)?
        {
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
        clocks.push(budget.rational_copy(source.timed, value)?);
    }
    result.push(Plan {
        frame: ready.fork(source.timed, budget)?,
        tie,
        choices,
        cell,
        alternatives,
        given_probability,
        actual_ready: Some(fsl_eval::simulation::model::ClockValuation::new(clocks)),
        given: saved_given,
        inventory: eligible,
        remaining,
        elapsed: Some(budget.rational_copy(source.timed, elapsed)?),
        current_ages: ages,
    });
    Ok(result)
}

/// Prove the complete offered policy, one original public Given vector at a
/// time. Law alternatives establish existence and carry no probability mass.
/// The caller separately authenticates the actual Tick/Class action role.
#[implements(
    "FR-202-AC-8",
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
pub(super) fn admit_policy_at_point(
    ready: &Frame,
    actual: &TimedState,
    rows: &[crate::FreeDelayActionRow],
    scheduler: &fsl_semantics::check::ProbScheduler,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    authenticate_ready(ready, actual, source, budget)?;
    let racers = given::conditioned_racers_at_point(ready, actual, source, budget)?;
    let expected = racers.iter().try_fold(1_usize, |count, racer| {
        count.checked_mul(racer.support.len())
    });
    if expected != Some(rows.len()) || rows.is_empty() {
        return Ok(false);
    }
    let Some(family) = rows[0]
        .free
        .first()
        .map(|(_, delay)| matches!(delay, crate::FreeDelay::Class(_)))
    else {
        return Ok(false);
    };
    for (index, row) in rows.iter().enumerate() {
        budget.work(row.given.len().saturating_add(row.free.len()))?;
        if row.free.is_empty()
            || row.given.len() != racers.len()
            || row
                .free
                .iter()
                .any(|(_, delay)| matches!(delay, crate::FreeDelay::Class(_)) != family)
            || row
                .given
                .iter()
                .zip(&racers)
                .any(|((schedule, ticks), racer)| {
                    schedule != &racer.schedule
                        || !racer
                            .support
                            .iter()
                            .any(|(value, mass)| value == ticks && !mass.is_zero())
                })
            || index > 0
                && rows[index - 1]
                    .given
                    .iter()
                    .map(|(_, ticks)| ticks)
                    .cmp(row.given.iter().map(|(_, ticks)| ticks))
                    != std::cmp::Ordering::Less
        {
            return Ok(false);
        }
    }
    // Native eligibility depends on the original Given identity set, not on
    // which positive support tuple was selected. Every tuple is proved below.
    let inventory = eligible_racers_at_point(ready, actual, &rows[0].given, source, budget)?;
    for row in rows {
        if !policy_row_coverage(&inventory, row, source, budget)? {
            return Ok(false);
        }
    }
    let chain = if family {
        let maximum = rows
            .iter()
            .flat_map(|row| &row.free)
            .filter_map(|(_, delay)| match delay {
                crate::FreeDelay::Class(class) => Some(class.steps),
                crate::FreeDelay::Tick(_) => None,
            })
            .max()
            .ok_or_else(unavailable)?;
        let given_max = racers
            .iter()
            .flat_map(|racer| &racer.support)
            .map(|(ticks, _)| *ticks)
            .max()
            .unwrap_or(0);
        Some(policy_class_chain(
            ready, maximum, given_max, source, budget,
        )?)
    } else {
        None
    };
    let mut valid = true;
    let mut index = 0_usize;
    given::public_vectors(&racers, budget, |vector, _mass, budget| {
        let Some(row) = rows.get(index) else {
            valid = false;
            return Ok(());
        };
        index = index.checked_add(1).ok_or(Error::KeySizeOverflow)?;
        if row.given != vector {
            valid = false;
            return Ok(());
        }
        let (cells, ages, _) =
            complete_cells_at_ready(ready, actual, &vector, &inventory, source, budget)?;
        let mut legal = false;
        for mut cell in cells {
            let due = restrict_policy_row_with(
                &mut cell,
                &ages,
                &inventory,
                row,
                ready,
                chain
                    .as_ref()
                    .map(|(timer, chain)| (*timer, chain.as_slice())),
                source,
                budget,
            )?;
            if due.is_empty() || !cell.contains_ready(actual.clocks(), source.scale, budget)? {
                continue;
            }
            for law in given::ordered_trees_at_ready(
                cell, ready, actual, &ages, &due, &inventory, scheduler, source, budget,
            )? {
                legal |= law.contains_ready(actual.clocks(), source.scale, budget)?;
            }
        }
        valid &= legal;
        Ok(())
    })?;
    budget.work(0)?;
    Ok(valid && index == rows.len())
}

/// Apply one supplied row before its minimum is labelled. The caller supplies
/// the same complete original cell/windows and authenticates the actual Ready.
#[implements(
    "FR-202-AC-8",
    "FR-204-AC-9",
    "FR-204-AC-11",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
pub(super) fn restrict_policy_row(
    cell: &mut law_cell::LawCell,
    ages: &[law_cell::Age],
    inventory: &[PhysicalChoice],
    row: &crate::FreeDelayActionRow,
    ready: &Frame,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<Schedule>, Error> {
    if !policy_row_coverage(inventory, row, source, budget)? {
        return Ok(Vec::new());
    }
    let chain = if row
        .free
        .iter()
        .any(|(_, delay)| matches!(delay, crate::FreeDelay::Class(_)))
    {
        let maximum = row
            .free
            .iter()
            .filter_map(|(_, delay)| match delay {
                crate::FreeDelay::Class(class) => Some(class.steps),
                crate::FreeDelay::Tick(_) => None,
            })
            .max()
            .ok_or_else(unavailable)?;
        Some(policy_class_chain(
            ready,
            maximum,
            row.given.iter().map(|(_, ticks)| *ticks).max().unwrap_or(0),
            source,
            budget,
        )?)
    } else {
        None
    };
    restrict_policy_row_with(
        cell,
        ages,
        inventory,
        row,
        ready,
        chain
            .as_ref()
            .map(|(timer, chain)| (*timer, chain.as_slice())),
        source,
        budget,
    )
}

#[implements("FR-202-AC-8", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
fn policy_row_coverage(
    inventory: &[PhysicalChoice],
    row: &crate::FreeDelayActionRow,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    budget.work(
        inventory
            .len()
            .saturating_add(row.given.len())
            .saturating_add(row.free.len()),
    )?;
    if row.free.is_empty()
        || row.given.len().checked_add(row.free.len()) != Some(inventory.len())
        || inventory
            .windows(2)
            .any(|pair| pair[0].schedule >= pair[1].schedule)
        || row.given.windows(2).any(|pair| pair[0].0 >= pair[1].0)
        || row.free.windows(2).any(|pair| pair[0].0 >= pair[1].0)
    {
        return Ok(false);
    }
    let family = matches!(row.free[0].1, crate::FreeDelay::Class(_));
    if row
        .free
        .iter()
        .any(|(_, delay)| matches!(delay, crate::FreeDelay::Class(_)) != family)
    {
        return Ok(false);
    }
    for choice in inventory {
        let present = if given::is_given(source.timed, &choice.identity.operation) {
            row.given
                .binary_search_by(|(schedule, _)| schedule.cmp(&choice.schedule))
                .is_ok()
        } else {
            row.free
                .binary_search_by(|(schedule, _)| schedule.cmp(&choice.schedule))
                .is_ok()
        };
        if !present {
            return Ok(false);
        }
    }
    Ok(true)
}

#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-33")]
fn policy_timer_cap(
    ready: &Frame,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<u64, Error> {
    let system = source.timed.system();
    crate::probability_certificate::document::timed::run::class_timer_cap_with(
        system,
        &ready.state,
        source.scale,
        budget,
        |budget, state| {
            let mut admission = crate::ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            system
                .actions_with_budget(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.expansion_refusal(error))?
                .map_err(|_| Error::Build(Box::new(crate::ExactProbBuildIssue::UndecidedSuccessor)))
        },
        |budget, declaring, name, expected| {
            let mut admission = crate::ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            system
                .operation_text_with_budget(
                    declaring,
                    name,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map(|text| text == Some(expected))
                .map_err(|error| admission.refusal(error))
        },
        |budget, value, scale| {
            budget
                .ticks(value, scale)?
                .as_big()
                .to_u64()
                .ok_or_else(unavailable)
        },
        |budget, amount| budget.work(amount),
    )
}

#[implements("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-33")]
fn policy_class_chain(
    ready: &Frame,
    maximum: u32,
    given_max: u64,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<(u64, Vec<super::CheckerRegion>), Error> {
    let timer = policy_timer_cap(ready, source, budget)?;
    let region = {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        ready
            .region
            .with_race_clock_with_budget(
                timer.checked_add(1).ok_or_else(unavailable)?,
                &mut admission,
                budget.cancel,
            )
            .map_err(|error| admission.refusal(error))?
            .ok_or_else(unavailable)?
    };
    let mut chain = Vec::new();
    let shared = std::cell::RefCell::new(budget);
    let kept = crate::probability_certificate::document::timed::run::class_row_successors(
        region,
        timer,
        maximum,
        given_max,
        &mut chain,
        || shared.borrow_mut().work(1),
        |region| {
            let mut borrowed = shared.borrow_mut();
            let budget = &mut **borrowed;
            let mut admission = crate::ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            region
                .successor_with_budget(&mut admission, budget.cancel)
                .map_err(|error| admission.refusal(error))
        },
        |chain, region| {
            let mut budget = shared.borrow_mut();
            budget.reserve_vector(chain, 1)?;
            chain.push(region);
            Ok(())
        },
    )?;
    if !kept {
        return Err(unavailable());
    }
    Ok((timer, chain))
}

#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-33")]
fn policy_classes_valid(
    row: &crate::FreeDelayActionRow,
    chain: &[super::CheckerRegion],
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    let mut instants = budget.vector(chain.len())?;
    for region in chain {
        instants.push(region.instant());
    }
    let mut sets = budget.vector(row.free.len())?;
    let mut offered = budget.vector(row.free.len())?;
    for (_, delay) in &row.free {
        let crate::FreeDelay::Class(class) = delay else {
            return Ok(false);
        };
        if usize::try_from(class.steps)
            .ok()
            .is_none_or(|step| step >= chain.len())
        {
            return Ok(false);
        }
        let mut set = budget.vector(1)?;
        set.push(class.steps);
        sets.push(set);
        offered.push(*class);
    }
    let mut generated = Vec::new();
    let limit = budget.limits.states;
    let cancel = budget.cancel;
    crate::probability_certificate::document::timed::class_race::enumerate_classes_with_buffers(
        &instants,
        &sets,
        limit,
        cancel,
        &mut generated,
        budget,
        |budget, _| budget.work(1),
        |budget| {
            let mut pending = budget.vector(1)?;
            pending.push(Vec::new());
            Ok(pending)
        },
        |budget, prefix, spare| {
            budget.work(prefix.len())?;
            let mut copy = budget.vector(
                prefix
                    .len()
                    .checked_add(spare)
                    .ok_or(Error::KeySizeOverflow)?,
            )?;
            copy.extend_from_slice(prefix);
            Ok(copy)
        },
        |budget, rows, additional| budget.reserve_vector(rows, additional),
        |budget, row, class| {
            budget.reserve_vector(row, 1)?;
            row.push(class);
            Ok(())
        },
        |budget, rows| {
            crate::probability_certificate::document::timed::class_race::sort_class_rows_with(
                rows.as_mut_slice(),
                budget,
                |budget, work| budget.work(work),
            )
        },
    )?;
    for candidate in generated {
        budget.work(candidate.len())?;
        if candidate == offered {
            return Ok(true);
        }
    }
    Ok(false)
}

#[implements(
    "FR-202-AC-8",
    "FR-204-AC-9",
    "FR-204-AC-11",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
fn restrict_policy_row_with(
    cell: &mut law_cell::LawCell,
    ages: &[law_cell::Age],
    inventory: &[PhysicalChoice],
    row: &crate::FreeDelayActionRow,
    ready: &Frame,
    chain: Option<(u64, &[super::CheckerRegion])>,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<Schedule>, Error> {
    if !policy_row_coverage(inventory, row, source, budget)? {
        return Ok(Vec::new());
    }
    let class_mode = matches!(row.free[0].1, crate::FreeDelay::Class(_));
    if class_mode && !policy_classes_valid(row, chain.ok_or_else(unavailable)?.1, budget)? {
        return Ok(Vec::new());
    }
    let mut ticks = budget.vector(inventory.len())?;
    let mut classes = budget.vector(inventory.len())?;
    for (index, choice) in inventory.iter().enumerate() {
        if let Ok(at) = row
            .given
            .binary_search_by(|(schedule, _)| schedule.cmp(&choice.schedule))
        {
            let value = row.given[at].1;
            cell.given(index, value, budget)?;
            ticks.push(value);
            if let Some((_, chain)) = chain {
                let Some(step) = chain
                    .iter()
                    .position(|region| region.race_integer() == Some(value))
                else {
                    return Ok(Vec::new());
                };
                classes.push(crate::ClassDelta {
                    steps: u32::try_from(step).map_err(|_| unavailable())?,
                    rank: 0,
                });
            }
        } else {
            let at = row
                .free
                .binary_search_by(|(schedule, _)| schedule.cmp(&choice.schedule))
                .map_err(|_| unavailable())?;
            match row.free[at].1 {
                crate::FreeDelay::Tick(value) => {
                    cell.given(index, value, budget)?;
                    ticks.push(value);
                }
                crate::FreeDelay::Class(class) => {
                    let (timer, chain) = chain.ok_or_else(unavailable)?;
                    let Some(region) = usize::try_from(class.steps)
                        .ok()
                        .and_then(|step| chain.get(step))
                    else {
                        return Ok(Vec::new());
                    };
                    if !cell.region_at(
                        Some(index),
                        region,
                        &ready.live_slots,
                        region.caps(),
                        ages,
                        timer,
                        budget,
                    )? {
                        return Ok(Vec::new());
                    }
                    classes.push(class);
                }
            }
        }
    }
    let mut tied = budget.vector(inventory.len())?;
    let mut due = budget.vector(inventory.len())?;
    for left in 0..inventory.len() {
        for right in left..inventory.len() {
            let order = if class_mode {
                classes[left].cmp(&classes[right])
            } else {
                ticks[left].cmp(&ticks[right])
            };
            if !cell.proposal_order(left, right, order, budget)? {
                return Ok(Vec::new());
            }
        }
    }
    let least = if class_mode {
        classes
            .iter()
            .min()
            .and_then(|least| classes.iter().position(|class| class == least))
    } else {
        ticks
            .iter()
            .min()
            .and_then(|least| ticks.iter().position(|ticks| ticks == least))
    }
    .ok_or_else(unavailable)?;
    for (index, choice) in inventory.iter().enumerate() {
        if if class_mode {
            classes[index] == classes[least]
        } else {
            ticks[index] == ticks[least]
        } {
            tied.push(index);
            due.push(super::SourceAction::fork_schedule(
                &choice.schedule,
                budget,
            )?);
        }
    }
    cell.minimum(&tied, budget)?;
    Ok(due)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Integer;
    use fsl_eval::simulation::model::ClockValuation;
    use ix_trace_rs::trace;

    fn fraction(numerator: u64, denominator: u64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap()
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
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let actual = timed.delay(&initial, &fraction(1, 4)).unwrap().unwrap();
        let caps = [2];
        let source = super::super::SourceContext::new(&timed, &caps, 1);
        let frame = Frame {
            state: budget.state_copy(&timed, actual.discrete()).unwrap(),
            live_slots: vec![0],
            region: super::super::CheckerRegion::from_valuation(&[fraction(1, 4)], &caps, 1)
                .unwrap(),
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
        assert_eq!(valid[0].given_probability, fraction(1, 1));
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
            ClockValuation::new(vec![fraction(5, 4)]),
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
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let actual = timed.delay(&initial, &fraction(1, 4)).unwrap().unwrap();
        let caps = [3];
        let source = super::super::SourceContext::new(&timed, &caps, 1);
        let frame = Frame {
            state: actual.discrete().clone(),
            live_slots: vec![0],
            region: super::super::CheckerRegion::from_valuation(&[fraction(1, 4)], &caps, 1)
                .unwrap(),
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
            plans[0].given_probability,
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
            let claim = &world.package.graph().probabilistic_model().claims()[0];
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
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
                    plans[0].given_probability,
                    fraction(1, 1),
                    "post/law alternatives introduce no probability"
                );
                assert!(!plans[0].alternatives.is_empty(),"all legal causal post completions remain existential alternatives in the same history");
            } else {
                let half = timed.delay(&initial, &fraction(1, 2)).unwrap().unwrap();
                assert!(
                    !timed.steps(&half).unwrap().is_empty(),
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
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 17;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let actual = timed.delay(&initial, &fraction(1, 4)).unwrap().unwrap();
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
                    &actual,
                    &ages,
                    &due,
                    &inventory,
                    &claim.scheduler,
                    &source,
                    budget
                )?
                .is_empty());
                completions.extend(given::ordered_trees_at_ready(
                    cell,
                    &frame,
                    &actual,
                    &ages,
                    &due,
                    &inventory,
                    &claim.scheduler,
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
            let claim = &world.package.graph().probabilistic_model().claims()[0];
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 31;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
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
                &initial,
                &ages,
                &due,
                &inventory,
                &claim.scheduler,
                &source,
                &mut budget,
            )
            .unwrap();
            assert_eq!(!every.is_empty(), reset,
                "one favourable draw at fixed proposal1 is insufficient; admitted reset0 makes every draw legal");
            let workload = given::ordered_trees_at_ready(
                cell.fork(&mut budget).unwrap(),
                &frame,
                &initial,
                &ages,
                &due,
                &inventory,
                &fsl_semantics::check::ProbScheduler::Workload("W".into()),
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
                let point = timed.delay(&initial, &fraction(1, 1)).unwrap().unwrap();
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
                    &initial,
                    &ages,
                    &due,
                    &inventory,
                    &claim.scheduler,
                    &source,
                    &mut budget
                ),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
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
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Lower")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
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
                    &initial,
                    &ages,
                    &due,
                    &inventory,
                    &claim.scheduler,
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
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let age = fraction(1001, 4);
        let actual = timed.delay(&initial, &age).unwrap().unwrap();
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
        assert_eq!(plans[0].given_probability, fraction(3, 4));
        assert!(plans[0].current_ages.iter().all(|age| matches!(age, law_cell::Age::Origin(_))),
            "actual-only conditioning and complete-cell construction retain every old saturated source origin");
        assert_eq!(plans[0].actual_ready.as_ref().unwrap().get(0), Some(&age));
        assert!(plans[0]
            .cell
            .contains_ready_fire(actual.clocks(), &fraction(1, 1), grid.scale, &mut budget)
            .unwrap());
    }
    fn later_mixed_draw_world(reset: bool) -> crate::timed_world::World {
        let b_modifies: &[&str] = if reset { &["phase", "x"] } else { &["phase"] };
        let mut document: serde_json::Value =
            serde_json::from_slice(&crate::timed_world::document(
                &["x"],
                &[("a", &["phase"]), ("b", b_modifies), ("c", &["late"])],
            ))
            .unwrap();
        document["types"][1]["operations"][1]["params"] =
            serde_json::json!([crate::timed_world::boolean_parameter("b", "hit")]);
        let clock_post = if reset { " and self.x = 0 ms" } else { "" };
        let body = format!("{}\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ true }}\n\
            post BPost using v on M::Call::b {{ (if pre(self.late) then self.phase = 3 else (if pre(self.phase) = 0 or hit then self.phase = 2 else self.phase = 3)){clock_post} }}\n\
            pre C using v on M::Call::c {{ true }}\n\
            post CSame using v on M::Call::c {{ self.late = true }}\n\
            time invariant Good when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
            time invariant Blocked when {{ self.phase = 3 }} {{ self.x <= 0 ms }}\n\
            delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::c ~ discrete {{ 1 ms: 1 }};\n\
            random M::Call::b(hit) ~ {{ true: 1, false: 1 }};\n\
            workload W on M {{ weight Call::a = 1; weight Call::b = 1; weight Call::c = 1; }}\n\
            workload Quiet on M {{ weight Call::a = 1; weight Call::b = 0; weight Call::c = 1; }}\n\
            probabilistic Law using inf on M under W on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE);
        crate::timed_world::world(
            &serde_json::to_vec(&document).unwrap(),
            crate::timed_hand_models::PROFILES,
            &body,
        )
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
            let claim = &world.package.graph().probabilistic_model().claims()[0];
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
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
            let fire = timed.delay(&initial, &fraction(1, 1)).unwrap().unwrap();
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
                .steps_over_candidates(vec![a.draws[0].posts[0].clone()], &fire)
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
                    &initial,
                    &ages,
                    &due,
                    &inventory,
                    &claim.scheduler,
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
            let claim = &world.package.graph().probabilistic_model().claims()[0];
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 61;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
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
            let fire = timed.delay(&initial, &fraction(1, 1)).unwrap().unwrap();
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
                        assert_eq!(left.reset(fire.clocks()), right.reset(fire.clocks()));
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
                .steps_over_candidates(vec![a.draws[0].posts[0].clone()], &fire)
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
                .steps_over_candidates(vec![current[0].draws[0].posts[0].clone()], &point)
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
    #[trace(
        "FR-202-AC-8",
        "FR-196-AC-31",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn supplied_policy_proves_unobserved_given_rows_before_positive_current_draws() {
        for offered in [
            "honest",
            "illegal_unobserved",
            "missing",
            "repeated",
            "extra",
            "wrong_free",
            "given_only",
        ] {
            let mut document: serde_json::Value = serde_json::from_slice(
                &crate::timed_world::document(&["x"], &[("a", &[]), ("b", &["phase"])]),
            )
            .unwrap();
            document["types"][1]["operations"][1]["params"] =
                serde_json::json!([crate::timed_world::boolean_parameter("b", "hit")]);
            let body = format!("{}\
                pre A using v on M::Call::a {{ self.x >= 0 ms }}\n\
                post ASame using v on M::Call::a {{ true }}\n\
                pre B using v on M::Call::b {{ self.x >= 0 ms }}\n\
                post BPost using v on M::Call::b {{ if hit then self.phase = 1 else self.phase = 2 }}\n\
                time invariant First when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
                time invariant Second when {{ self.phase = 2 }} {{ self.x <= 0 ms }}\n\
                delay M::Call::a ~ discrete {{ 2 ms: 1, 3 ms: 1 }};\n\
                random M::Call::b(hit) ~ {{ true: 1, false: 1 }};\n\
                probabilistic Law using inf on M under every scheduler on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n", crate::timed_world::DENSE);
            let world = crate::timed_world::world(
                &serde_json::to_vec(&document).unwrap(),
                crate::timed_hand_models::PROFILES,
                &body,
            );
            let system = world.system();
            let claim = &world.package.graph().probabilistic_model().claims()[0];
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
                storage: &mut storage,
            };
            let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let actual = budget.initial_states(&timed).unwrap().remove(0);
            let ready = Frame::initial(&timed, &actual, &grid.caps, &mut budget).unwrap();
            let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
            let templates = physical_templates(&ready, &timed, &mut budget).unwrap();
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
            let mut rows = vec![
                crate::FreeDelayActionRow {
                    given: vec![(a.clone(), 2 * grid.scale)],
                    free: vec![(b.clone(), crate::FreeDelay::Tick(0))],
                },
                crate::FreeDelayActionRow {
                    given: vec![(a.clone(), 3 * grid.scale)],
                    free: vec![(b.clone(), crate::FreeDelay::Tick(0))],
                },
            ];
            match offered {
                "honest" => {}
                "illegal_unobserved" => {
                    rows[1].free[0].1 = crate::FreeDelay::Tick(grid.scale);
                    let half = timed.delay(&actual, &fraction(1, 1)).unwrap().unwrap();
                    let native = templates
                        .iter()
                        .find(|choice| choice.schedule == b)
                        .unwrap();
                    let mut feasible = native
                        .draws
                        .iter()
                        .map(|draw| {
                            assert!(!draw.probability.is_zero());
                            super::super::qualify_physical_draw(
                                &half,
                                draw,
                                &timed,
                                &mut budget,
                                |_, _| Ok(()),
                            )
                            .unwrap()
                        })
                        .collect::<Vec<_>>();
                    feasible.sort();
                    assert_eq!(feasible, vec![false, true], "one real positive B draw has a post at the forged fixed proposal1; the other positive B draw has none");
                }
                "missing" => {
                    rows.pop();
                }
                "repeated" => {
                    rows[1] = rows[0].clone();
                }
                "extra" => {
                    rows.push(crate::FreeDelayActionRow {
                        given: vec![(a.clone(), 4 * grid.scale)],
                        free: vec![(b.clone(), crate::FreeDelay::Tick(0))],
                    });
                }
                "wrong_free" => {
                    rows[1].free[0].0 = a;
                }
                "given_only" => {
                    for row in &mut rows {
                        row.free.clear();
                    }
                }
                _ => unreachable!(),
            }
            assert_eq!(admit_policy_at_point(&ready, &actual, &rows, &claim.scheduler, &source, &mut budget).unwrap(), offered == "honest",
                "every positive original Given row and its same pre-draw assignment must be legal: {offered}");
        }
    }

    #[trace(
        "FR-202-AC-8",
        "FR-204-AC-9",
        "FR-204-AC-11",
        "FR-196-AC-31",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn supplied_policy_classes_use_native_cap_chain_and_joint_dense_ranks_at_actual_ready() {
        for forged in [false, true] {
            let document =
                crate::timed_world::document(&["x"], &[("a", &[]), ("b", &[]), ("c", &[])]);
            let body = format!(
                "{}\
                pre A using v on M::Call::a {{ self.x < 2 ms }}\n\
                post ASame using v on M::Call::a {{ true }}\n\
                pre B using v on M::Call::b {{ self.x >= 0 ms }}\n\
                post BSame using v on M::Call::b {{ true }}\n\
                pre C using v on M::Call::c {{ self.x >= 0 ms }}\n\
                post CSame using v on M::Call::c {{ true }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1, 9 ms: 3 }};\n\
                probabilistic Law using inf on M under every scheduler on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE
            );
            let world =
                crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
            let system = world.system();
            let claim = &world.package.graph().probabilistic_model().claims()[0];
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
                storage: &mut storage,
            };
            let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let initial = budget.initial_states(&timed).unwrap().remove(0);
            let actual = timed.delay(&initial, &fraction(1, 4)).unwrap().unwrap();
            let ready =
                Frame::at_point(&timed, &actual, &grid.caps, grid.scale, &mut budget).unwrap();
            let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
            let racers =
                given::conditioned_racers_at_point(&ready, &actual, &source, &mut budget).unwrap();
            assert_eq!(racers.len(), 1);
            assert_eq!(racers[0].support, vec![(grid.scale, fraction(1, 1))]);
            let given = vec![(racers[0].schedule.clone(), grid.scale)];
            let inventory =
                eligible_racers_at_point(&ready, &actual, &given, &source, &mut budget).unwrap();
            let (timer, chain) =
                policy_class_chain(&ready, 1, grid.scale, &source, &mut budget).unwrap();
            let raw_timer =
                crate::probability_certificate::document::timed::run::class_timer_cap_with(
                    &system,
                    &ready.state,
                    grid.scale,
                    &mut (),
                    |_, state| {
                        system
                            .actions_with_cancel(state, &cancel)
                            .map_err(|_| Error::Unsupported)?
                            .map_err(|_| Error::Unsupported)
                    },
                    |_, declaring, name, expected| {
                        Ok(system.operation_text(declaring.clone(), name) == Some(expected))
                    },
                    |_, value, base| {
                        crate::probability_certificate::document::timed::time_units(value, base)
                            .ok_or(Error::Unsupported)
                    },
                    |_, _| Ok(()),
                )
                .unwrap();
            assert_eq!(
                raw_timer, timer,
                "paid cap query preserves the original native action/support traversal"
            );
            assert_eq!(
                timer,
                9 * grid.scale,
                "the unconditioned excluded support still fixes the native race cap"
            );
            assert_eq!(chain[0].caps().last().copied(), Some(timer + 1));
            assert_eq!(chain[0].race_integer(), Some(0));
            assert!(!chain[1].instant());
            assert!(chain
                .iter()
                .any(|region| region.race_integer() == Some(grid.scale)));
            let mut free = inventory
                .iter()
                .filter(|choice| choice.schedule != racers[0].schedule)
                .map(|choice| {
                    (
                        choice.schedule.clone(),
                        crate::FreeDelay::Class(crate::ClassDelta { steps: 1, rank: 0 }),
                    )
                })
                .collect::<Vec<_>>();
            assert_eq!(free.len(), 2);
            free[1].1 = crate::FreeDelay::Class(crate::ClassDelta {
                steps: 1,
                rank: if forged { 2 } else { 1 },
            });
            let row = crate::FreeDelayActionRow { given, free };
            let mut instant = row.clone();
            for (_, delay) in &mut instant.free {
                *delay = crate::FreeDelay::Class(crate::ClassDelta { steps: 0, rank: 0 });
            }
            assert!(policy_classes_valid(&instant, &chain, &mut budget).unwrap());
            instant.free[1].1 = crate::FreeDelay::Class(crate::ClassDelta { steps: 0, rank: 1 });
            assert!(
                !policy_classes_valid(&instant, &chain, &mut budget).unwrap(),
                "an instant admits rank0 only, unlike the native open-class dense orders"
            );
            assert_eq!(
                policy_classes_valid(&row, &chain, &mut budget).unwrap(),
                !forged
            );
            let (cells, ages, _) = complete_cells_at_ready(
                &ready,
                &actual,
                &row.given,
                &inventory,
                &source,
                &mut budget,
            )
            .unwrap();
            let mut cell = cells.into_iter().next().unwrap();
            let due = restrict_policy_row(
                &mut cell,
                &ages,
                &inventory,
                &row,
                &ready,
                &source,
                &mut budget,
            )
            .unwrap();
            if forged {
                assert!(due.is_empty());
            } else {
                assert_eq!(due, vec![row.free[0].0.clone()]);
                assert!(cell
                    .contains_ready_fire(actual.clocks(), &fraction(1, 4), grid.scale, &mut budget)
                    .unwrap());
                let left = inventory
                    .iter()
                    .position(|choice| choice.schedule == row.free[0].0)
                    .unwrap();
                let right = inventory
                    .iter()
                    .position(|choice| choice.schedule == row.free[1].0)
                    .unwrap();
                assert!(!cell.proposal_order(left, right, std::cmp::Ordering::Equal, &mut budget).unwrap(), "dense ranks0/1 impose a strict joint proposal order, never independent intervals");
            }
        }
    }

    #[trace("FR-204-AC-45", "FR-204-AC-9", "FR-204-AC-11", "FR-202-AC-8")]
    #[test]
    fn native_policy_race_initializer_keeps_raw_parity_original_prefix_and_first_stop() {
        let cancel = crate::Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 29;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = super::super::CheckerRegion::from_places(
            &[3],
            &[ClockPlace::Open {
                integer: 0,
                class: 1,
            }],
        )
        .unwrap();
        let append = |budget: &mut Budget<'_>| {
            let mut admission = crate::ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            source
                .with_race_clock_with_budget(10, &mut admission, budget.cancel)
                .map_err(|error| admission.refusal(error))
        };
        let prefix = *budget.storage;
        assert_eq!(append(&mut budget).unwrap(), source.with_race_clock(10));
        let bytes = *budget.storage - prefix;
        assert!(bytes > 0);
        budget.limits.storage_bytes = *budget.storage + bytes - 1;
        assert!(matches!(
            append(&mut budget),
            Err(Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        let spent = *budget.storage;
        assert!(spent >= prefix);
        budget.limits.storage_bytes = spent + bytes;
        assert_eq!(append(&mut budget).unwrap(), source.with_race_clock(10));
        assert_eq!(*budget.storage, spent + bytes);
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            append(&mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            append(&mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }
    #[trace(
        "FR-202-AC-8",
        "FR-196-AC-28",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn supplied_policy_covers_complete_native_nonrandom_schedule_identities() {
        for duplicate in [false, true] {
            let mut document: serde_json::Value = serde_json::from_slice(
                &crate::timed_world::document(&["x"], &[("a", &[]), ("b", &["late"])]),
            )
            .unwrap();
            document["types"][1]["operations"][1]["params"] =
                serde_json::json!([crate::timed_world::boolean_parameter("b", "which")]);
            let body = format!(
                "{}\
                pre A using v on M::Call::a {{ self.x >= 0 ms }}\n\
                post ASame using v on M::Call::a {{ true }}\n\
                pre B using v on M::Call::b {{ true }}\n\
                post BSame using v on M::Call::b {{ self.late = which }}\n\
                delay M::Call::a ~ discrete {{ 2 ms: 1 }};\n\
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
            let claim = &world.package.graph().probabilistic_model().claims()[0];
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
                storage: &mut storage,
            };
            let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let actual = budget.initial_states(&timed).unwrap().remove(0);
            let ready = Frame::initial(&timed, &actual, &grid.caps, &mut budget).unwrap();
            let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
            let templates = physical_templates(&ready, &timed, &mut budget).unwrap();
            let a = templates
                .iter()
                .find(|choice| choice.identity.operation.contains("Call/a"))
                .unwrap()
                .schedule
                .clone();
            let free = templates
                .iter()
                .filter(|choice| choice.identity.operation.contains("Call/b"))
                .collect::<Vec<_>>();
            assert_eq!(free.len(), 2);
            assert_ne!(free[0].schedule, free[1].schedule);
            assert_eq!(free[0].identity.operation, free[1].identity.operation);
            let mut row = crate::FreeDelayActionRow {
                given: vec![(a, 2 * grid.scale)],
                free: vec![
                    (free[0].schedule.clone(), crate::FreeDelay::Tick(0)),
                    (free[1].schedule.clone(), crate::FreeDelay::Tick(grid.scale)),
                ],
            };
            if duplicate {
                row.free[1].0 = row.free[0].0.clone();
            }
            assert_eq!(
                admit_policy_at_point(
                    &ready,
                    &actual,
                    std::slice::from_ref(&row),
                    &claim.scheduler,
                    &source,
                    &mut budget
                )
                .unwrap(),
                !duplicate,
                "coverage uses full native nonrandom Schedule bytes, never operation-only identity"
            );
            if !duplicate {
                let spent = *budget.storage;
                budget.limits.storage_bytes = spent;
                assert!(
                    matches!(
                        admit_policy_at_point(
                            &ready,
                            &actual,
                            std::slice::from_ref(&row),
                            &claim.scheduler,
                            &source,
                            &mut budget
                        ),
                        Err(Error::Limit {
                            limit: crate::ProbabilityDocumentLimit::StorageBytes,
                            ..
                        })
                    ),
                    "quota refusal propagates rather than becoming an invalid-row boolean"
                );
                cancel.cancel(filament_exact::CancelCause::Deadline);
                assert!(matches!(
                    admit_policy_at_point(
                        &ready,
                        &actual,
                        std::slice::from_ref(&row),
                        &claim.scheduler,
                        &source,
                        &mut budget
                    ),
                    Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
                ));
                assert_eq!(*budget.storage, spent);
            }
        }
    }

    #[trace(
        "FR-202-AC-8",
        "FR-204-AC-9",
        "FR-204-AC-11",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn supplied_class_policy_entry_proves_joint_native_row_at_fractional_ready() {
        let document = crate::timed_world::document(&["x"], &[("a", &[]), ("b", &[]), ("c", &[])]);
        let body = format!(
            "{}\
            pre A using v on M::Call::a {{ self.x < 2 ms }}\n\
            post ASame using v on M::Call::a {{ true }}\n\
            pre B using v on M::Call::b {{ self.x >= 0 ms }}\n\
            post BSame using v on M::Call::b {{ true }}\n\
            pre C using v on M::Call::c {{ self.x >= 0 ms }}\n\
            post CSame using v on M::Call::c {{ true }}\n\
            delay M::Call::a ~ discrete {{ 1 ms: 1, 9 ms: 3 }};\n\
            probabilistic Law using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let actual = timed.delay(&initial, &fraction(1, 4)).unwrap().unwrap();
        let ready = Frame::at_point(&timed, &actual, &grid.caps, grid.scale, &mut budget).unwrap();
        let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
        let templates = physical_templates(&ready, &timed, &mut budget).unwrap();
        let a = templates
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/a"))
            .unwrap()
            .schedule
            .clone();
        let free = templates
            .iter()
            .filter(|choice| !choice.identity.operation.contains("Call/a"))
            .map(|choice| {
                (
                    choice.schedule.clone(),
                    crate::FreeDelay::Class(crate::ClassDelta { steps: 20, rank: 0 }),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(free.len(), 2);

        let row = crate::FreeDelayActionRow {
            given: vec![(a, grid.scale)],
            free,
        };
        // In this native quarter-Ready chain, step20 is the race's integer8
        // boundary. It exists only when the excluded raw support9 is retained
        // in the timer cap; both free proposals lose to the genuine Given1.
        assert!(admit_policy_at_point(
            &ready,
            &actual,
            &[row],
            &claim.scheduler,
            &source,
            &mut budget
        )
        .unwrap());
        assert_eq!(actual.clocks().get(0), Some(&fraction(1, 4)));
        assert_eq!(
            ready.corner,
            vec![0],
            "the policy proof never replaces the actual source by this closure point"
        );
    }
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
    budget: &mut Budget<'_>,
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
                    alternatives: Vec::new(),
                    given_probability: Rational::from_integer(filament_exact::Integer::from(1_u64)),
                    actual_ready: None,
                    given: Vec::new(),
                    inventory: Vec::new(),
                    remaining: Vec::new(),
                    elapsed: None,
                    current_ages: Vec::new(),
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
                filament_exact::Rational::from_integer(filament_exact::Integer::from(0_u64)),
                None,
                false,
            ),
            budget,
        )?;
    }
    Ok(())
}
