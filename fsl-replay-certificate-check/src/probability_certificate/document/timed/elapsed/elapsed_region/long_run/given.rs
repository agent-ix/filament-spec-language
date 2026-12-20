// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original finite Given laws before free completion or any physical wait.

use super::{
    enabled_physical_identities, physical_choices, physical_template_identities, timed_stop_error,
    unavailable, Budget, Error, Frame,
};
use crate::{ClockPlace, Schedule};
use filament_exact::Rational;
use fsl_eval::simulation::model::{GuardedStep, ScheduledIdentity, TimedState, TimedSystem};
use ix_trace_rs::implements;

type QualifiedChoices<Post, ScheduleMetadata, Identity, Probability, Pending> = (
    Vec<PhysicalChoice<Post, ScheduleMetadata, Identity, Probability, Pending>>,
    Vec<Schedule>,
);

pub(super) struct Racer {
    pub(super) schedule: Schedule,
    pub(super) support: Vec<(u64, Rational)>,
}

/// Exact integer delay on the independently reconstructed full source LCD.
/// Geometry remains owned by CheckerRegion; no rounded valuation is read as
/// source enabledness. This is also used for original window conditioning.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn after_integral_delay(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    ticks: u64,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_, '_>,
) -> Result<Option<Frame>, Error> {
    let delay = super::fraction(ticks, scale, budget.meter)?;
    let point = frame.physical(timed, scale, budget)?;
    budget.work(1)?;
    if timed
        .delay(&point, &delay, &mut budget.meter.ctx_mut())
        .map_err(|stop| timed_stop_error(budget.meter, stop))?
        .is_none()
    {
        return Ok(None);
    }
    let mut live_caps = frame
        .live_slots
        .iter()
        .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(bound) = frame.commit {
        live_caps.push(bound.checked_add(1).ok_or_else(unavailable)?);
    }
    budget.retain(live_caps.len().saturating_mul(192))?;
    let values = frame
        .region
        .representative(scale, budget.meter)?
        .ok_or_else(unavailable)?;
    let mut after = Vec::with_capacity(values.len());
    for value in values {
        budget.work(1)?;
        let value = crate::probability_certificate::document::arithmetic(
            filament_exact::RationalArithmetic::Add(&value, &delay),
            budget.meter,
            budget.cancel,
        )?;
        crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
        after.push(value);
    }
    let region = super::CheckerRegion::from_valuation(&after, &live_caps, scale, budget.meter)?
        .ok_or_else(unavailable)?;
    if frame.corner.len() != live_caps.len() {
        return Err(unavailable());
    }
    let corner = frame
        .corner
        .iter()
        .zip(&live_caps)
        .map(|(coordinate, cap)| {
            coordinate
                .checked_add(ticks)
                .map(|value| value.min(cap - 1))
                .ok_or_else(unavailable)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !region.closure_vertices().contains(&corner) {
        return Err(unavailable());
    }
    let after = Frame {
        state: frame.state.clone(),
        live_slots: frame.live_slots.clone(),
        region,
        corner,
        commit: frame.commit,
    };
    if !after.lawful_region(timed, scale, budget)? {
        return Err(unavailable());
    }
    Ok(Some(after))
}

/// Each original scheduled identity is conditioned on its OWN complete
/// no-operation window, retaining every positive support point. Current
/// argument draws/posts are reconstructed at the delayed actual region;
/// they are not sampled during this public Given draw.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn conditioned_racers(
    ready: &Frame,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Racer>, Error> {
    conditioned_racers_with(ready, timed, scale, caps, None, budget)
}

/// Condition on the entire original window at the actual Ready, before any
/// other racer fires. A support point is not conditioned on the observed hop.
#[implements(
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
#[cfg(test)]
pub(super) fn conditioned_racers_at_point(
    ready: &Frame,
    actual: &TimedState,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Racer>, Error> {
    super::plans::authenticate_ready(ready, actual, source, budget)?;
    conditioned_racers_with(
        ready,
        source.timed,
        source.scale,
        source.caps,
        Some(actual),
        budget,
    )
}

#[implements(
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
fn conditioned_racers_with(
    ready: &Frame,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    caps: &[u64],
    actual: Option<&TimedState>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Racer>, Error> {
    if ready.commit.is_some() {
        return Err(unavailable());
    }
    if timed.system().input().probabilistic.delays().is_empty() {
        return Ok(Vec::new());
    }
    let full_templates = match actual {
        Some(_) => Some(super::physical_templates(ready, timed, budget)?),
        None => None,
    };
    let templates = match &full_templates {
        Some(templates) => {
            let mut identities = budget.vector(templates.len())?;
            for template in templates {
                identities.push((
                    super::SourceAction::fork_schedule(&template.schedule, budget)?,
                    String::from_utf8(budget.copy_slice(template.identity.operation.as_bytes())?)
                        .map_err(|_| unavailable())?,
                ));
            }
            identities
        }
        None => physical_template_identities(ready, timed, budget)?,
    };
    let mut racers = Vec::new();
    for (schedule, operation_name) in templates {
        budget.work(1)?;
        let Some(declaration) =
            timed
                .system()
                .input()
                .probabilistic
                .delays()
                .iter()
                .find(|declaration| {
                    let operation = declaration.operation();
                    timed
                        .system()
                        .operation_text(operation.declaring().clone(), operation.name())
                        == Some(operation_name.as_str())
                })
        else {
            continue;
        };
        let filament_checked::model::probabilistic::DelayDistribution::Discrete(support) =
            declaration.distribution()
        else {
            return Err(unavailable());
        };
        let mut eligible = Vec::new();
        let mut mass = budget.meter.integer(0)?;
        for (delay, probability) in support {
            budget.work(1)?;
            crate::probability_certificate::document::check_scalar(probability, budget.limits)?;
            if budget.meter.lt(probability, &budget.meter.integer(0)?)? {
                return Err(unavailable());
            }
            if probability.is_zero() {
                continue;
            }
            let ticks = budget
                .ticks(delay, scale)?
                .to_u64()
                .ok_or_else(unavailable)?;
            if let Some(actual) = actual {
                let template = full_templates
                    .as_ref()
                    .and_then(|templates| {
                        templates
                            .iter()
                            .find(|template| template.schedule == schedule)
                    })
                    .ok_or_else(unavailable)?;
                let live_caps = ready
                    .live_slots
                    .iter()
                    .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
                    .collect::<Result<Vec<_>, _>>()?;
                let (mut cell, ages) = LawCell::new_for_actual_ready(
                    &ready.region,
                    &ready.live_slots,
                    &live_caps,
                    caps.len(),
                    1,
                    budget,
                )?;
                cell.given(0, ticks, budget)?;
                let source = super::SourceContext::new(timed, caps, scale);
                let windows =
                    super::plans::windows(&cell, &ages, 0, template, ready, &source, budget)?;
                let mut legal = false;
                for window in windows {
                    if window.contains_ready(actual.clocks(), scale, budget)? {
                        legal = true;
                        break;
                    }
                }
                if !legal {
                    continue;
                }
            } else {
                let Some(frame) = after_integral_delay(ready, timed, ticks, scale, caps, budget)?
                else {
                    continue;
                };
                if !enabled_physical_identities(&frame, timed, scale, budget)?
                    .iter()
                    .any(|(candidate, _)| candidate == &schedule)
                {
                    continue;
                }
            }
            budget.retain(std::mem::size_of::<(u64, Rational)>())?;
            mass = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Add(&mass, probability),
                budget.meter,
                budget.cancel,
            )?;
            crate::probability_certificate::document::check_scalar(&mass, budget.limits)?;
            eligible.push((ticks, probability));
        }
        if eligible.is_empty() {
            continue;
        }
        eligible.sort_by_key(|(ticks, _)| *ticks);
        let mut normalized: Vec<(u64, Rational)> = Vec::new();
        for (ticks, probability) in eligible {
            let probability = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Divide(probability, &mass),
                budget.meter,
                budget.cancel,
            )?;
            crate::probability_certificate::document::check_scalar(&probability, budget.limits)?;
            if let Some((last_tick, last_probability)) = normalized.last_mut() {
                if *last_tick == ticks {
                    *last_probability = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Add(last_probability, &probability),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(
                        last_probability,
                        budget.limits,
                    )?;
                    continue;
                }
            }
            budget.retain(std::mem::size_of::<(u64, Rational)>())?;
            normalized.push((ticks, probability));
        }
        budget.retain(std::mem::size_of::<Racer>().saturating_add(schedule.as_bytes().len()))?;
        racers.push(Racer {
            schedule,
            support: normalized,
        });
    }
    racers.sort_by(|left, right| left.schedule.cmp(&right.schedule));
    if racers
        .windows(2)
        .any(|pair| pair[0].schedule == pair[1].schedule)
    {
        return Err(unavailable());
    }
    Ok(racers)
}

/// Enumerate the entire current public vector, with the product of the
/// original conditioned masses. Empty G is retained for all-free completion;
/// no probability is introduced across any distinct free assignments.
#[implements(
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
pub(super) fn public_vectors(
    racers: &[Racer],
    budget: &mut Budget<'_, '_>,
    mut emit: impl FnMut(Vec<(Schedule, u64)>, Rational, &mut Budget<'_, '_>) -> Result<(), Error>,
) -> Result<(), Error> {
    if racers.iter().any(|racer| racer.support.is_empty()) {
        return Err(unavailable());
    }
    budget.retain(racers.len().saturating_mul(std::mem::size_of::<&Racer>()))?;
    let mut racers = racers.iter().collect::<Vec<_>>();
    racers.sort_by(|left, right| left.schedule.cmp(&right.schedule));
    if racers
        .windows(2)
        .any(|pair| pair[0].schedule == pair[1].schedule)
    {
        return Err(unavailable());
    }
    budget.retain(racers.len().saturating_mul(std::mem::size_of::<usize>()))?;
    let mut at = vec![0_usize; racers.len()];
    loop {
        budget.work(1)?;
        budget.retain(
            racers
                .len()
                .saturating_mul(std::mem::size_of::<(Schedule, u64)>()),
        )?;
        let mut vector = Vec::with_capacity(racers.len());
        let mut probability = budget.meter.integer(1)?;
        for (racer, selected) in racers.iter().zip(&at) {
            budget.work(1)?;
            let (ticks, weight) = racer.support.get(*selected).ok_or_else(unavailable)?;
            budget.retain(racer.schedule.as_bytes().len())?;
            vector.push((racer.schedule.clone(), *ticks));
            probability = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Multiply(&probability, weight),
                budget.meter,
                budget.cancel,
            )?;
            crate::probability_certificate::document::check_scalar(&probability, budget.limits)?;
        }
        emit(vector, probability, budget)?;
        let mut cursor = at.len();
        loop {
            if cursor == 0 {
                return Ok(());
            }
            cursor -= 1;
            at[cursor] += 1;
            if at[cursor] < racers[cursor].support.len() {
                break;
            }
            at[cursor] = 0;
        }
    }
}

use super::{
    DigitalTail, GeneralLongRunControl, Payload, PhysicalChoice, SourceAction, SourceGraph,
    SourceNode,
};
use crate::{ProbabilityProductKey, ProductAction};

/// One automatic draw row, named by the native owner's first canonical
/// Given representative. The row is not a fired operation or observation.
#[implements(
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
pub(super) fn draw_public(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    let super::SourceContext {
        timed, caps, scale, ..
    } = *source;
    let racers = conditioned_racers(&current.frame, timed, scale, caps, budget)?;
    let Some(first) = racers.first() else {
        return Ok(false);
    };
    let representative = first.schedule.clone();
    let mut successors = Vec::new();
    public_vectors(&racers, budget, |vector, probability, budget| {
        let count = graph
            .edges
            .checked_add(successors.len())
            .and_then(|count| count.checked_add(1))
            .ok_or(Error::KeySizeOverflow)?;
        if count > budget.limits.edges {
            return Err(crate::probability_certificate::document::exceeded(
                crate::probability_certificate::document::ProbabilityDocumentLimit::Edges,
                u64::try_from(budget.limits.edges).unwrap_or(u64::MAX),
                u64::try_from(count).unwrap_or(u64::MAX),
            ));
        }
        let target = graph.admit(
            source,
            SourceNode {
                frame: current.frame.fork(timed, budget)?,
                control: GeneralLongRunControl::Given {
                    held: current.control.held(),
                    ready: key.clone(),
                    given: vector,
                },
                binding: current.binding.clone(),
                activation: current.activation.clone(),
                pending: None,
                tail: DigitalTail::Running,
                payload: Payload::None,
                actions: Vec::new(),
            },
            budget,
        )?;
        budget.retain(
            target
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, Rational)>()),
        )?;
        successors.push((target, probability));
        Ok(())
    })?;
    successors.sort_by(|left, right| left.0.cmp(&right.0));
    graph.action(
        key,
        SourceAction {
            choice: ProductAction::Identity(representative),
            successors,
            elapsed: budget.meter.integer(0)?,
            taken: None,
            observed: false,
        },
        budget,
    )?;
    Ok(true)
}

/// Reconstruct every complete plan after the public Given vector. Each
/// alternative fixes its entire original law before any physical wait.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn commit_fixed_race(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    _original: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let super::SourceContext { timed, caps, .. } = *source;
    let GeneralLongRunControl::Given { held, ready, given } = &current.control else {
        return Err(unavailable());
    };
    let bound = given
        .iter()
        .map(|(_, delay)| *delay)
        .min()
        .ok_or_else(unavailable)?;
    let waiting = current.frame.begin_plan(timed, caps, bound, budget)?;
    for plan in super::plans::enumerate(&current.frame, given, source, budget)? {
        let fire = graph.admit(
            source,
            SourceNode {
                frame: plan.frame,
                control: GeneralLongRunControl::Fire {
                    held: *held,
                    ready: ready.clone(),
                    given: given.clone(),
                    tie: plan.tie,
                },
                binding: current.binding.clone(),
                activation: current.activation.clone(),
                pending: None,
                tail: DigitalTail::Running,
                payload: Payload::Fire(plan.choices),
                actions: Vec::new(),
            },
            budget,
        )?;
        if !graph.law_cells.contains_key(&fire) {
            budget.retain(
                fire.as_bytes()
                    .len()
                    .saturating_add(std::mem::size_of::<LawCell>() + 128),
            )?;
            graph.law_cells.insert(fire.clone(), plan.cell);
        }
        let wait = graph.admit(
            source,
            SourceNode {
                frame: waiting.clone(),
                control: GeneralLongRunControl::Wait {
                    held: *held,
                    fire: fire.clone(),
                },
                binding: current.binding.clone(),
                activation: current.activation.clone(),
                pending: None,
                tail: DigitalTail::Running,
                payload: Payload::None,
                actions: Vec::new(),
            },
            budget,
        )?;
        graph.action(
            key,
            super::SourceAction::deterministic(
                ProductAction::PostState(fire),
                wait,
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

/// A fixed current Given plan cannot idle, redraw or initiate another race.
/// Virtual transitions carry its immutable original Fire reference.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn wait(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let super::SourceContext { timed, scale, .. } = *source;
    let GeneralLongRunControl::Wait { fire, .. } = &current.control else {
        return Err(unavailable());
    };
    let target = graph.nodes.get(fire).ok_or_else(unavailable)?;
    if super::discrete_key(timed, &current.frame.state, budget)?
        != super::discrete_key(timed, &target.frame.state, budget)?
        || current.binding != target.binding
        || current.activation != target.activation
        || current.control.held() != target.control.held()
    {
        return Err(unavailable());
    }
    if current.frame.region == target.frame.region && current.frame.corner == target.frame.corner {
        return graph.action(
            key,
            super::SourceAction::deterministic(
                ProductAction::PostState(fire.clone()),
                fire.clone(),
                budget.meter.integer(0)?,
                None,
                false,
                budget.meter,
            )?,
            budget,
        );
    }
    let (frame, elapsed) = current
        .frame
        .wait_successor(timed, scale, budget)?
        .ok_or_else(unavailable)?;
    let bound = frame.commit.ok_or_else(unavailable)?;
    if frame.region.places().last() == Some(&ClockPlace::Saturated)
        || frame.corner.last().is_none_or(|elapsed| *elapsed > bound)
    {
        return Err(unavailable());
    }
    let next = graph.admit(
        source,
        SourceNode {
            frame,
            control: current.control.clone(),
            binding: current.binding.clone(),
            activation: current.activation.clone(),
            pending: None,
            tail: DigitalTail::Running,
            payload: Payload::None,
            actions: Vec::new(),
        },
        budget,
    )?;
    let choice = if elapsed.is_zero() {
        ProductAction::PostState(next.clone())
    } else {
        ProductAction::UnitDelay
    };
    graph.action(
        key,
        super::SourceAction::deterministic(choice, next, elapsed, None, false, budget.meter)?,
        budget,
    )
}

/// Every original due identity offers its current random draw law. The
/// scheduler selects an identity before that draw, then a physical post
/// after it. Remaining due identities always reference the ORIGINAL Fire.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn dispatch(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    choices: Vec<PhysicalChoice>,
    original: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    if let filament_checked::model::probabilistic::ProbScheduler::Workload(workload) =
        &original.scheduler()
    {
        return super::workload::dispatch(graph, key, current, choices, workload, source, budget);
    }
    for choice in choices {
        let action = operation_row(graph, key, current, choice, source, budget)?;
        graph.action(key, action, budget)?;
    }
    Ok(())
}

/// Shared current-draw/Operation staging, before either Every selection or
/// the workload's automatic mixture is attached at the physical pre-position.
#[implements(
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
pub(super) fn operation_row(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    choice: PhysicalChoice,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<SourceAction, Error> {
    let (fire, remaining) = match &current.control {
        GeneralLongRunControl::Fire { tie, .. } => (key, tie.as_slice()),
        GeneralLongRunControl::Tied {
            fire, remaining, ..
        } => (fire, remaining.as_slice()),
        _ => return Err(unavailable()),
    };

    let super::SourceContext { timed, .. } = *source;
    if remaining.binary_search(&choice.schedule).is_err() {
        return Err(unavailable());
    }
    budget.work(remaining.len())?;
    budget.retain(
        remaining
            .iter()
            .filter(|schedule| *schedule != &choice.schedule)
            .map(|schedule| {
                schedule
                    .as_bytes()
                    .len()
                    .saturating_add(std::mem::size_of::<Schedule>())
            })
            .sum(),
    )?;
    let count = remaining.len().checked_sub(1).ok_or_else(unavailable)?;
    let mut rest = Vec::new();
    rest.try_reserve_exact(count).map_err(|_| {
        Error::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested: count.saturating_mul(std::mem::size_of::<Schedule>()),
        })
    })?;
    rest.extend(
        remaining
            .iter()
            .filter(|schedule| *schedule != &choice.schedule)
            .cloned(),
    );
    if !rest.is_empty() {
        budget.retain(fire.as_bytes().len())?;
    }
    let continuation = (!rest.is_empty()).then(|| (fire.clone(), rest));
    let mut successors = Vec::new();
    for draw in choice.draws {
        budget.work(1)?;
        let target = graph.admit(
            source,
            SourceNode {
                frame: current.frame.fork(timed, budget)?,
                control: GeneralLongRunControl::Operation {
                    held: current.control.held(),
                    physical_pre: key.clone(),
                    identity: Box::new(choice.schedule.clone()),
                },
                binding: current.binding.clone(),
                activation: current.activation.clone(),
                pending: Some(draw.pending),
                tail: DigitalTail::Running,
                payload: Payload::Operation {
                    continuation: continuation.clone(),
                    posts: draw.posts,
                },
                actions: Vec::new(),
            },
            budget,
        )?;
        budget.retain(
            target
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, Rational)>()),
        )?;
        successors.push((target, draw.probability));
    }
    successors.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(SourceAction {
        choice: ProductAction::Identity(choice.schedule),
        successors,
        elapsed: budget.meter.integer(0)?,
        taken: None,
        observed: false,
    })
}

#[implements(
    "FR-921-AC-33",
    "FR-196-AC-28",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
pub(super) fn tied(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let super::SourceContext { timed, caps, .. } = *source;
    let GeneralLongRunControl::Tied {
        fire, remaining, ..
    } = &current.control
    else {
        return Err(unavailable());
    };
    let original = graph.nodes.get(fire).ok_or_else(unavailable)?;
    let GeneralLongRunControl::Fire { tie, .. } = &original.control else {
        return Err(unavailable());
    };
    let workload = matches!(
        claim.scheduler(),
        filament_checked::model::probabilistic::ProbScheduler::Workload(_)
    );
    let (choices, disabled) = remaining_choices(
        &current.frame,
        None,
        tie,
        remaining,
        workload,
        source,
        budget,
    )?;
    if workload && !choices.is_empty() {
        return dispatch(graph, key, current, choices, claim, source, budget);
    }
    // A prior actual post may disable an original due identity. Retain the
    // original Tied state first, then consume each disabled identity through
    // neutral bookkeeping, without another actual position or P reading.
    for schedule in &disabled {
        budget.work(remaining.len())?;
        budget.retain(
            remaining
                .iter()
                .map(|identity| {
                    std::mem::size_of::<Schedule>().saturating_add(identity.as_bytes().len())
                })
                .sum::<usize>(),
        )?;
        let rest = remaining
            .iter()
            .filter(|identity| *identity != schedule)
            .cloned()
            .collect::<Vec<_>>();
        let (frame, control) = if rest.is_empty() {
            (
                current.frame.remove_commit(timed, caps, budget)?,
                GeneralLongRunControl::Ready {
                    held: current.control.held(),
                },
            )
        } else {
            (
                current.frame.fork(timed, budget)?,
                GeneralLongRunControl::Tied {
                    held: current.control.held(),
                    fire: fire.clone(),
                    remaining: rest,
                },
            )
        };
        let target = graph.admit(
            source,
            SourceNode {
                frame,
                control,
                binding: current.binding.clone(),
                activation: current.activation.clone(),
                pending: None,
                tail: DigitalTail::Running,
                payload: Payload::None,
                actions: Vec::new(),
            },
            budget,
        )?;
        graph.action(
            key,
            super::SourceAction::deterministic(
                ProductAction::PostState(target.clone()),
                target,
                budget.meter.integer(0)?,
                None,
                false,
                budget.meter,
            )?,
            budget,
        )?;
        if matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        ) {
            return Ok(());
        }
    }
    dispatch(graph, key, current, choices, claim, source, budget)
}

/// Original tied enabledness and neutral discharge, shared by graph and
/// physical replay. A workload retains disabled identities while any original
/// due identity is enabled, so a later post may re-enable them.
#[implements(
    "FR-196-AC-28",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
pub(super) fn remaining_choices(
    frame: &Frame,
    actual: Option<&TimedState>,
    original: &[Schedule],
    remaining: &[Schedule],
    workload: bool,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<(Vec<PhysicalChoice>, Vec<Schedule>), Error> {
    validate_remaining(original, remaining)?;
    let choices = match actual {
        None => physical_choices(frame, source.timed, source.scale, budget)?,
        Some(point) => {
            if super::discrete_key(source.timed, &frame.state, budget)?
                != super::discrete_key(source.timed, point.discrete(), budget)?
            {
                return Err(unavailable());
            }
            let templates = super::physical_templates(frame, source.timed, budget)?;
            super::potential_physical_choices_at_point(
                point,
                &templates,
                remaining,
                source.timed,
                budget,
            )?
        }
    };
    remaining_from_qualified(choices, original, remaining, workload, budget)
}

#[implements(
    "FR-196-AC-28",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
fn remaining_from_qualified<
    Post: std::borrow::Borrow<GuardedStep>,
    ScheduleMetadata: std::borrow::Borrow<Schedule>,
    Identity,
    Probability,
    Pending,
>(
    mut choices: Vec<PhysicalChoice<Post, ScheduleMetadata, Identity, Probability, Pending>>,
    original: &[Schedule],
    remaining: &[Schedule],
    workload: bool,
    budget: &mut Budget<'_, '_>,
) -> Result<QualifiedChoices<Post, ScheduleMetadata, Identity, Probability, Pending>, Error> {
    validate_remaining(original, remaining)?;
    choices.retain(|choice| remaining.binary_search(choice.schedule.borrow()).is_ok());
    let mut disabled = budget.vector(remaining.len())?;
    if !workload || choices.is_empty() {
        for schedule in remaining {
            if !choices.iter().any(|choice| {
                let offered: &Schedule = choice.schedule.borrow();
                offered == schedule
            }) {
                disabled.push(super::SourceAction::fork_schedule(schedule, budget)?);
            }
        }
    }
    Ok((choices, disabled))
}

#[implements("FR-196-AC-28", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
fn validate_remaining(original: &[Schedule], remaining: &[Schedule]) -> Result<(), Error> {
    if original.windows(2).any(|pair| pair[0] >= pair[1])
        || remaining.windows(2).any(|pair| pair[0] >= pair[1])
        || remaining
            .iter()
            .any(|schedule| original.binary_search(schedule).is_err())
    {
        return Err(unavailable());
    }
    Ok(())
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn is_given(timed: &TimedSystem<'_, '_>, operation: &str) -> bool {
    timed
        .system()
        .input()
        .probabilistic
        .delays()
        .iter()
        .any(|declaration| {
            let declared = declaration.operation();
            timed
                .system()
                .operation_text(declared.declaring().clone(), declared.name())
                == Some(operation)
        })
}

// Append to given.rs; reuses LawCell and the original independent Zone owner.
use super::law_cell::{self, LawCell};

// Append to given.rs. Entire ordered tie tree is reconstructed before closure.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn ordered_tree(
    cell: &mut LawCell,
    prefire: &Frame,
    ages: &[law_cell::Age],
    original: &[Schedule],
    initial_choices: &[super::PhysicalChoice],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    let alternatives = ordered_trees_with(
        cell.fork(budget)?,
        prefire,
        OrderedTreeObservation::Initial(initial_choices),
        ages,
        original,
        source,
        budget,
    )?;
    match alternatives.into_iter().next() {
        Some(certified) => {
            *cell = certified;
            Ok(true)
        }
        None => Ok(false),
    }
}

/// Complete an already policy-restricted original law at the actual Ready
/// fiber, leaving winner and proposals existential throughout the same stack.
#[implements(
    "FR-196-AC-31",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
#[cfg(test)]
pub(super) fn ordered_trees_at_ready(
    cell: LawCell,
    ready: &Frame,
    symbolic: (
        &TimedState,
        &[PhysicalChoice],
        &filament_checked::model::probabilistic::ProbScheduler,
    ),
    ages: &[law_cell::Age],
    due: &[Schedule],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<LawCell>, Error> {
    super::plans::authenticate_ready(ready, symbolic.0, source, budget)?;
    if due.is_empty() {
        return Err(unavailable());
    }
    validate_remaining(due, due)?;
    ordered_trees_with(
        cell,
        ready,
        OrderedTreeObservation::Ready(symbolic),
        ages,
        due,
        source,
        budget,
    )
}

type PendingTree = (
    Frame,
    Option<TimedState>,
    Vec<law_cell::Age>,
    Vec<Schedule>,
    bool,
);

type SymbolicObservation<'a> = (
    &'a TimedState,
    &'a [PhysicalChoice],
    &'a filament_checked::model::probabilistic::ProbScheduler,
);
type ObservationParts<'a> = (
    Option<&'a TimedState>,
    Option<SymbolicObservation<'a>>,
    Option<&'a [super::PhysicalChoice]>,
);

pub(super) enum OrderedTreeObservation<'a> {
    Initial(&'a [super::PhysicalChoice]),
    #[cfg(test)]
    Ready(SymbolicObservation<'a>),
    #[cfg(test)]
    Actual {
        point: &'a TimedState,
        choices: &'a [super::PhysicalChoice],
    },
}

struct SymbolicNodeInput<'a> {
    cell: LawCell,
    frame: &'a Frame,
    before: &'a [law_cell::Age],
    remaining: &'a [Schedule],
    initial: bool,
    pending: Vec<PendingTree>,
    inventory: &'a [PhysicalChoice],
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn fork_pending(
    pending: &[PendingTree],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<PendingTree>, Error> {
    let mut result = budget.vector(pending.len())?;
    for (frame, point, ages, remaining, initial) in pending {
        let point = point
            .as_ref()
            .map(|point| fork_point(point, timed, budget))
            .transpose()?;
        let mut schedules = budget.vector(remaining.len())?;
        for schedule in remaining {
            schedules.push(super::SourceAction::fork_schedule(schedule, budget)?);
        }
        result.push((
            frame.fork(timed, budget)?,
            point,
            LawCell::fork_ages(ages, budget)?,
            schedules,
            *initial,
        ));
    }
    Ok(result)
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-18")]
fn fork_point(
    point: &TimedState,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<TimedState, Error> {
    let mut clocks = budget.vector(point.clocks().values().len())?;
    for value in point.clocks().values() {
        clocks.push(budget.rational_copy(value)?);
    }
    Ok(TimedState::new(
        budget.state_copy(timed, point.discrete())?,
        fsl_eval::simulation::model::ClockValuation::new(
            clocks,
            budget.meter.bounds(),
            budget.meter.storage(),
        )
        .map_err(|stop| budget.meter.stop_error(stop))?,
    ))
}

#[implements(
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FR-204-AC-20",
    "FSpec-FR-725-AC-20",
    "FR-204-AC-45"
)]
pub(super) fn ordered_trees_with(
    cell: LawCell,
    frame: &Frame,
    observation: OrderedTreeObservation<'_>,
    before: &[law_cell::Age],
    remaining: &[Schedule],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<LawCell>, Error> {
    let (actual, symbolic, initial_choices): ObservationParts<'_> = match observation {
        OrderedTreeObservation::Initial(choices) => (None, None, Some(choices)),
        #[cfg(test)]
        OrderedTreeObservation::Ready(symbolic) => (None, Some(symbolic), None),
        #[cfg(test)]
        OrderedTreeObservation::Actual { point, choices } => (Some(point), None, Some(choices)),
    };
    let super::SourceContext {
        timed, caps, scale, ..
    } = *source;
    let finite = actual.is_some();
    let mut original = budget.vector(remaining.len())?;
    for schedule in remaining {
        original.push(super::SourceAction::fork_schedule(schedule, budget)?);
    }
    let mut pending = budget.vector(1)?;
    pending.push((
        frame.fork(timed, budget)?,
        actual
            .map(|point| fork_point(point, timed, budget))
            .transpose()?,
        LawCell::fork_ages(before, budget)?,
        original,
        true,
    ));
    let ready_projection = match symbolic {
        Some((ready, _, _)) => {
            let Some(fixed) = cell.ready_projection(ready.clocks(), None, scale, budget)? else {
                return Ok(Vec::new());
            };
            Some(fixed)
        }
        None => None,
    };
    let mut candidates = budget.vector(1)?;
    candidates.push((cell, pending));
    let mut complete = Vec::new();
    let mut symbolic_branches = Vec::new();
    while let Some((cell, mut pending)) = candidates.pop() {
        let Some((frame, actual, before, remaining, initial)) = pending.pop() else {
            if symbolic.is_some()
                && !cell.contains_ready_with_projection(
                    ready_projection.as_deref().ok_or_else(unavailable)?,
                    budget,
                )?
            {
                continue;
            }
            budget.reserve_vector(&mut complete, 1)?;
            complete.push(cell);
            continue;
        };
        budget.work(1)?;
        if let Some((_, inventory, scheduler)) = symbolic {
            if !cell.contains_ready_with_projection(
                ready_projection.as_deref().ok_or_else(unavailable)?,
                budget,
            )? {
                continue;
            }
            symbolic_node(
                SymbolicNodeInput {
                    cell,
                    frame: &frame,
                    before: &before,
                    remaining: &remaining,
                    initial,
                    pending,
                    inventory,
                },
                scheduler,
                source,
                &mut symbolic_branches,
                budget,
            )?;
            for branch in symbolic_branches.drain(..).rev() {
                if branch.0.contains_ready_with_projection(
                    ready_projection.as_deref().ok_or_else(unavailable)?,
                    budget,
                )? {
                    budget.reserve_vector(&mut candidates, 1)?;
                    candidates.push(branch);
                }
            }
            continue;
        }
        let representative;
        let point = match actual.as_ref() {
            Some(point) => point,
            None => {
                representative = frame.physical(timed, scale, budget)?;
                &representative
            }
        };
        let pre_live = budget.live_places(timed, &frame.state)?;
        let rebuilt;
        let choices = match initial.then_some(initial_choices).flatten() {
            Some(choices) => choices,
            None => {
                rebuilt = if finite {
                    let templates = super::physical_templates(&frame, timed, budget)?;
                    super::potential_physical_choices_at_point(
                        point, &templates, &remaining, timed, budget,
                    )?
                } else {
                    physical_choices(&frame, timed, scale, budget)?
                };
                &rebuilt
            }
        };
        let mut branches = budget.vector(1)?;
        branches.push((cell, pending));
        // Preserve the original sibling-first constraints and LIFO traversal.
        // All positive draws conjoin with one fixed proposal relation before
        // any of their queued post continuations are expanded.
        for choice in choices
            .iter()
            .filter(|choice| remaining.binary_search(&choice.schedule).is_ok())
        {
            let mut rest = budget.vector(remaining.len())?;
            for schedule in &remaining {
                if schedule != &choice.schedule {
                    rest.push(super::SourceAction::fork_schedule(schedule, budget)?);
                }
            }
            if rest.len() >= remaining.len() {
                return Err(unavailable());
            }
            for draw in &choice.draws {
                if draw.probability.is_zero() {
                    continue;
                }
                if draw.posts.is_empty() {
                    branches.clear();
                    break;
                }
                let mut alternatives = Vec::new();
                for post in &draw.posts {
                    if finite {
                        for (prior, pending) in &branches {
                            for part in post.parts() {
                                if !super::all_hold(part, point.clocks(), budget.meter)? {
                                    continue;
                                }
                                budget.work(1)?;
                                let mut branch = prior.fork(budget)?;
                                if !branch.constraints(None, &before, part, scale, budget)? {
                                    continue;
                                }
                                let after = law_cell::post_ages(
                                    timed, &pre_live, &before, post, scale, budget,
                                )?;
                                let invariants = budget.invariants(timed, post.post())?;
                                if !branch.constraints(None, &after, &invariants, scale, budget)? {
                                    continue;
                                }
                                let mut candidate = budget.vector(1)?;
                                candidate.push(budget.step_copy(timed, post)?);
                                let mut posts = timed
                                    .steps_over_candidates(
                                        candidate,
                                        point,
                                        &mut budget.meter.ctx_mut(),
                                    )
                                    .map_err(|stop| timed_stop_error(budget.meter, stop))?;
                                budget.work(0)?;
                                let Some((_, reached)) = posts.pop() else {
                                    continue;
                                };
                                let mut next_pending = fork_pending(pending, timed, budget)?;
                                if !rest.is_empty() {
                                    let mut next_frame = frame.fork(timed, budget)?;
                                    next_frame.state =
                                        budget.state_copy(timed, reached.discrete())?;
                                    let mut next_rest = budget.vector(rest.len())?;
                                    for schedule in &rest {
                                        next_rest.push(super::SourceAction::fork_schedule(
                                            schedule, budget,
                                        )?);
                                    }
                                    budget.reserve_vector(&mut next_pending, 1)?;
                                    next_pending.push((
                                        next_frame,
                                        Some(reached),
                                        after,
                                        next_rest,
                                        false,
                                    ));
                                }
                                budget.reserve_vector(&mut alternatives, 1)?;
                                alternatives.push((branch, next_pending));
                            }
                        }
                    } else {
                        for (branch, pending) in &mut branches {
                            budget.work(1)?;
                            let mut holding = None;
                            for part in post.parts() {
                                if super::all_hold(part, point.clocks(), budget.meter)? {
                                    holding = Some(part);
                                    break;
                                }
                            }
                            let Some(part) = holding else {
                                return Ok(Vec::new());
                            };
                            if !branch.constraints(None, &before, part, scale, budget)? {
                                return Ok(Vec::new());
                            }
                            let after = law_cell::post_ages(
                                timed, &pre_live, &before, post, scale, budget,
                            )?;
                            let invariants = budget.invariants(timed, post.post())?;
                            if !branch.constraints(None, &after, &invariants, scale, budget)? {
                                return Ok(Vec::new());
                            }
                            let after_frame = frame.post(timed, post, caps, scale, budget)?;
                            if !after_frame.lawful_region(timed, scale, budget)? {
                                return Ok(Vec::new());
                            }
                            if !rest.is_empty() {
                                let mut next_rest = budget.vector(rest.len())?;
                                for schedule in &rest {
                                    next_rest.push(super::SourceAction::fork_schedule(
                                        schedule, budget,
                                    )?);
                                }
                                budget.reserve_vector(pending, 1)?;
                                pending.push((after_frame, None, after, next_rest, false));
                            }
                        }
                    }
                }
                if finite {
                    branches = alternatives;
                }
                if branches.is_empty() {
                    break;
                }
            }
            if branches.is_empty() {
                break;
            }
        }
        for branch in branches.into_iter().rev() {
            budget.reserve_vector(&mut candidates, 1)?;
            candidates.push(branch);
        }
    }
    Ok(complete)
}

type SymbolicChoice<'a> =
    PhysicalChoice<&'a GuardedStep, &'a Schedule, &'a ScheduledIdentity, &'a Rational, &'a [u8]>;

#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
fn fork_choices<'a>(
    choices: &[SymbolicChoice<'a>],
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<SymbolicChoice<'a>>, Error> {
    let mut result = budget.vector(choices.len())?;
    for choice in choices {
        budget.work(1)?;
        let mut draws = budget.vector(choice.draws.len())?;
        for draw in &choice.draws {
            budget.work(1)?;
            draws.push(super::PhysicalDraw {
                probability: draw.probability,
                pending: draw.pending,
                posts: budget.copy_slice(&draw.posts)?,
            });
        }
        result.push(PhysicalChoice {
            schedule: choice.schedule,
            identity: choice.identity,
            draws,
        });
    }
    Ok(result)
}

/// Disjoint truth cases for one native conjunction, preserving a false
/// prefix without constraining unread atoms after its first false atom.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FR-204-AC-45")]
fn split_conjunction(
    cell: LawCell,
    ages: &[law_cell::Age],
    atoms: &[fsl_eval::simulation::model::PlaceConstraint],
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<(bool, LawCell)>, Error> {
    let mut cases = budget.vector(1)?;
    cases.push((true, cell));
    let mut next = Vec::new();
    for atom in atoms {
        next.clear();
        for (holds, cell) in cases.drain(..) {
            if holds {
                for branch in cell.split_atom_owned(None, ages, atom, scale, budget)? {
                    budget.reserve_vector(&mut next, 1)?;
                    next.push(branch);
                }
            } else {
                budget.reserve_vector(&mut next, 1)?;
                next.push((false, cell));
            }
        }
        std::mem::swap(&mut cases, &mut next);
    }
    Ok(cases)
}

/// The native post condition is its guard disjunction followed by the
/// invariants on its simultaneous carry/reset image.
#[implements(
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FR-204-AC-45"
)]
#[allow(
    clippy::too_many_arguments,
    reason = "Borrow one native post and its lazy query-scoped facts with the original caller."
)]
fn split_post(
    cell: LawCell,
    before: &[law_cell::Age],
    pre_live: &[bool],
    post: &fsl_eval::simulation::model::GuardedStep,
    source: &super::SourceContext<'_, '_, '_>,
    after: &mut Option<Vec<law_cell::Age>>,
    invariants: &mut Option<Vec<fsl_eval::simulation::model::PlaceConstraint>>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<(bool, LawCell)>, Error> {
    let mut cases = budget.vector(1)?;
    cases.push((false, cell));
    let mut next = Vec::new();
    for part in post.parts() {
        next.clear();
        for (holds, cell) in cases.drain(..) {
            if holds {
                budget.reserve_vector(&mut next, 1)?;
                next.push((true, cell));
            } else {
                for branch in split_conjunction(cell, before, part, source.scale, budget)? {
                    budget.reserve_vector(&mut next, 1)?;
                    next.push(branch);
                }
            }
        }
        std::mem::swap(&mut cases, &mut next);
    }
    let mut result = Vec::new();
    for (holds, cell) in cases {
        if holds {
            if after.is_none() {
                *after = Some(law_cell::post_ages(
                    source.timed,
                    pre_live,
                    before,
                    post,
                    source.scale,
                    budget,
                )?);
            }
            if invariants.is_none() {
                *invariants = Some(budget.invariants(source.timed, post.post())?);
            }
            for branch in split_conjunction(
                cell,
                after.as_deref().ok_or_else(unavailable)?,
                invariants.as_deref().ok_or_else(unavailable)?,
                source.scale,
                budget,
            )? {
                budget.reserve_vector(&mut result, 1)?;
                result.push(branch);
            }
        } else {
            budget.reserve_vector(&mut result, 1)?;
            result.push((false, cell));
        }
    }
    Ok(result)
}

/// Partition before deciding enabledness, so no conditional positive draw
/// or PM2 identity disappears through an existential post selection.
#[implements(
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FR-204-AC-45"
)]
fn symbolic_choices<'a, Post: std::borrow::Borrow<GuardedStep>>(
    cell: LawCell,
    pre_live: &[bool],
    ages: &[law_cell::Age],
    remaining: &[Schedule],
    templates: &'a [PhysicalChoice<Post>],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<(LawCell, Vec<SymbolicChoice<'a>>)>, Error> {
    let mut empty: Vec<SymbolicChoice<'a>> = budget.vector(templates.len())?;
    for template in templates
        .iter()
        .filter(|choice| remaining.binary_search(&choice.schedule).is_ok())
    {
        budget.work(1)?;
        let mut draws = budget.vector(template.draws.len())?;
        for draw in &template.draws {
            budget.work(1)?;
            draws.push(super::PhysicalDraw {
                probability: &draw.probability,
                pending: draw.pending.as_slice(),
                posts: Vec::new(),
            });
        }
        empty.push(PhysicalChoice {
            schedule: &template.schedule,
            identity: &template.identity,
            draws,
        });
    }
    let mut cases = budget.vector(1)?;
    cases.push((cell, empty));
    let mut next = Vec::new();
    for (choice_at, choice) in templates
        .iter()
        .filter(|choice| remaining.binary_search(&choice.schedule).is_ok())
        .enumerate()
    {
        for (draw_at, draw) in choice.draws.iter().enumerate() {
            if draw.probability.is_zero() {
                continue;
            }
            for post in &draw.posts {
                let post: &GuardedStep = std::borrow::Borrow::borrow(post);
                next.clear();
                let mut after = None;
                let mut invariants = None;
                for (cell, choices) in cases.drain(..) {
                    let partitions = split_post(
                        cell,
                        ages,
                        pre_live,
                        post,
                        source,
                        &mut after,
                        &mut invariants,
                        budget,
                    )?;
                    let count = partitions.len();
                    let mut choices = Some(choices);
                    for (index, (holds, cell)) in partitions.into_iter().enumerate() {
                        let mut selected = if index + 1 == count {
                            choices.take().ok_or_else(unavailable)?
                        } else {
                            fork_choices(choices.as_deref().ok_or_else(unavailable)?, budget)?
                        };
                        if holds {
                            let posts = &mut selected
                                .get_mut(choice_at)
                                .ok_or_else(unavailable)?
                                .draws
                                .get_mut(draw_at)
                                .ok_or_else(unavailable)?
                                .posts;
                            budget.reserve_vector(posts, 1)?;
                            posts.push(post);
                        }
                        budget.reserve_vector(&mut next, 1)?;
                        next.push((cell, selected));
                    }
                }
                std::mem::swap(&mut cases, &mut next);
            }
        }
    }
    for (_, choices) in &mut cases {
        choices.retain(|choice| {
            choice
                .draws
                .iter()
                .any(|draw| !draw.probability.is_zero() && !draw.posts.is_empty())
        });
    }
    Ok(cases)
}

/// Expand one pending node of the original causal stack. This mode reads
/// native data and symbolic clock images, never the Frame geometry as time.
#[implements(
    "FR-196-AC-28",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20",
    "FR-204-AC-45"
)]
fn symbolic_node(
    node: SymbolicNodeInput<'_>,
    scheduler: &filament_checked::model::probabilistic::ProbScheduler,
    source: &super::SourceContext<'_, '_, '_>,
    result: &mut Vec<(LawCell, Vec<PendingTree>)>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let pre_live = budget.live_places(source.timed, &node.frame.state)?;
    if node.initial {
        let templates = node.inventory;
        return symbolic_node_with_templates(
            node, templates, &pre_live, scheduler, source, result, budget,
        );
    }
    let expansion = super::physical_expansion(node.frame, source.timed, budget)?;
    let templates = super::physical_templates_with(
        node.frame,
        &expansion.steps,
        source.timed,
        budget,
        |step, _| Ok(step),
    )?;
    symbolic_node_with_templates(
        node, &templates, &pre_live, scheduler, source, result, budget,
    )
}

#[implements(
    "FR-204-AC-45",
    "FR-196-AC-28",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
fn symbolic_node_with_templates<Post: std::borrow::Borrow<GuardedStep>>(
    node: SymbolicNodeInput<'_>,
    templates: &[PhysicalChoice<Post>],
    pre_live: &[bool],
    scheduler: &filament_checked::model::probabilistic::ProbScheduler,
    source: &super::SourceContext<'_, '_, '_>,
    result: &mut Vec<(LawCell, Vec<PendingTree>)>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let SymbolicNodeInput {
        cell,
        frame,
        before,
        remaining,
        initial,
        pending,
        inventory,
    } = node;
    use filament_checked::model::probabilistic::ProbScheduler;
    let workload = match scheduler {
        ProbScheduler::Every => None,
        ProbScheduler::Workload(name) => Some(name.as_str()),
    };
    result.clear();
    let mut cases = symbolic_choices(cell, pre_live, before, remaining, templates, source, budget)?;
    if initial {
        cases.retain(|(_, choices)| {
            remaining
                .iter()
                .all(|schedule| choices.iter().any(|choice| choice.schedule == schedule))
        });
    }
    let count = cases.len();
    let mut pending = Some(pending);
    for (index, (cell, choices)) in cases.into_iter().enumerate() {
        let (choices, disabled) =
            remaining_from_qualified(choices, remaining, remaining, workload.is_some(), budget)?;
        let next_pending = if index + 1 == count {
            pending.take().ok_or_else(unavailable)?
        } else {
            fork_pending(
                pending.as_deref().ok_or_else(unavailable)?,
                source.timed,
                budget,
            )?
        };
        let mut branches = budget.vector(1)?;
        branches.push((cell, next_pending));
        // Every owns an existential identity/neutral selection. Workload owns
        // every positive PM2 outcome, all with the immutable Ready denominator.
        if workload.is_none() || choices.is_empty() {
            for (index, schedule) in disabled.iter().enumerate() {
                if choices.is_empty() && (workload.is_some() || index + 1 == disabled.len()) {
                    for (cell, pending) in std::mem::take(&mut branches) {
                        let next = queue_symbolic_post(
                            PendingSymbolicPost {
                                frame,
                                post: None,
                                remaining,
                                selected: schedule,
                                pending,
                            },
                            |budget| LawCell::fork_ages(before, budget),
                            source,
                            budget,
                        )?;
                        budget.reserve_vector(result, 1)?;
                        result.push((cell, next));
                    }
                } else {
                    for (cell, pending) in &branches {
                        let next = queue_symbolic_post(
                            PendingSymbolicPost {
                                frame,
                                post: None,
                                remaining,
                                selected: schedule,
                                pending: fork_pending(pending, source.timed, budget)?,
                            },
                            |budget| LawCell::fork_ages(before, budget),
                            source,
                            budget,
                        )?;
                        budget.reserve_vector(result, 1)?;
                        result.push((cell.fork(budget)?, next));
                    }
                }
                if workload.is_some() {
                    break;
                }
            }
        }
        let probabilities = workload
            .map(|name| {
                super::workload::selection_probabilities(
                    inventory, remaining, &choices, name, source, budget,
                )
            })
            .transpose()?;
        for (at, choice) in choices.iter().enumerate() {
            if let Some(values) = &probabilities {
                if values.get(at).ok_or_else(unavailable)?.is_zero() {
                    continue;
                }
            }
            let originals = if workload.is_some() || at + 1 == choices.len() {
                std::mem::take(&mut branches)
            } else {
                let mut copied = budget.vector(branches.len())?;
                for (cell, pending) in &branches {
                    copied.push((
                        cell.fork(budget)?,
                        fork_pending(pending, source.timed, budget)?,
                    ));
                }
                copied
            };
            let mut selected = Vec::new();
            for (cell, pending) in originals {
                let cells = match workload {
                    Some(_) => super::workload::qualify_post_effects_in_cell(
                        cell, frame, before, pre_live, choice, source, budget,
                    )?,
                    None => {
                        let mut cells = budget.vector(1)?;
                        cells.push(cell);
                        cells
                    }
                };
                let count = cells.len();
                let mut pending = Some(pending);
                for (index, cell) in cells.into_iter().enumerate() {
                    let next = if index + 1 == count {
                        pending.take().ok_or_else(unavailable)?
                    } else {
                        fork_pending(
                            pending.as_deref().ok_or_else(unavailable)?,
                            source.timed,
                            budget,
                        )?
                    };
                    budget.reserve_vector(&mut selected, 1)?;
                    selected.push((cell, next));
                }
            }
            let mut alternatives = Vec::new();
            for draw in &choice.draws {
                if draw.probability.is_zero() {
                    continue;
                }
                alternatives.clear();
                for (cell, pending) in selected.drain(..) {
                    let mut cell = Some(cell);
                    let mut pending = Some(pending);
                    for (index, post) in draw.posts.iter().enumerate() {
                        let last = index + 1 == draw.posts.len();
                        let branch = if last {
                            cell.take().ok_or_else(unavailable)?
                        } else {
                            cell.as_ref().ok_or_else(unavailable)?.fork(budget)?
                        };
                        let next_pending = if last {
                            pending.take().ok_or_else(unavailable)?
                        } else {
                            fork_pending(
                                pending.as_deref().ok_or_else(unavailable)?,
                                source.timed,
                                budget,
                            )?
                        };
                        let next = queue_symbolic_post(
                            PendingSymbolicPost {
                                frame,
                                post: Some(post),
                                remaining,
                                selected: choice.schedule,
                                pending: next_pending,
                            },
                            |budget| {
                                law_cell::post_ages(
                                    source.timed,
                                    pre_live,
                                    before,
                                    post,
                                    source.scale,
                                    budget,
                                )
                            },
                            source,
                            budget,
                        )?;
                        budget.reserve_vector(&mut alternatives, 1)?;
                        alternatives.push((branch, next));
                    }
                }
                std::mem::swap(&mut selected, &mut alternatives);
            }
            if workload.is_some() {
                branches = selected;
            } else {
                for branch in selected {
                    budget.reserve_vector(result, 1)?;
                    result.push(branch);
                }
            }
        }
        if (workload.is_some() && !choices.is_empty()) || remaining.is_empty() {
            for branch in branches {
                budget.reserve_vector(result, 1)?;
                result.push(branch);
            }
        }
    }
    Ok(())
}

struct PendingSymbolicPost<'a> {
    frame: &'a Frame,
    post: Option<&'a fsl_eval::simulation::model::GuardedStep>,
    remaining: &'a [Schedule],
    selected: &'a Schedule,
    pending: Vec<PendingTree>,
}

#[implements("FR-196-AC-28", "FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
fn queue_symbolic_post(
    mut post: PendingSymbolicPost<'_>,
    ages: impl FnOnce(&mut Budget<'_, '_>) -> Result<Vec<law_cell::Age>, Error>,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<PendingTree>, Error> {
    let mut rest = budget.vector(post.remaining.len())?;
    for schedule in post.remaining {
        if schedule != post.selected {
            rest.push(super::SourceAction::fork_schedule(schedule, budget)?);
        }
    }
    if rest.len() >= post.remaining.len() {
        return Err(unavailable());
    }
    if !rest.is_empty() {
        let state = post.post.map_or(&post.frame.state, |post| post.post());
        let frame = post.frame.fork_with_state(source.timed, state, budget)?;
        budget.reserve_vector(&mut post.pending, 1)?;
        post.pending.push((frame, None, ages(budget)?, rest, false));
    }
    Ok(post.pending)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
    use fsl_replay_base::test_support::prelude::fixture_rational;
    use ix_trace_rs::trace;

    fn fraction(numerator: u64, denominator: u64) -> Rational {
        fixture_rational(
            i64::try_from(numerator).unwrap(),
            i64::try_from(denominator).unwrap(),
        )
    }

    #[trace(
        "FR-204-AC-45",
        "FR-204-AC-20",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20"
    )]
    #[test]
    fn symbolic_native_cases_borrow_complete_draw_metadata_and_keep_lazy_guard_reads() {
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
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &own_check.ctx()).unwrap();
        let meter = &own_check;
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = super::super::grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let frame = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
        let source = super::super::SourceContext::new(&timed, &grid.caps, grid.scale);
        let templates = super::super::physical_templates(&frame, &timed, &mut budget).unwrap();
        assert_eq!(
            templates.len(),
            3,
            "two original A identities and one B identity"
        );
        let remaining = templates
            .iter()
            .map(|choice| choice.schedule.clone())
            .collect::<Vec<_>>();
        let pre_live = budget.live_places(&timed, &frame.state).unwrap();
        let live_caps = frame
            .live_slots
            .iter()
            .map(|slot| grid.caps[*slot])
            .collect::<Vec<_>>();
        let (mut cell, ages) = LawCell::new_for_actual_ready(
            &frame.region,
            &frame.live_slots,
            &live_caps,
            grid.caps.len(),
            templates.len(),
            &mut budget,
        )
        .unwrap();
        for at in 0..templates.len() {
            cell.given(at, grid.scale, &mut budget).unwrap();
        }
        cell.minimum(&[0, 1, 2], &mut budget).unwrap();
        let mut cases = symbolic_choices(
            cell,
            &pre_live,
            &ages,
            &remaining,
            &templates,
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(
            cases.len(),
            1,
            "the native equality Fire fixes every guard truth"
        );
        let (cell, choices) = cases.pop().unwrap();
        assert!(cell
            .contains_ready_fire(initial.clocks(), &fraction(1, 1), grid.scale, &mut budget)
            .unwrap());
        assert_eq!(choices.len(), templates.len());
        let copied = fork_choices(&choices, &mut budget).unwrap();
        for (original, (choice, copied)) in templates.iter().zip(choices.iter().zip(&copied)) {
            assert!(std::ptr::eq(choice.schedule, &original.schedule));
            assert!(std::ptr::eq(copied.schedule, choice.schedule));
            assert!(std::ptr::eq(choice.identity, &original.identity));
            assert!(std::ptr::eq(copied.identity, choice.identity));
            assert_eq!(choice.draws.len(), original.draws.len());
            for (original, (draw, copied)) in original
                .draws
                .iter()
                .zip(choice.draws.iter().zip(&copied.draws))
            {
                assert!(std::ptr::eq(draw.probability, &original.probability));
                assert!(std::ptr::eq(copied.probability, draw.probability));
                assert!(std::ptr::eq(draw.pending, original.pending.as_slice()));
                assert!(std::ptr::eq(copied.pending, draw.pending));
                assert_eq!(draw.posts.len(), original.posts.len());
                for (post, original) in draw.posts.iter().zip(&original.posts) {
                    assert!(std::ptr::eq(*post, original));
                }
            }
        }
        let b = choices
            .iter()
            .find(|choice| choice.identity.operation.contains("Call/b"))
            .unwrap();
        assert_eq!(b.draws.len(), 2);
        assert!(b
            .draws
            .iter()
            .all(|draw| *draw.probability == fraction(1, 2)));
        let mut shares = super::super::workload::selection_probabilities(
            &templates,
            &remaining,
            &choices,
            "Shares",
            &source,
            &mut budget,
        )
        .unwrap();
        shares.sort_by(|left, right| meter.cmp(left, right).expect("bounded rational comparison"));
        assert_eq!(shares, vec![fraction(1, 4), fraction(1, 4), fraction(1, 2)]);

        let (mut false_cell, false_ages) = LawCell::new_for_actual_ready(
            &frame.region,
            &frame.live_slots,
            &live_caps,
            grid.caps.len(),
            templates.len(),
            &mut budget,
        )
        .unwrap();
        for at in 0..templates.len() {
            false_cell.given(at, 0, &mut budget).unwrap();
        }
        false_cell.minimum(&[0, 1, 2], &mut budget).unwrap();
        let post = &templates[0].draws[0].posts[0];
        let mut after = None;
        let mut invariants = None;
        let false_parts = split_post(
            false_cell,
            &false_ages,
            &pre_live,
            post,
            &source,
            &mut after,
            &mut invariants,
            &mut budget,
        )
        .unwrap();
        assert_eq!(false_parts.len(), 1);
        assert!(!false_parts[0].0);
        assert!(
            after.is_none() && invariants.is_none(),
            "an original false guard cannot read the post image or its invariants"
        );
        let true_parts = split_post(
            cell,
            &ages,
            &pre_live,
            post,
            &source,
            &mut after,
            &mut invariants,
            &mut budget,
        )
        .unwrap();
        assert_eq!(true_parts.len(), 1);
        assert!(true_parts[0].0);
        assert!(after.is_some() && invariants.is_some());

        let mut history = budget.vector(2).unwrap();
        history.push((
            frame.fork(&timed, &mut budget).unwrap(),
            None,
            LawCell::fork_ages(&ages, &mut budget).unwrap(),
            remaining.clone(),
            false,
        ));
        let prefix_state =
            super::super::discrete_key(&timed, &history[0].0.state, &mut budget).unwrap();
        let image = after.take().unwrap();
        let image_storage = image.as_ptr();
        let history = queue_symbolic_post(
            PendingSymbolicPost {
                frame: &frame,
                post: Some(post),
                remaining: &remaining,
                selected: &templates[0].schedule,
                pending: history,
            },
            |_| Ok(image),
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(history.len(), 2);
        assert_eq!(
            super::super::discrete_key(&timed, &history[0].0.state, &mut budget).unwrap(),
            prefix_state
        );
        assert_eq!(
            history[1].2.as_ptr(),
            image_storage,
            "the owned native post-age image moves into its obligation"
        );
        assert_eq!(history[1].0.state.reached_by(), post.post().reached_by());
        assert_eq!(
            super::super::discrete_key(&timed, &history[1].0.state, &mut budget).unwrap(),
            super::super::discrete_key(&timed, post.post(), &mut budget).unwrap()
        );
        assert_eq!(history[1].3.len(), remaining.len() - 1);
        assert!(history[1]
            .3
            .iter()
            .all(|schedule| schedule != &templates[0].schedule));
        let history_storage = history.as_ptr();
        let history = queue_symbolic_post(
            PendingSymbolicPost {
                frame: &frame,
                post: Some(post),
                remaining: &remaining[..1],
                selected: &templates[0].schedule,
                pending: history,
            },
            |_| Err(Error::KeySizeOverflow),
            &source,
            &mut budget,
        )
        .unwrap();
        assert_eq!(history.len(), 2);
        assert_eq!(
            history.as_ptr(),
            history_storage,
            "a final due identity preserves history without acquiring an unused age image"
        );

        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        assert!(matches!(
            fork_choices(&choices, &mut budget),
            Err(Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert_eq!(
            *budget.storage, spent,
            "the first branch buffer is refused before copying posts"
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            fork_choices(&choices, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }
}
