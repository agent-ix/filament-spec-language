// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original finite Given laws before free completion or any physical wait.

use super::{
    enabled_physical_identities, physical_choices, physical_template_identities, unavailable,
    Budget, Error, Frame,
};
use crate::{ClockPlace, Schedule};
use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::{GuardedStep, TimedState, TimedSystem};
use ix_trace_rs::implements;
use num_traits::ToPrimitive;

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
    budget: &mut Budget<'_>,
) -> Result<Option<Frame>, Error> {
    let delay =
        Rational::new(Integer::from(ticks), Integer::from(scale)).map_err(|_| unavailable())?;
    let point = frame.physical(timed, scale, budget)?;
    budget.work(1)?;
    if timed
        .delay(&point, &delay)
        .map_err(super::reset_long_run::timed_stop)?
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
    let values = frame.region.representative(scale).ok_or_else(unavailable)?;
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
    let region =
        super::CheckerRegion::from_valuation(&after, &live_caps, scale).ok_or_else(unavailable)?;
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
    budget: &mut Budget<'_>,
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
pub(super) fn conditioned_racers_at_point(
    ready: &Frame,
    actual: &TimedState,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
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
    budget: &mut Budget<'_>,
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
        let mut mass = Rational::from_integer(Integer::from(0_u64));
        for (delay, probability) in support {
            budget.work(1)?;
            crate::probability_certificate::document::check_scalar(probability, budget.limits)?;
            if probability < &Rational::from_integer(Integer::from(0_u64)) {
                return Err(unavailable());
            }
            if probability.is_zero() {
                continue;
            }
            let ticks = budget
                .ticks(delay, scale)?
                .as_big()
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
            eligible.push((ticks, probability.clone()));
        }
        if eligible.is_empty() {
            continue;
        }
        eligible.sort_by_key(|(ticks, _)| *ticks);
        let mut normalized: Vec<(u64, Rational)> = Vec::new();
        for (ticks, probability) in eligible {
            let probability = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Divide(&probability, &mass),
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
    budget: &mut Budget<'_>,
    mut emit: impl FnMut(Vec<(Schedule, u64)>, Rational, &mut Budget<'_>) -> Result<(), Error>,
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
        let mut probability = Rational::from_integer(Integer::from(1_u64));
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
    budget: &mut Budget<'_>,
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
            elapsed: Rational::from_integer(Integer::from(0_u64)),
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
    _original: &fsl_semantics::check::CheckedProbabilisticClaim,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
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
                Rational::from_integer(Integer::from(0_u64)),
                None,
                false,
            ),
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
    budget: &mut Budget<'_>,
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
                Rational::from_integer(Integer::from(0_u64)),
                None,
                false,
            ),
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
        super::SourceAction::deterministic(choice, next, elapsed, None, false),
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
    original: &fsl_semantics::check::CheckedProbabilisticClaim,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    if let fsl_semantics::check::ProbScheduler::Workload(workload) = &original.scheduler {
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
    budget: &mut Budget<'_>,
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
        Error::KeyEncoding(fsl_eval::simulation::EncodingRefusal::Allocation {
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
        elapsed: Rational::from_integer(Integer::from(0_u64)),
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
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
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
        claim.scheduler,
        fsl_semantics::check::ProbScheduler::Workload(_)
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
                Rational::from_integer(Integer::from(0_u64)),
                None,
                false,
            ),
            budget,
        )?;
        if matches!(
            claim.scheduler,
            fsl_semantics::check::ProbScheduler::Workload(_)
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
    budget: &mut Budget<'_>,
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
fn remaining_from_qualified<Post: std::borrow::Borrow<GuardedStep>>(
    mut choices: Vec<PhysicalChoice<Post>>,
    original: &[Schedule],
    remaining: &[Schedule],
    workload: bool,
    budget: &mut Budget<'_>,
) -> Result<(Vec<PhysicalChoice<Post>>, Vec<Schedule>), Error> {
    validate_remaining(original, remaining)?;
    choices.retain(|choice| remaining.binary_search(&choice.schedule).is_ok());
    let mut disabled = budget.vector(remaining.len())?;
    if !workload || choices.is_empty() {
        for schedule in remaining {
            if !choices.iter().any(|choice| &choice.schedule == schedule) {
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
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    let alternatives = ordered_trees_with(
        cell.fork(budget)?,
        prefire,
        None,
        None,
        ages,
        original,
        Some(initial_choices),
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

/// Complete all positive draws at their actual points. Distinct causal post
/// selections are existential alternatives, never independent law samples.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn ordered_trees_at_point(
    cell: LawCell,
    frame: &Frame,
    point: &TimedState,
    ages: &[law_cell::Age],
    original: &[Schedule],
    choices: &[super::PhysicalChoice],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<LawCell>, Error> {
    ordered_trees_with(
        cell,
        frame,
        Some(point),
        None,
        ages,
        original,
        Some(choices),
        source,
        budget,
    )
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
pub(super) fn ordered_trees_at_ready(
    cell: LawCell,
    ready: &Frame,
    actual_ready: &TimedState,
    ages: &[law_cell::Age],
    due: &[Schedule],
    inventory: &[PhysicalChoice],
    scheduler: &fsl_semantics::check::ProbScheduler,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<LawCell>, Error> {
    super::plans::authenticate_ready(ready, actual_ready, source, budget)?;
    if due.is_empty() {
        return Err(unavailable());
    }
    validate_remaining(due, due)?;
    ordered_trees_with(
        cell,
        ready,
        None,
        Some((actual_ready, inventory, scheduler)),
        ages,
        due,
        None,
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

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn fork_pending(
    pending: &[PendingTree],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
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
    budget: &mut Budget<'_>,
) -> Result<TimedState, Error> {
    let mut clocks = budget.vector(point.clocks().values().len())?;
    for value in point.clocks().values() {
        clocks.push(budget.rational_copy(timed, value)?);
    }
    Ok(TimedState::new(
        budget.state_copy(timed, point.discrete())?,
        fsl_eval::simulation::model::ClockValuation::new(clocks),
    ))
}

#[implements(
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FR-204-AC-20",
    "FSpec-FR-725-AC-20"
)]
fn ordered_trees_with(
    cell: LawCell,
    frame: &Frame,
    actual: Option<&TimedState>,
    symbolic: Option<(
        &TimedState,
        &[PhysicalChoice],
        &fsl_semantics::check::ProbScheduler,
    )>,
    before: &[law_cell::Age],
    remaining: &[Schedule],
    initial_choices: Option<&[super::PhysicalChoice]>,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<LawCell>, Error> {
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
    let mut candidates = budget.vector(1)?;
    candidates.push((cell, pending));
    let mut complete = Vec::new();
    while let Some((cell, mut pending)) = candidates.pop() {
        let Some((frame, actual, before, remaining, initial)) = pending.pop() else {
            if let Some((ready, _, _)) = symbolic {
                if !cell.contains_ready(ready.clocks(), scale, budget)? {
                    continue;
                }
            }
            budget.reserve_vector(&mut complete, 1)?;
            complete.push(cell);
            continue;
        };
        budget.work(1)?;
        if let Some((ready, inventory, scheduler)) = symbolic {
            if !cell.contains_ready(ready.clocks(), scale, budget)? {
                continue;
            }
            for branch in symbolic_node(
                cell, &frame, &before, &remaining, initial, pending, inventory, scheduler, source,
                budget,
            )?
            .into_iter()
            .rev()
            {
                if branch.0.contains_ready(ready.clocks(), scale, budget)? {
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
                            for part in post
                                .parts()
                                .iter()
                                .filter(|part| part.iter().all(|atom| atom.holds(point.clocks())))
                            {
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
                                    .steps_over_candidates(candidate, point)
                                    .map_err(super::reset_long_run::timed_stop)?;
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
                            let Some(part) = post
                                .parts()
                                .iter()
                                .find(|part| part.iter().all(|atom| atom.holds(point.clocks())))
                            else {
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

#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
fn fork_choices<'a>(
    choices: &[PhysicalChoice<&'a GuardedStep>],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice<&'a GuardedStep>>, Error> {
    let mut result = budget.vector(choices.len())?;
    for choice in choices {
        result.push(choice.fork_with(timed, budget, |posts, budget| budget.copy_slice(posts))?);
    }
    Ok(result)
}

/// Disjoint truth cases for one native conjunction, preserving a false
/// prefix without constraining unread atoms after its first false atom.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn split_conjunction(
    cell: LawCell,
    ages: &[law_cell::Age],
    atoms: &[fsl_eval::simulation::model::PlaceConstraint],
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<(bool, LawCell)>, Error> {
    let mut cases = budget.vector(1)?;
    cases.push((true, cell));
    for atom in atoms {
        let mut next = Vec::new();
        for (holds, cell) in cases {
            if holds {
                for branch in cell.split_atom(None, ages, atom, scale, budget)? {
                    budget.reserve_vector(&mut next, 1)?;
                    next.push(branch);
                }
            } else {
                budget.reserve_vector(&mut next, 1)?;
                next.push((false, cell));
            }
        }
        cases = next;
    }
    Ok(cases)
}

/// The native post condition is its guard disjunction followed by the
/// invariants on its simultaneous carry/reset image.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn split_post(
    cell: LawCell,
    before: &[law_cell::Age],
    pre_live: &[bool],
    post: &fsl_eval::simulation::model::GuardedStep,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<(bool, LawCell)>, Error> {
    let mut cases = budget.vector(1)?;
    cases.push((false, cell));
    for part in post.parts() {
        let mut next = Vec::new();
        for (holds, cell) in cases {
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
        cases = next;
    }
    let mut result = Vec::new();
    for (holds, cell) in cases {
        if holds {
            let after =
                law_cell::post_ages(source.timed, pre_live, before, post, source.scale, budget)?;
            let invariants = budget.invariants(source.timed, post.post())?;
            for branch in split_conjunction(cell, &after, &invariants, source.scale, budget)? {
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
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn symbolic_choices<'a, Post: std::borrow::Borrow<GuardedStep>>(
    cell: LawCell,
    frame: &Frame,
    ages: &[law_cell::Age],
    remaining: &[Schedule],
    templates: &'a [PhysicalChoice<Post>],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<(LawCell, Vec<PhysicalChoice<&'a GuardedStep>>)>, Error> {
    let mut empty: Vec<PhysicalChoice<&'a GuardedStep>> = budget.vector(templates.len())?;
    for template in templates
        .iter()
        .filter(|choice| remaining.binary_search(&choice.schedule).is_ok())
    {
        empty.push(template.fork_with(source.timed, budget, |_, _| Ok(Vec::new()))?);
    }
    let pre_live = budget.live_places(source.timed, &frame.state)?;
    let mut cases = budget.vector(1)?;
    cases.push((cell, empty));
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
                let mut next = Vec::new();
                for (cell, choices) in cases {
                    for (holds, cell) in split_post(cell, ages, &pre_live, post, source, budget)? {
                        let mut selected = fork_choices(&choices, source.timed, budget)?;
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
                cases = next;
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
    "FSpec-FR-725-AC-20"
)]
fn symbolic_node(
    cell: LawCell,
    frame: &Frame,
    before: &[law_cell::Age],
    remaining: &[Schedule],
    initial: bool,
    pending: Vec<PendingTree>,
    inventory: &[PhysicalChoice],
    scheduler: &fsl_semantics::check::ProbScheduler,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<(LawCell, Vec<PendingTree>)>, Error> {
    let pre_live = budget.live_places(source.timed, &frame.state)?;
    if initial {
        return symbolic_node_with_templates(
            cell, frame, before, remaining, initial, pending, inventory, inventory, &pre_live,
            scheduler, source, budget,
        );
    }
    let expansion = super::physical_expansion(frame, source.timed, budget)?;
    let templates = super::physical_templates_with(
        frame,
        &expansion.steps,
        source.timed,
        budget,
        |step, _| Ok(step),
    )?;
    symbolic_node_with_templates(
        cell, frame, before, remaining, initial, pending, inventory, &templates, &pre_live,
        scheduler, source, budget,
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
    cell: LawCell,
    frame: &Frame,
    before: &[law_cell::Age],
    remaining: &[Schedule],
    initial: bool,
    pending: Vec<PendingTree>,
    inventory: &[PhysicalChoice],
    templates: &[PhysicalChoice<Post>],
    pre_live: &[bool],
    scheduler: &fsl_semantics::check::ProbScheduler,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<(LawCell, Vec<PendingTree>)>, Error> {
    use fsl_semantics::check::ProbScheduler;
    let workload = match scheduler {
        ProbScheduler::Every => None,
        ProbScheduler::Workload(name) => Some(name.as_str()),
    };
    let mut result = Vec::new();
    for (cell, choices) in
        symbolic_choices(cell, frame, before, remaining, templates, source, budget)?
    {
        if initial
            && remaining
                .iter()
                .any(|schedule| !choices.iter().any(|choice| &choice.schedule == schedule))
        {
            continue;
        }
        let (choices, disabled) =
            remaining_from_qualified(choices, remaining, remaining, workload.is_some(), budget)?;
        let mut branches = budget.vector(1)?;
        branches.push((cell, fork_pending(&pending, source.timed, budget)?));
        // Every owns an existential identity/neutral selection. Workload owns
        // every positive PM2 outcome, all with the immutable Ready denominator.
        if workload.is_none() || choices.is_empty() {
            for schedule in &disabled {
                for (cell, pending) in &branches {
                    let next = queue_symbolic_post(
                        frame,
                        None,
                        before,
                        remaining,
                        schedule,
                        fork_pending(pending, source.timed, budget)?,
                        source,
                        budget,
                    )?;
                    budget.reserve_vector(&mut result, 1)?;
                    result.push((cell.fork(budget)?, next));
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
                        cell, frame, before, choice, source, budget,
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
            for draw in &choice.draws {
                if draw.probability.is_zero() {
                    continue;
                }
                let mut alternatives = Vec::new();
                for (cell, pending) in selected {
                    let mut cell = Some(cell);
                    let mut pending = Some(pending);
                    for (index, post) in draw.posts.iter().enumerate() {
                        let after = law_cell::post_ages(
                            source.timed,
                            pre_live,
                            before,
                            post,
                            source.scale,
                            budget,
                        )?;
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
                            frame,
                            Some(post),
                            &after,
                            remaining,
                            &choice.schedule,
                            next_pending,
                            source,
                            budget,
                        )?;
                        budget.reserve_vector(&mut alternatives, 1)?;
                        alternatives.push((branch, next));
                    }
                }
                selected = alternatives;
            }
            if workload.is_some() {
                branches = selected;
            } else {
                for branch in selected {
                    budget.reserve_vector(&mut result, 1)?;
                    result.push(branch);
                }
            }
        }
        if workload.is_some() && !choices.is_empty() {
            for branch in branches {
                budget.reserve_vector(&mut result, 1)?;
                result.push(branch);
            }
        } else if remaining.is_empty() {
            for branch in branches {
                budget.reserve_vector(&mut result, 1)?;
                result.push(branch);
            }
        }
    }
    Ok(result)
}

#[implements("FR-196-AC-28", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
fn queue_symbolic_post(
    frame: &Frame,
    post: Option<&fsl_eval::simulation::model::GuardedStep>,
    ages: &[law_cell::Age],
    remaining: &[Schedule],
    selected: &Schedule,
    mut pending: Vec<PendingTree>,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<PendingTree>, Error> {
    let mut rest = budget.vector(remaining.len())?;
    for schedule in remaining {
        if schedule != selected {
            rest.push(super::SourceAction::fork_schedule(schedule, budget)?);
        }
    }
    if rest.len() >= remaining.len() {
        return Err(unavailable());
    }
    if !rest.is_empty() {
        let state = post.map_or(&frame.state, |post| post.post());
        let frame = frame.fork_with_state(source.timed, state, budget)?;
        budget.reserve_vector(&mut pending, 1)?;
        pending.push((frame, None, LawCell::fork_ages(ages, budget)?, rest, false));
    }
    Ok(pending)
}
