// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent complete mixed kernels for symbolic elapsed objectives.

use super::*;
use crate::probability_certificate::document::refutation::copy_scheduled;
use crate::{ClassDelta, FreeDelay, FreeDelayRow};
use ix_trace_rs::implements;

pub(super) struct Row {
    pub(super) name: ProductAction,
    /// Complete positive given-vector mass is retained in these edges.
    pub(super) edges: Distribution,
}

struct Point {
    augmented: CheckerRegion,
    position: Position,
    enabled: Vec<Identity>,
}

/// A bounded copy of an exact distribution, reserved before it grows.
fn copy_distribution(
    edges: &Distribution,
    meter: &ProbabilityCheck<'_>,
) -> Result<Distribution, Error> {
    let mut copied = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copied,
        edges.len(),
        meter,
    ))?;
    for (target, probability) in edges {
        copied.push((*target, meter.copy(probability)?));
    }
    Ok(copied)
}

/// A bounded copy of an action and its exact kernel.
fn copy_action(action: &Action, meter: &ProbabilityCheck<'_>) -> Result<Action, Error> {
    Ok(Action {
        name: action.name.clone(),
        aliases: action.aliases.clone(),
        edges: copy_distribution(&action.edges, meter)?,
        tick: action.tick,
        positive_targets: action.positive_targets.clone(),
    })
}

/// The total mass of a distribution, under the check.
fn mass(edges: &Distribution, meter: &ProbabilityCheck<'_>) -> Result<Rational, Error> {
    let mut sum = meter.integer(0)?;
    for (_, probability) in edges {
        sum = meter.add(&sum, probability)?;
    }
    Ok(sum)
}

impl Context<'_, '_, '_, '_> {
    #[implements("FR-204-AC-9", "FR-204-AC-11", "FR-196-AC-25", "FR-921-AC-29")]
    fn source_schedule(
        &mut self,
        identity: &Identity,
        temporary: &mut u64,
    ) -> Result<crate::Schedule, Error> {
        let before = *self.storage;
        let result = {
            let mut admission = crate::probability_certificate::ProbabilityKeyAdmission::new(
                self.meter,
                self.storage,
                self.limits.storage_bytes,
                self.cancel,
            );
            super::super::super::source_action::schedule(
                self.system,
                identity,
                filament_semantic_value::identity_limits::IdentityLimits {
                    input_bytes: self.limits.bytes,
                },
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.refusal(error))
        };
        // The Schedule moves into a live graph label; its successful scope's
        // conservative reservation must outlive this expansion's scratch.
        if result.is_err() {
            *temporary = temporary.saturating_add(self.storage.saturating_sub(before));
        }
        result
    }

    #[implements("FR-877-AC-10", "FR-877-AC-22")]
    fn mixed_temporary(&mut self, temporary: &mut u64, bytes: usize) -> Result<(), Error> {
        self.retain(bytes)?;
        *temporary = temporary.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        Ok(())
    }

    /// Handle one complete race at the current public position. Other local
    /// states continue through the existing all-free expansion.
    #[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
    pub(super) fn expand_mixed(
        &mut self,
        graph: &mut Network,
        indices: &mut BTreeMap<ProbabilityProductKey, usize>,
        at: usize,
        source: bool,
        locks: &BTreeSet<Vec<u8>>,
    ) -> Result<bool, Error> {
        let mut temporary = 0;
        let result = self.expand_mixed_inner(graph, indices, at, source, locks, &mut temporary);
        *self.storage = self.storage.saturating_sub(temporary);
        result
    }

    #[implements("FR-877-AC-20", "FR-877-AC-21")]
    fn mixed_fire(
        &mut self,
        start: &Position,
        order: &[&Identity],
        source: bool,
    ) -> Result<Vec<(Rational, Position)>, Error> {
        let mut branches = vec![(self.meter.integer(1)?, self.position_copy(start)?)];
        for identity in order {
            let mut next = Vec::new();
            for (probability, current) in branches {
                self.work(1)?;
                let values =
                    self.representative(&current.region, &self.caps_for(current.phase, source))?;
                let concrete = TimedState::new(
                    current.state.clone(),
                    ClockValuation::new(
                        copies(self.meter, &values[..self.caps.len()])?,
                        self.meter.bounds(),
                        self.meter.storage(),
                    )
                    .map_err(|stop| self.meter.stop_error(stop))?,
                );
                let enabled = digital_enabled_actions(
                    self.system,
                    self.timed,
                    &concrete,
                    self.claim,
                    self.meter,
                )?;
                let Some(action) = enabled.iter().find(|action| action.identity == **identity)
                else {
                    next.push((probability, current));
                    continue;
                };
                let clocked = self
                    .timed
                    .steps(&concrete, &mut self.meter.ctx_mut())
                    .map_err(|stop| timed_stop_error(self.meter, stop))?;
                let mut mass = self.meter.integer(0)?;
                for draw in action
                    .draws
                    .iter()
                    .filter(|draw| is_positive(&draw.probability))
                {
                    self.work(1)?;
                    let [(transition, discrete_post)] = draw.successors.as_slice() else {
                        return Err(Error::Unsupported);
                    };
                    let expected = self.discrete(discrete_post)?;
                    let mut found = None;
                    for (step, post) in &clocked {
                        if step.transition() == transition
                            && self.discrete(post.discrete())? == expected
                        {
                            found = Some((step, post));
                            break;
                        }
                    }
                    let Some((step, post)) = found else {
                        return Err(Error::Unsupported);
                    };
                    if !step.carries().is_empty() {
                        return Err(Error::Unsupported);
                    }
                    self.fixed(post.discrete())?;
                    let phase = if source {
                        Measure::Inactive
                    } else {
                        self.observe(post.discrete(), current.phase)?
                    };
                    let mut after = copies(self.meter, post.clocks().values())?;
                    if source {
                        after.push(self.meter.copy(values.last().ok_or(Error::Malformed)?)?);
                    } else if phase != Measure::Inactive {
                        after.push(if current.phase == Measure::Inactive {
                            self.meter.integer(0)?
                        } else {
                            self.meter.copy(values.last().ok_or(Error::Malformed)?)?
                        });
                    }
                    next.push((
                        self.meter.mul(&probability, &draw.probability)?,
                        Position {
                            state: post.discrete().clone(),
                            region: self.region(&after, &self.caps_for(phase, source))?,
                            phase,
                            tail: false,
                            pending: Vec::new(),
                        },
                    ));
                    mass = self.meter.add(&mass, &draw.probability)?;
                    self.scalar(&mass)?;
                }
                if mass != self.meter.integer(1)? {
                    return Err(Error::Unsupported);
                }
            }
            branches = next;
        }
        Ok(branches)
    }

    #[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
    fn mixed_chain(
        &mut self,
        current: &Position,
        timer_cap: u64,
        source: bool,
        temporary: &mut u64,
    ) -> Result<Vec<Point>, Error> {
        let caps = self.caps_for(current.phase, source);
        let mut values = self.representative(&current.region, &caps)?;
        let concrete = TimedState::new(
            current.state.clone(),
            ClockValuation::new(
                copies(self.meter, &values[..self.caps.len()])?,
                self.meter.bounds(),
                self.meter.storage(),
            )
            .map_err(|stop| self.meter.stop_error(stop))?,
        );
        values.push(self.meter.integer(0)?);
        let mut augmented = current
            .region
            .with_race_clock(timer_cap)
            .ok_or(Error::Unsupported)?;
        let mut points = Vec::new();
        loop {
            self.work(1)?;
            if points.len() >= self.limits.states {
                return Err(exceeded(
                    ProbabilityDocumentLimit::States,
                    u64::try_from(self.limits.states).unwrap_or(u64::MAX),
                    u64::try_from(points.len().saturating_add(1)).unwrap_or(u64::MAX),
                ));
            }
            let delay = augmented
                .delay_from(&values, self.scale, self.meter)?
                .ok_or(Error::Malformed)?;
            if self
                .timed
                .delay(&concrete, &delay, &mut self.meter.ctx_mut())
                .map_err(|stop| timed_stop_error(self.meter, stop))?
                .is_none()
            {
                break;
            }
            let region = augmented.without_race_clock().ok_or(Error::Malformed)?;
            let model = self.representative(&region, &caps)?;
            let timed = TimedState::new(
                current.state.clone(),
                ClockValuation::new(
                    copies(self.meter, &model[..self.caps.len()])?,
                    self.meter.bounds(),
                    self.meter.storage(),
                )
                .map_err(|stop| self.meter.stop_error(stop))?,
            );
            let enabled =
                digital_enabled_actions(self.system, self.timed, &timed, self.claim, self.meter)?
                    .into_iter()
                    .map(|action| action.identity)
                    .collect::<Vec<_>>();
            let phase = if !source
                && current.phase == Measure::Active
                && region.places().last() == Some(&ClockPlace::Saturated)
            {
                Measure::Censored
            } else {
                current.phase
            };
            self.mixed_temporary(
                temporary,
                std::mem::size_of::<Point>()
                    .saturating_add(region.places().len().saturating_mul(64))
                    .saturating_add(
                        enabled
                            .len()
                            .saturating_mul(std::mem::size_of::<Identity>()),
                    ),
            )?;
            let next = augmented.successor();
            let done = next == augmented;
            points.push(Point {
                augmented,
                position: Position {
                    region,
                    phase,
                    pending: Vec::new(),
                    ..self.position_copy(current)?
                },
                enabled,
            });
            if done {
                break;
            }
            augmented = next;
        }
        Ok(points)
    }

    #[implements("FR-877-AC-20", "FR-877-AC-21")]
    fn mixed_outcomes(
        &mut self,
        point: &Position,
        tied: &[&Identity],
        source: bool,
        probability: &Rational,
    ) -> Result<Vec<(Rational, Position)>, Error> {
        if !source && matches!(point.phase, Measure::Complete | Measure::Censored) {
            return Ok(vec![(
                self.meter.copy(probability)?,
                self.position_copy(point)?,
            )]);
        }
        let workload = matches!(
            self.claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        );
        if !workload && tied.len() > 1 {
            return Ok(vec![(
                self.meter.copy(probability)?,
                Position {
                    pending: copy_identities(tied.iter().copied(), self.meter)?,
                    ..self.position_copy(point)?
                },
            )]);
        }
        let mut orders = Vec::new();
        if workload {
            let weighted = weigh(self.system, self.claim, tied.iter().copied(), self.meter)?;
            weighted_orderings(
                &weighted,
                probability,
                &mut orders,
                self.limits.edges,
                self.meter,
            )?;
        } else {
            let mut order = Vec::new();
            self.meter.kernel(crate::certificate::exact_ops::growth(
                &mut order,
                tied.len(),
                self.meter,
            ))?;
            order.extend_from_slice(tied);
            orders.push((order, self.meter.copy(probability)?));
        }
        let mut out = Vec::new();
        for (order, share) in orders {
            for (branch, target) in self.mixed_fire(point, &order, source)? {
                out.push((self.meter.mul(&share, &branch)?, target));
            }
        }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
    fn expand_mixed_inner(
        &mut self,
        graph: &mut Network,
        indices: &mut BTreeMap<ProbabilityProductKey, usize>,
        at: usize,
        source: bool,
        locks: &BTreeSet<Vec<u8>>,
        temporary: &mut u64,
    ) -> Result<bool, Error> {
        let current = self.position_copy(graph.positions.get(at).ok_or(Error::Malformed)?)?;
        if !current.pending.is_empty() {
            let values =
                self.representative(&current.region, &self.caps_for(current.phase, source))?;
            let concrete = TimedState::new(
                current.state.clone(),
                ClockValuation::new(
                    copies(self.meter, &values[..self.caps.len()])?,
                    self.meter.bounds(),
                    self.meter.storage(),
                )
                .map_err(|stop| self.meter.stop_error(stop))?,
            );
            let enabled = digital_enabled_actions(
                self.system,
                self.timed,
                &concrete,
                self.claim,
                self.meter,
            )?;
            for identity in &current.pending {
                if !enabled.iter().any(|action| action.identity == *identity) {
                    continue;
                }
                let mut edges = Vec::new();
                for (probability, mut post) in self.mixed_fire(
                    &Position {
                        pending: Vec::new(),
                        ..self.position_copy(&current)?
                    },
                    &[identity],
                    source,
                )? {
                    let values =
                        self.representative(&post.region, &self.caps_for(post.phase, source))?;
                    let concrete = TimedState::new(
                        post.state.clone(),
                        ClockValuation::new(
                            copies(self.meter, &values[..self.caps.len()])?,
                            self.meter.bounds(),
                            self.meter.storage(),
                        )
                        .map_err(|stop| self.meter.stop_error(stop))?,
                    );
                    let enabled = digital_enabled_actions(
                        self.system,
                        self.timed,
                        &concrete,
                        self.claim,
                        self.meter,
                    )?;
                    let kept = current
                        .pending
                        .iter()
                        .filter(|other| {
                            *other != identity
                                && enabled.iter().any(|action| action.identity == **other)
                        })
                        .collect::<Vec<_>>();
                    post.pending = copy_identities(kept.into_iter(), self.meter)?;
                    if !source && matches!(post.phase, Measure::Complete | Measure::Censored) {
                        post.pending.clear();
                    }
                    let target = self.admit(graph, indices, post, source)?;
                    merge(&mut edges, target, probability, self.meter)?;
                }
                let name = ProductAction::Identity(self.source_schedule(identity, temporary)?);
                self.push(
                    graph,
                    at,
                    Action {
                        name,
                        aliases: Vec::new(),
                        edges,
                        tick: false,
                        positive_targets: BTreeSet::new(),
                    },
                )?;
            }
            return Ok(true);
        }
        let actions = self
            .system
            .actions(&current.state, &mut self.meter.ctx_mut())
            .map_err(|stop| expansion_stop(self.meter, stop))?
            .map_err(|_| Error::Unsupported)?;
        let has_given = actions
            .iter()
            .any(|action| discrete_delay(self.system, &action.identity.operation).is_some());
        let workload = matches!(
            self.claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        );
        if !has_given && !workload {
            return Ok(false);
        }
        admit_workload(self.system, self.claim, &actions)?;
        let mut supports = Vec::new();
        let mut free = Vec::new();
        let mut largest = 0;
        for action in &actions {
            if let Some(support) = discrete_delay(self.system, &action.identity.operation) {
                let mut draws = Vec::new();
                self.meter.kernel(crate::certificate::exact_ops::growth(
                    &mut draws,
                    support.len(),
                    self.meter,
                ))?;
                for (delay, probability) in support {
                    let ticks = time_units(delay, self.scale).ok_or(Error::Unsupported)?;
                    largest = largest.max(ticks);
                    draws.push((ticks, self.meter.copy(probability)?));
                }
                supports.push((&action.identity, draws));
            } else {
                free.push(&action.identity);
            }
        }
        let points = self.mixed_chain(
            &current,
            largest.checked_add(1).ok_or(Error::Unsupported)?,
            source,
            temporary,
        )?;
        let mut given = Vec::new();
        for (identity, support) in supports {
            let mut draws = Vec::new();
            for (time, probability) in support {
                if let Some(at) = points.iter().position(|point| {
                    point.augmented.race_integer() == Some(time) && point.enabled.contains(identity)
                }) {
                    draws.push((
                        time,
                        probability,
                        u32::try_from(at).map_err(|_| Error::Unsupported)?,
                    ));
                }
            }
            let mut sum = self.meter.integer(0)?;
            for (_, probability, _) in &draws {
                sum = self.meter.add(&sum, probability)?;
            }
            if sum.is_zero() {
                continue;
            }
            for (_, probability, _) in &mut draws {
                *probability = self.meter.div(probability, &sum)?;
            }
            given.push((identity, draws));
        }
        let active = free
            .into_iter()
            .map(|identity| {
                let classes = points
                    .iter()
                    .enumerate()
                    .filter(|(_, point)| point.enabled.contains(identity))
                    .map(|(at, _)| u32::try_from(at).map_err(|_| Error::Unsupported))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((identity, classes))
            })
            .collect::<Result<Vec<_>, Error>>()?
            .into_iter()
            .filter(|(_, set)| !set.is_empty())
            .collect::<Vec<_>>();
        let (free, sets): (Vec<_>, Vec<_>) = active.into_iter().unzip();
        let mut assignments = Vec::new();
        let mut held = 0;
        let row_bytes = std::mem::size_of::<Vec<ClassDelta>>()
            .saturating_add(free.len().saturating_mul(std::mem::size_of::<ClassDelta>()));
        let cancel = self.cancel;
        super::super::super::class_race::enumerate_classes_accounted(
            &points
                .iter()
                .map(|point| point.augmented.instant())
                .collect::<Vec<_>>(),
            &sets,
            self.limits.states,
            cancel,
            &mut assignments,
            &mut |count| {
                let bytes = count.saturating_mul(row_bytes);
                if bytes > held {
                    self.mixed_temporary(temporary, bytes - held)?;
                    held = bytes;
                }
                Ok(())
            },
        )?;
        if given.is_empty() && free.is_empty() {
            return self
                .mixed_idle(graph, indices, at, source, locks)
                .map(|()| true);
        }
        let mut per_draw = Vec::new();
        let mut chosen = vec![0; given.len()];
        loop {
            self.work(1)?;
            let mut probability = self.meter.integer(1)?;
            let mut drawn = Vec::new();
            let mut tied_given = Vec::new();
            let mut least: Option<ClassDelta> = None;
            for ((identity, draws), selected) in given.iter().zip(&chosen) {
                let (time, share, steps) = &draws[*selected];
                probability = self.meter.mul(&probability, share)?;
                drawn.push((*identity, *time));
                let class = ClassDelta {
                    steps: *steps,
                    rank: 0,
                };
                least = Some(least.map_or(class, |old| old.min(class)));
                tied_given.push((*identity, class));
            }
            let mut options = Vec::new();
            for assignment in &assignments {
                self.work(1)?;
                let least = assignment
                    .iter()
                    .copied()
                    .fold(least, |old, next| {
                        Some(old.map_or(next, |old| old.min(next)))
                    })
                    .ok_or(Error::Malformed)?;
                let tied = tied_given
                    .iter()
                    .filter(|(_, class)| *class == least)
                    .map(|(identity, _)| *identity)
                    .chain(
                        free.iter()
                            .zip(assignment)
                            .filter(|(_, class)| **class == least)
                            .map(|(identity, _)| *identity),
                    )
                    .collect::<Vec<_>>();
                let point = points
                    .get(usize::try_from(least.steps).map_err(|_| Error::Unsupported)?)
                    .ok_or(Error::Malformed)?;
                let outcomes = self.mixed_outcomes(&point.position, &tied, source, &probability)?;
                let mut edges = Vec::new();
                for (probability, post) in outcomes {
                    let target = self.admit(graph, indices, post, source)?;
                    merge(&mut edges, target, probability, self.meter)?;
                }
                let mut row_given = Vec::new();
                self.meter.kernel(crate::certificate::exact_ops::growth(
                    &mut row_given,
                    drawn.len(),
                    self.meter,
                ))?;
                for (identity, time) in &drawn {
                    row_given.push((copy_scheduled(identity, self.meter)?, *time));
                }
                let mut row_free = Vec::new();
                self.meter.kernel(crate::certificate::exact_ops::growth(
                    &mut row_free,
                    free.len(),
                    self.meter,
                ))?;
                for (identity, class) in free.iter().zip(assignment) {
                    row_free.push((
                        copy_scheduled(identity, self.meter)?,
                        FreeDelay::Class(*class),
                    ));
                }
                let row = FreeDelayRow {
                    given: row_given,
                    free: row_free,
                };
                let before = *self.storage;
                let result = {
                    let mut admission =
                        crate::probability_certificate::ProbabilityKeyAdmission::new(
                            self.meter,
                            self.storage,
                            self.limits.storage_bytes,
                            self.cancel,
                        );
                    super::super::super::source_action::free_delays(
                        self.system,
                        &[row],
                        filament_semantic_value::identity_limits::IdentityLimits {
                            input_bytes: self.limits.bytes,
                        },
                        &admission.meter().ctx(),
                    )
                    .map_err(|error| admission.refusal(error))
                };
                if result.is_err() {
                    *temporary = temporary.saturating_add(self.storage.saturating_sub(before));
                }
                let name = result?;
                self.mixed_temporary(
                    temporary,
                    edges
                        .len()
                        .saturating_mul(80)
                        .saturating_add(std::mem::size_of::<Row>()),
                )?;
                options.push(Row { name, edges });
            }
            per_draw.push(options);
            let Some(at) = (0..chosen.len())
                .rev()
                .find(|at| chosen[*at] + 1 < given[*at].1.len())
            else {
                break;
            };
            chosen[at] += 1;
            chosen[at + 1..].fill(0);
        }
        if per_draw.iter().any(Vec::is_empty) {
            return Err(Error::Malformed);
        }
        if free.is_empty() {
            let mut edges = Vec::new();
            for options in &per_draw {
                let [row] = options.as_slice() else {
                    return Err(Error::Malformed);
                };
                for (target, probability) in &row.edges {
                    merge(
                        &mut edges,
                        *target,
                        self.meter.copy(probability)?,
                        self.meter,
                    )?;
                }
            }
            let mut mass = self.meter.integer(0)?;
            for (_, probability) in &edges {
                mass = self.meter.add(&mass, probability)?;
            }
            if mass != self.meter.integer(1)? {
                return Err(Error::Malformed);
            }
            self.retain(
                given
                    .len()
                    .saturating_mul(std::mem::size_of::<ProductAction>()),
            )?;
            let mut aliases = Vec::with_capacity(given.len());
            for (identity, _) in &given {
                aliases.push(ProductAction::Identity(
                    self.source_schedule(identity, temporary)?,
                ));
            }
            if aliases.is_empty() {
                return Err(Error::Malformed);
            }
            let name = aliases.remove(0);
            // Name itself participates in matching, so the first admitted
            // label need not be deep-cloned into the additional aliases.
            self.push(
                graph,
                at,
                Action {
                    name,
                    edges,
                    aliases,
                    tick: false,
                    positive_targets: BTreeSet::new(),
                },
            )?;
        } else {
            for options in per_draw {
                for Row { name, edges } in options {
                    self.push(
                        graph,
                        at,
                        Action {
                            name,
                            edges,
                            aliases: Vec::new(),
                            tick: false,
                            positive_targets: BTreeSet::new(),
                        },
                    )?;
                }
            }
        }
        Ok(true)
    }

    #[implements("FR-877-AC-21")]
    fn mixed_idle(
        &mut self,
        graph: &mut Network,
        indices: &mut BTreeMap<ProbabilityProductKey, usize>,
        at: usize,
        source: bool,
        locks: &BTreeSet<Vec<u8>>,
    ) -> Result<(), Error> {
        let current = self.position_copy(&graph.positions[at])?;
        let values = self.representative(&current.region, &self.caps_for(current.phase, source))?;
        let concrete = TimedState::new(
            current.state.clone(),
            ClockValuation::new(
                copies(self.meter, &values[..self.caps.len()])?,
                self.meter.bounds(),
                self.meter.storage(),
            )
            .map_err(|stop| self.meter.stop_error(stop))?,
        );
        let unbounded = self
            .timed
            .admissible_delays(&concrete, &mut self.meter.ctx_mut())
            .map_err(|stop| timed_stop_error(self.meter, stop))?
            .upper()
            .is_none();
        if (source && unbounded)
            || (!source && (unbounded || locks.contains(&self.model_projection(&current)?)))
        {
            let target = self.admit(
                graph,
                indices,
                Position {
                    tail: true,
                    ..current
                },
                source,
            )?;
            self.push(
                graph,
                at,
                Action {
                    name: ProductAction::EnterIdleTail,
                    aliases: Vec::new(),
                    edges: vec![(target, self.meter.integer(1)?)],
                    tick: false,
                    positive_targets: BTreeSet::new(),
                },
            )?;
        }
        Ok(())
    }
}

struct Group {
    probability: Rational,
    choices: Vec<usize>,
}

#[implements("FR-921-AC-34")]
fn groups(actions: &[Action], meter: &ProbabilityCheck<'_>) -> Result<Option<Vec<Group>>, Error> {
    if !actions
        .iter()
        .any(|action| matches!(action.name, ProductAction::FreeDelays(_)))
    {
        return Ok(None);
    }
    let mut rows: BTreeMap<Vec<u64>, Group> = BTreeMap::new();
    for (at, action) in actions.iter().enumerate() {
        let ProductAction::FreeDelays(body) = &action.name else {
            return Err(Error::Malformed);
        };
        let [row] = body.as_slice() else {
            return Err(Error::Malformed);
        };
        let vector = row
            .given
            .iter()
            .map(|(_, delay)| *delay)
            .collect::<Vec<_>>();
        let probability = mass(&action.edges, meter)?;
        if !is_positive(&probability) {
            return Err(Error::Malformed);
        }
        if let Some(group) = rows.get_mut(&vector) {
            if group.probability != probability {
                return Err(Error::Malformed);
            }
            group.choices.push(at);
        } else {
            rows.insert(
                vector,
                Group {
                    probability,
                    choices: vec![at],
                },
            );
        }
    }
    let mut total = meter.integer(0)?;
    for group in rows.values() {
        total = meter.add(&total, &group.probability)?;
    }
    if total != meter.integer(1)? {
        return Err(Error::Malformed);
    }
    Ok(Some(rows.into_values().collect()))
}

#[implements("FR-877-AC-19", "FR-877-AC-22")]
pub(super) fn residual_choice(actions: &[Action]) -> bool {
    if !actions
        .iter()
        .all(|action| matches!(&action.name, ProductAction::FreeDelays(rows) if rows.len() == 1))
    {
        return actions.len() > 1;
    }
    let mut seen = BTreeSet::new();
    actions.iter().any(|action| {
        let ProductAction::FreeDelays(rows) = &action.name else {
            return true;
        };
        !seen.insert(
            rows[0]
                .given
                .iter()
                .map(|(_, delay)| *delay)
                .collect::<Vec<_>>(),
        )
    })
}

/// Original public positions remain the only fresh source-controller seeds.
/// Private row nodes deliberately carry their parent's key and projection.
#[implements("FR-877-AC-21")]
pub(super) fn public_states(graph: &Network) -> BTreeSet<usize> {
    let mut keys = BTreeSet::new();
    graph
        .keys
        .iter()
        .enumerate()
        .filter_map(|(at, key)| keys.insert(key).then_some(at))
        .collect()
}

/// Lift rows into independent, private after-given nodes. Each row option is
/// normalized by its own p(g) before any component or exit calculation.
#[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22", "FR-921-AC-34")]
#[implements("FR-203-AC-27")]
pub(super) fn evaluation(
    ctx: &mut Context<'_, '_, '_, '_>,
    public: &Network,
) -> Result<Option<Network>, Error> {
    if !public.actions.iter().any(|actions| {
        actions
            .iter()
            .any(|action| matches!(action.name, ProductAction::FreeDelays(_)))
    }) {
        return Ok(None);
    }
    ctx.retain(
        public
            .positions
            .len()
            .saturating_mul(std::mem::size_of::<Position>())
            .saturating_add(
                public
                    .initials
                    .len()
                    .saturating_mul(std::mem::size_of::<usize>()),
            )
            .saturating_add(
                public
                    .initial_states
                    .iter()
                    .map(|initial| {
                        std::mem::size_of::<TimedState>().saturating_add(
                            initial
                                .clocks()
                                .values()
                                .len()
                                .saturating_mul(std::mem::size_of::<Rational>()),
                        )
                    })
                    .fold(0_usize, usize::saturating_add),
            )
            .saturating_add(
                public
                    .actions
                    .iter()
                    .flatten()
                    .map(|action| action.edges.len().saturating_mul(80))
                    .fold(0_usize, usize::saturating_add),
            ),
    )?;
    let mut graph = copy_network(ctx, public)?;
    for (owner, actions) in public.actions.iter().enumerate() {
        let Some(groups) = groups(actions, ctx.meter)? else {
            continue;
        };
        let mut root = Vec::new();
        for group in groups {
            ctx.work(group.choices.len())?;
            if graph.positions.len() >= ctx.limits.states {
                return Err(exceeded(
                    ProbabilityDocumentLimit::States,
                    u64::try_from(ctx.limits.states).unwrap_or(u64::MAX),
                    u64::try_from(graph.positions.len().saturating_add(1)).unwrap_or(u64::MAX),
                ));
            }
            let node = graph.positions.len();
            let mut choices = Vec::new();
            for selected in group.choices {
                let mut action = copy_action(&actions[selected], ctx.meter)?;
                for (_, probability) in &mut action.edges {
                    *probability = ctx.meter.div(probability, &group.probability)?;
                    ctx.scalar(probability)?;
                }
                if mass(&action.edges, ctx.meter)? != ctx.meter.integer(1)? {
                    return Err(Error::Malformed);
                }
                choices.push(action);
            }
            ctx.retain(
                public.keys[owner]
                    .as_bytes()
                    .len()
                    .saturating_add(std::mem::size_of::<Position>())
                    .saturating_add(
                        choices
                            .iter()
                            .map(|action| {
                                std::mem::size_of::<Action>()
                                    .saturating_add(action.edges.len().saturating_mul(80))
                            })
                            .fold(0_usize, usize::saturating_add),
                    ),
            )?;
            graph
                .positions
                .push(ctx.position_copy(&public.positions[owner])?);
            graph.keys.push(public.keys[owner].clone());
            graph.rewards.push(None);
            graph.actions.push(choices);
            root.push((node, group.probability));
        }
        graph.actions[owner] = vec![Action {
            name: ProductAction::TerminalStutter,
            aliases: Vec::new(),
            edges: root,
            tick: false,
            positive_targets: BTreeSet::new(),
        }];
    }
    Ok(Some(graph))
}

/// A bounded copy of a whole network, before its rows are lifted.
fn copy_network(ctx: &Context<'_, '_, '_, '_>, public: &Network) -> Result<Network, Error> {
    let meter = ctx.meter;
    let mut positions = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut positions,
        public.positions.len(),
        meter,
    ))?;
    for position in &public.positions {
        positions.push(ctx.position_copy(position)?);
    }
    let mut actions = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut actions,
        public.actions.len(),
        meter,
    ))?;
    for row in &public.actions {
        let mut copied = Vec::new();
        meter.kernel(crate::certificate::exact_ops::growth(
            &mut copied,
            row.len(),
            meter,
        ))?;
        for action in row {
            copied.push(copy_action(action, meter)?);
        }
        actions.push(copied);
    }
    let mut rewards = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut rewards,
        public.rewards.len(),
        meter,
    ))?;
    for reward in &public.rewards {
        rewards.push(match reward {
            Some((value, within)) => Some((meter.copy(value)?, *within)),
            None => None,
        });
    }
    Ok(Network {
        initials: public.initials.clone(),
        initial_states: public.initial_states.clone(),
        positions,
        keys: public.keys.clone(),
        actions,
        rewards,
    })
}

#[implements("FR-877-AC-21")]
pub(super) fn attaining_actions(
    ctx: &mut Context<'_, '_, '_, '_>,
    actions: &[Action],
    values: &[Rational],
    maximum: bool,
    value: &Rational,
) -> Result<Vec<usize>, Error> {
    let Some(groups) = groups(actions, ctx.meter)? else {
        let mut out = Vec::new();
        for (at, action) in actions.iter().enumerate() {
            if ctx.expected(&action.edges, values)? == *value {
                out.push(at);
            }
        }
        return Ok(out);
    };
    let mut sum = ctx.meter.integer(0)?;
    let mut chosen = Vec::new();
    for group in groups {
        let mut each = Vec::new();
        for at in group.choices {
            each.push((at, ctx.expected(&actions[at].edges, values)?));
        }
        let mut best: Option<Rational> = None;
        for (_, value) in &each {
            best = Some(match best {
                None => ctx.meter.copy(value)?,
                Some(held) if maximum => ctx.meter.max(&held, value)?,
                Some(held) => ctx.meter.min(&held, value)?,
            });
        }
        let best = best.ok_or(Error::Malformed)?;
        sum = ctx.meter.add(&sum, &best)?;
        chosen.extend(
            each.into_iter()
                .filter_map(|(at, value)| (value == best).then_some(at)),
        );
    }
    Ok(if sum == *value { chosen } else { Vec::new() })
}

#[implements("FR-921-AC-34")]
pub(super) fn private_values(
    ctx: &mut Context<'_, '_, '_, '_>,
    graph: &Quotient,
    values: &mut [Rational],
    maximum: bool,
) -> Result<(), Error> {
    let mut known = graph
        .nodes
        .iter()
        .map(|node| node.reward.is_some() || !node.members.is_empty())
        .collect::<Vec<_>>();
    loop {
        let mut advanced = false;
        for (at, node) in graph.nodes.iter().enumerate() {
            if known[at]
                || !node.choices.iter().all(|choice| {
                    choice
                        .edges
                        .iter()
                        .all(|(to, probability)| probability.is_zero() || known[*to])
                })
            {
                continue;
            }
            let mut best: Option<Rational> = None;
            for choice in &node.choices {
                let value = ctx.expected(&choice.edges, values)?;
                best = Some(match best {
                    None => value,
                    Some(held) if maximum => ctx.meter.max(&held, &value)?,
                    Some(held) => ctx.meter.min(&held, &value)?,
                });
            }
            values[at] = best.ok_or(Error::Malformed)?;
            known[at] = true;
            advanced = true;
        }
        if known.iter().all(|known| *known) {
            return Ok(());
        }
        if !advanced {
            return Err(Error::Unsupported);
        }
    }
}

/// Assemble one offered whole policy after, and only after, its complete
/// row support has been matched to independently reconstructed alternatives.
#[implements("FR-921-AC-35")]
pub(super) fn selected_action(
    ctx: &mut Context<'_, '_, '_, '_>,
    actions: &[Action],
    offered: &ProductAction,
) -> Result<Action, Error> {
    let Some(groups) = groups(actions, ctx.meter)? else {
        let mut selected: Option<&Action> = None;
        for action in actions {
            ctx.work(1)?;
            if action.name == *offered || action.aliases.contains(offered) {
                if selected.is_some_and(|first| first.edges != action.edges) {
                    return Err(Error::Malformed);
                }
                selected = Some(action);
            }
        }
        let selected = selected.ok_or(Error::Malformed)?;
        return copy_action(selected, ctx.meter);
    };
    let ProductAction::FreeDelays(rows) = offered else {
        return Err(Error::Malformed);
    };
    if rows.len() != groups.len() {
        return Err(Error::Malformed);
    }
    let mut previous = None;
    let mut offered_rows = BTreeMap::new();
    for row in rows {
        let vector = row
            .given
            .iter()
            .map(|(_, delay)| *delay)
            .collect::<Vec<_>>();
        if previous
            .as_ref()
            .is_some_and(|previous| previous >= &vector)
        {
            return Err(Error::Malformed);
        }
        previous = Some(vector.clone());
        if offered_rows.insert(vector, row).is_some() {
            return Err(Error::Malformed);
        }
    }
    let mut edges = Vec::new();
    for group in groups {
        let ProductAction::FreeDelays(first) = &actions[group.choices[0]].name else {
            return Err(Error::Malformed);
        };
        let vector = first[0]
            .given
            .iter()
            .map(|(_, delay)| *delay)
            .collect::<Vec<_>>();
        let row = offered_rows.get(&vector).ok_or(Error::Malformed)?;
        let name = ProductAction::FreeDelays(vec![(**row).clone()]);
        let mut selected: Option<&Action> = None;
        for at in group.choices {
            ctx.work(1)?;
            if actions[at].name == name {
                if selected.is_some_and(|first| first.edges != actions[at].edges) {
                    return Err(Error::Malformed);
                }
                selected = Some(&actions[at]);
            }
        }
        let selected = selected.ok_or(Error::Malformed)?;
        for (target, probability) in &selected.edges {
            merge(&mut edges, *target, ctx.meter.copy(probability)?, ctx.meter)?;
        }
    }
    if mass(&edges, ctx.meter)? != ctx.meter.integer(1)? {
        return Err(Error::Malformed);
    }
    Ok(Action {
        name: offered.clone(),
        aliases: Vec::new(),
        edges,
        tick: false,
        positive_targets: BTreeSet::new(),
    })
}

#[implements("FR-203-AC-27", "FR-877-AC-21", "FR-877-AC-22", "FR-921-AC-35")]
#[allow(clippy::too_many_arguments)]
pub(super) fn replay_policy(
    ctx: &mut Context<'_, '_, '_, '_>,
    graph: &Network,
    quotient: &Quotient,
    root: usize,
    witness: &crate::ProbabilisticCounterexample,
    document: &ProbabilityCertificateDocument,
    maximum: bool,
) -> Result<crate::ProbabilityWitnessReplay, crate::ProbabilityWitnessError> {
    use crate::{
        ProbabilisticSchedulerChoice, ProbabilityWitnessError as WError,
        ProbabilityWitnessReplay as Replay,
    };
    let keys = graph
        .keys
        .iter()
        .enumerate()
        .map(|(at, key)| (key, at))
        .collect::<BTreeMap<_, _>>();
    let mut offered = BTreeMap::new();
    let mut previous = None;
    for (key, choice) in &witness.scheduler {
        ctx.work(1)?;
        if previous.is_some_and(|previous| previous >= key) {
            return Err(WError::Refused);
        }
        previous = Some(key);
        let ProbabilisticSchedulerChoice::Deterministic(action) = choice else {
            return Err(WError::Refused);
        };
        let owner = *keys.get(key).ok_or(WError::Refused)?;
        if graph.rewards[owner].is_some() || offered.insert(owner, action).is_some() {
            return Err(WError::Refused);
        }
    }
    let mut reached = BTreeSet::from([root]);
    let mut pending = vec![root];
    let mut selected = BTreeMap::new();
    let mut summaries = BTreeSet::new();
    while let Some(at) = pending.pop() {
        ctx.work(1)?;
        if graph.rewards[at].is_some() {
            continue;
        }
        let Some(action) = offered.get(&at) else {
            let group = *quotient.of.get(at).ok_or(WError::Refused)?;
            let valid = graph.positions[at].phase == Measure::Inactive
                && !quotient.nodes[group].activated
                && quotient.nodes[group]
                    .choices
                    .iter()
                    .any(|choice| choice.recipe.is_none());
            if !valid {
                return Err(WError::Refused);
            }
            summaries.insert(at);
            continue;
        };
        let kernel = selected_action(ctx, &graph.actions[at], action)?;
        for (target, probability) in &kernel.edges {
            if !probability.is_zero() && reached.insert(*target) {
                pending.push(*target);
            }
        }
        selected.insert(at, kernel);
    }
    if selected.len() != offered.len() {
        return Err(WError::Refused);
    }
    let mut nodes = Vec::new();
    for (at, position) in graph.positions.iter().enumerate() {
        let reward = if summaries.contains(&at) {
            Some(ctx.meter.integer(0)?)
        } else {
            graph.rewards[at]
                .as_ref()
                .map(|reward| ctx.meter.copy(&reward.0))
                .transpose()?
        };
        let choices = match selected.get(&at) {
            Some(action) => vec![QuotientChoice {
                edges: copy_distribution(&action.edges, ctx.meter)?,
                recipe: None,
            }],
            None => Vec::new(),
        };
        nodes.push(QuotientNode {
            members: vec![at],
            reward,
            choices,
            activated: position.phase != Measure::Inactive,
        });
    }
    let induced = Quotient {
        initials: vec![root],
        of: (0..nodes.len()).collect(),
        nodes,
    };
    let policy = vec![0; induced.nodes.len()];
    let meter = ctx.meter;
    let values = match solve(ctx, &induced, &policy, &reached, |_, node| {
        match &node.reward {
            Some(reward) => meter.copy(reward),
            None => meter.integer(0),
        }
    }) {
        Ok(values) => values,
        Err(Error::Unsupported) => return Ok(Replay::Parity),
        Err(error) => return Err(error.into()),
    };
    let mut named = BTreeMap::new();
    for row in &document.values {
        named.insert(row.state.clone(), meter.copy(&row.value)?);
    }
    if named.len() != document.values.len()
        || named.len() != reached.len()
        || reached
            .iter()
            .any(|at| named.get(&graph.keys[*at]) != Some(&values[*at]))
    {
        return Ok(Replay::Parity);
    }
    let targets = reached
        .iter()
        .filter(|at| graph.rewards[**at].as_ref().is_some_and(|reward| reward.1))
        .map(|at| graph.keys[*at].clone())
        .collect::<BTreeSet<_>>();
    if targets != document.targets.iter().cloned().collect::<BTreeSet<_>>()
        || targets.len() != document.targets.len()
    {
        return Ok(Replay::Parity);
    }
    let activation = solve(ctx, &induced, &policy, &reached, |_, node| {
        if node.activated {
            meter.integer(1)
        } else {
            meter.integer(0)
        }
    })?;
    if if maximum {
        is_negative(&values[root]) || activation[root].is_zero()
    } else {
        !is_negative(&values[root])
    } {
        return Ok(Replay::Parity);
    }
    let violating = solve(ctx, &induced, &policy, &reached, |_, node| {
        if node.members.first().is_some_and(|member| {
            graph.positions[*member].phase != Measure::Inactive
                && graph.rewards[*member]
                    .as_ref()
                    .is_some_and(|reward| reward.1 == maximum)
        }) {
            meter.integer(1)
        } else {
            meter.integer(0)
        }
    })?;
    Ok(Replay::Reproduced(Box::new(
        crate::ReproducedProbabilityWitness::reproduced(
            crate::probability_certificate::witness::copy_evidence(witness, ctx.system, meter)?,
            meter.copy(&violating[root])?,
        ),
    )))
}

/// Price the complete offered finite public prefix tree under one full,
/// independently checked mixed policy, then replay its exact source runs.
#[implements("FR-203-AC-27", "FR-877-AC-20", "FR-877-AC-22", "FR-921-AC-35")]
pub(super) fn replay_paths(
    ctx: &mut Context<'_, '_, '_, '_>,
    graph: &Network,
    root: usize,
    witness: &crate::ProbabilisticCounterexample,
    scheduler: &BTreeMap<usize, &ProductAction>,
) -> Result<crate::ProbabilityWitnessReplay, crate::ProbabilityWitnessError> {
    use crate::{ProbabilityWitnessError as WError, ProbabilityWitnessReplay as Replay};
    let keys = graph
        .keys
        .iter()
        .enumerate()
        .map(|(at, key)| (key, at))
        .collect::<BTreeMap<_, _>>();
    let mut pending = vec![(
        root,
        (0..witness.paths.len())
            .map(|path| (path, 0_usize))
            .collect::<Vec<_>>(),
        ctx.meter.integer(1)?,
    )];
    let mut used = BTreeSet::new();
    let mut value = ctx.meter.integer(0)?;
    let mut activation = ctx.meter.integer(0)?;
    let mut violating = ctx.meter.integer(0)?;
    let maximum = matches!(ctx.query()?.bound, Bound::AtLeast(_));
    while let Some((at, paths, mass)) = pending.pop() {
        ctx.work(paths.len())?;
        if let Some((reward, within)) = &graph.rewards[at] {
            if paths.len() != 1
                || paths
                    .iter()
                    .any(|(path, offset)| *offset != witness.paths[*path].steps.len())
            {
                return Ok(Replay::Parity);
            }
            value = ctx.meter.add(&value, &ctx.meter.mul(&mass, reward)?)?;
            if graph.positions[at].phase != Measure::Inactive {
                activation = ctx.meter.add(&activation, &mass)?;
                if *within == maximum {
                    violating = ctx.meter.add(&violating, &mass)?;
                }
            }
            ctx.scalar(&value)?;
            ctx.scalar(&activation)?;
            ctx.scalar(&violating)?;
            continue;
        }
        let offered = *scheduler.get(&at).ok_or(WError::Refused)?;
        let kernel = selected_action(ctx, &graph.actions[at], offered)?;
        used.insert(at);
        let mut children: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        for (path, offset) in paths {
            let Some(step) = witness.paths[path].steps.get(offset) else {
                return Ok(Replay::Parity);
            };
            if step.choice != *offered && !kernel.aliases.contains(&step.choice) {
                return Ok(Replay::Parity);
            }
            let Some(target) = keys.get(&step.post_key).copied() else {
                return Ok(Replay::Parity);
            };
            if !kernel
                .edges
                .iter()
                .any(|(to, probability)| *to == target && is_positive(probability))
            {
                return Ok(Replay::Parity);
            }
            children.entry(target).or_default().push((path, offset + 1));
        }
        for (target, probability) in &kernel.edges {
            if probability.is_zero() {
                continue;
            }
            let Some(paths) = children.remove(target) else {
                return Ok(Replay::Parity);
            };
            pending.push((*target, paths, ctx.meter.mul(&mass, probability)?));
        }
        if !children.is_empty() {
            return Ok(Replay::Parity);
        }
    }
    if used.len() != scheduler.len() {
        return Err(WError::Refused);
    }
    if if maximum {
        is_negative(&value) || activation.is_zero()
    } else {
        !is_negative(&value)
    } {
        return Ok(Replay::Parity);
    }
    let parts = u64::try_from(ctx.timed.places().len())
        .ok()
        .and_then(|clocks| clocks.checked_add(2))
        .ok_or(WError::Refused)?;
    let grid = ctx.scale.checked_mul(parts).ok_or(WError::Refused)?;
    let bound = ctx.window.checked_mul(parts).ok_or(WError::Refused)?;
    let subject = super::super::super::run::RunSubject {
        system: ctx.system,
        timed: ctx.timed,
        claim: ctx.claim,
        binding: ctx.binding.as_ref(),
        activation_binding: None,
        route: ctx.route,
        grid,
        bound,
        window_horizon: None,
        steps: None,
    };
    let kept = (0..witness.paths.len()).collect::<Vec<_>>();
    if !super::super::super::run::paths_run(&subject, witness, &kept, ctx.cancel, ctx.meter)? {
        return Ok(Replay::Parity);
    }
    Ok(Replay::Reproduced(Box::new(
        crate::ReproducedProbabilityWitness::reproduced(
            crate::probability_certificate::witness::copy_evidence(witness, ctx.system, ctx.meter)?,
            violating,
        ),
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-921-AC-29", "FR-921-AC-35")]
    fn multiple_public_expansions_retain_large_labels_under_the_storage_cap() {
        use crate::{timed_hand_models::every, timed_world};

        let given = format!("given{}", "g".repeat(8_192));
        let free = format!("free{}", "f".repeat(8_192));
        let mut document: serde_json::Value = serde_json::from_slice(&timed_world::document(
            &["x"],
            &[(&given, &["phase", "x"]), (&free, &["phase", "x"])],
        ))
        .expect("the concrete timed package");
        // The singleton argument stays typed in every label. Long concrete
        // operation identities make retained labels dominate state keys.
        let mut tag = document["types"][0].clone();
        tag["identity"] = json!(timed_world::ident("Tag"));
        tag["displayName"] = json!("Tag");
        for (at, keyword) in ["min", "max"].iter().enumerate() {
            tag["constraints"][at]["identity"] =
                json!(timed_world::ident(&format!("Tag/{keyword}")));
            tag["constraints"][at]["operands"]["value"] = json!("7");
        }
        for operation in document["types"][1]["operations"]
            .as_array_mut()
            .expect("operations")
        {
            let mut parameter = timed_world::wire_field("tag", &timed_world::ident("Tag"));
            parameter["identity"] = json!(format!(
                "{}/tag",
                operation["identity"].as_str().expect("identity")
            ));
            operation["params"] = json!([parameter]);
        }
        document["types"].as_array_mut().expect("types").push(tag);
        let claim_text = every("Labels", "quantile 0.5 of (elapsed from holds(c.phase = 0) until holds(c.phase = 3) within 4 ms) <= 3 ms");
        let world = timed_world::world(
            &serde_json::to_vec(&document).expect("package bytes"),
            crate::timed_hand_models::PROFILES,
            &format!("{}\n\
                pre Given using v on M::Call::{given} {{ self.phase < 3 }}\n\
                post GivenNext using v on M::Call::{given} {{ self.phase = pre(self.phase) + 1 and self.x = 0 ms }}\n\
                delay M::Call::{given} ~ discrete {{ 1 ms: 1 }};\n\
                pre Free using v on M::Call::{free} {{ self.phase < 3 }}\n\
                post FreeNext using v on M::Call::{free} {{ self.phase = pre(self.phase) + 1 and self.x = 0 ms }}\n\
                time invariant Waiting when {{ self.phase < 3 }} {{ self.x <= 1 ms }}\n\
                {claim_text}", timed_world::DENSE),
        );
        let system = world.system();
        let claim = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Labels")
            .expect("the checked quantile");
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
        let model_bounds = ProbabilityBounds::new(&limits, &cancel);
        let model_check = ProbabilityCheck::start(&model_bounds);
        let timed = TimedSystem::new(&system, &claim.subject().alias, &model_check.ctx())
            .expect("timed model");
        let scale =
            certificate_scale(&system, &timed, claim, TimedProbabilityRoute::Region).expect("LCD");
        let delays = super::super::super::super::admission::delays_of(&system, claim)
            .expect("the admitted delay families");
        assert_eq!(delays, DelayClass::Mixed);
        let run = |storage_bytes| {
            let limits = ProbabilityDocumentLimits {
                storage_bytes,
                ..limits
            };
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 0;
            let mut ctx = Context {
                system: &system,
                timed: &timed,
                query: Some(super::super::super::query(claim).expect("query")),
                claim,
                binding: claim_binding(&system, claim, meter.bounds(), meter.storage())
                    .expect("binding")
                    .map(|b| b.reference),
                scale,
                route: TimedProbabilityRoute::Region,
                delays,
                caps: place_caps(&timed, scale).expect("caps"),
                source_clock_identities: Vec::new(),
                window: 4 * scale,
                threshold: 3 * scale,
                threshold_negative: false,
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
                edges: 0,
            };
            let result = ctx.enumerate(true, &BTreeSet::new());
            (result, storage)
        };
        let (ample, retained) = run(limits.storage_bytes);
        let graph = ample.expect("ample storage admits the same concrete source");
        assert!(
            graph.positions.len() >= 4,
            "several public states retain labels"
        );
        let live_label_bytes = graph
            .actions
            .iter()
            .flatten()
            .map(|action| {
                std::iter::once(&action.name)
                    .chain(&action.aliases)
                    .map(|name| {
                        u64::try_from(name.to_bytes().expect("canonical label").len())
                            .expect("label size")
                    })
                    .sum::<u64>()
            })
            .sum::<u64>();
        assert!(live_label_bytes > 16_384);
        assert!(
            retained >= live_label_bytes,
            "live labels need retained storage: {retained} < {live_label_bytes}"
        );
        let (small, _) = run(live_label_bytes - 1);
        assert!(
            matches!(
                small,
                Err(Error::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    ..
                })
            ),
            "deep live labels cannot be refunded as transient codec scratch"
        );
    }

    #[test]
    #[trace("FR-921-AC-34")]
    fn three_given_groups_keep_nine_private_row_choices_instead_of_27_functions() {
        use crate::timed_hand_models::{every, skew};

        let world = skew(&every(
            "Rows",
            "quantile 0.5 of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) <= 1 ms",
        ));
        let system = world.system();
        let claim = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Rows")
            .expect("the checked quantile");
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
        let route = TimedProbabilityRoute::Region;
        let model_bounds = ProbabilityBounds::new(&limits, &cancel);
        let model_check = ProbabilityCheck::start(&model_bounds);
        let timed = TimedSystem::new(&system, &claim.subject().alias, &model_check.ctx())
            .expect("the timed hand model");
        let scale = certificate_scale(&system, &timed, claim, route).expect("exact LCD");
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let (mut ctx, source, _) = build(
            &system,
            &timed,
            claim,
            scale,
            route,
            limits,
            &cancel,
            meter,
            &mut storage,
        )
        .expect("the independent checker context");
        let ratio = |n: i64, d: i64| fixture_rational(n, d);
        let key = |name: &str| {
            ProbabilityProductKey::from_canonical_bytes(
                canonical_json(&json!(name)).expect("canonical public test key"),
            )
        };
        let mut rows = Vec::new();
        let masses = [ratio(1, 2), ratio(1, 3), ratio(1, 6)];
        let conditional = [ratio(1, 4), ratio(1, 2), ratio(3, 4)];
        for (given, mass) in masses.iter().enumerate() {
            for (choice, win) in conditional.iter().enumerate() {
                let a = r#"[{"op":"A"},{"o":"1"},[]]"#;
                let b = r#"[{"op":"B"},{"o":"1"},[]]"#;
                let body = format!(
                    r#"["free-delays",[[[[{a},"{}"]],[[{b},{{"rank":"0","steps":"{choice}"}}]]]]]"#,
                    given + 1,
                );
                rows.push(Action {
                    name: ProductAction::parse(body.as_bytes(), meter.bounds(), meter.storage())
                        .expect("the action fits the bounded route")
                        .expect("one canonical class row"),
                    aliases: Vec::new(),
                    edges: vec![
                        (1, fixture_mul(mass, win)),
                        (
                            2,
                            fixture_mul(mass, &fixture_sub(&fixture_rational(1, 1), win)),
                        ),
                    ],
                    tick: false,
                    positive_targets: BTreeSet::new(),
                });
            }
        }
        let public = Network {
            positions: vec![
                ctx.position_copy(&source.positions[0])
                    .expect("bounded position copy"),
                ctx.position_copy(&source.positions[0])
                    .expect("bounded position copy"),
                ctx.position_copy(&source.positions[0])
                    .expect("bounded position copy"),
            ],
            initials: vec![2, 0],
            initial_states: vec![source.initial_states[0].clone(); 2],
            keys: vec![key("root"), key("win"), key("lose")],
            actions: vec![rows, Vec::new(), Vec::new()],
            rewards: vec![
                None,
                Some((fixture_rational(1, 1), true)),
                Some((fixture_rational(0, 1), false)),
            ],
        };
        // Exactly the public graph plus one node per given group fits. A
        // complete-function construction cannot hide behind a generous cap.
        ctx.limits.states = 6;
        let graph = evaluation(&mut ctx, &public)
            .expect("three normalized private rows fit")
            .expect("free delay rows produce private groups");
        assert_eq!(public.actions[0].len(), 9);
        assert_eq!(graph.positions.len(), 6);
        assert_eq!(graph.initials, public.initials);
        assert_eq!(graph.initial_states.len(), public.initial_states.len());
        for (actual, expected) in graph.initial_states.iter().zip(&public.initial_states) {
            assert_eq!(actual.clocks(), expected.clocks());
            assert_eq!(actual.discrete().anchor(), expected.discrete().anchor());
        }
        assert_eq!(graph.actions[0].len(), 1);
        assert_eq!(graph.actions[3..].iter().map(Vec::len).sum::<usize>(), 9);
        assert_ne!(graph.actions[3..].iter().map(Vec::len).sum::<usize>(), 27);
        assert_eq!(
            graph.actions[0][0].edges,
            vec![
                (3, masses[0].fixture_copy()),
                (4, masses[1].fixture_copy()),
                (5, masses[2].fixture_copy())
            ]
        );
        for (group, choices) in graph.actions[3..].iter().enumerate() {
            assert_eq!(choices.len(), 3);
            assert_eq!(graph.keys[3 + group], public.keys[0]);
            for (choice, win) in choices.iter().zip(&conditional) {
                assert_eq!(
                    choice.edges,
                    vec![
                        (1, win.fixture_copy()),
                        (2, fixture_sub(&fixture_rational(1, 1), win)),
                    ]
                );
                assert_eq!(
                    choice
                        .edges
                        .iter()
                        .fold(fixture_rational(0, 1), |sum, (_, mass)| fixture_add(
                            &sum, mass
                        )),
                    fixture_rational(1, 1)
                );
            }
        }
        assert_eq!(&graph.keys[..3], public.keys.as_slice());
        assert_eq!(public_states(&graph), BTreeSet::from([0, 1, 2]));
    }
}
