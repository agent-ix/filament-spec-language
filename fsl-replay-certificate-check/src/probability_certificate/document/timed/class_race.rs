// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent reconstruction of the symbolic mixed-race rows (FR-204).

use super::*;
use crate::{ClassDelta, FreeDelay, FreeDelayRow, ProductAction};
use fsl_eval::simulation::model::ScheduledIdentity;
use ix_trace_rs::implements;

struct Point {
    region: region::CheckerRegion,
    enabled: Vec<usize>,
}

impl Point {
    fn enables(
        &self,
        identity: &ScheduledIdentity,
        actions: &[fsl_eval::simulation::model::Action],
    ) -> bool {
        self.enabled
            .iter()
            .any(|at| actions[*at].identity == *identity)
    }
}

#[implements("FR-921-AC-29")]
fn region_bytes(coordinates: usize) -> usize {
    // Each region owns its cap array and one (whole, rank, saturated) cell
    // per coordinate. ClockPlace also includes the discriminant of its enum.
    coordinates.saturating_mul(
        std::mem::size_of::<u64>().saturating_add(std::mem::size_of::<crate::ClockPlace>()),
    )
}

#[implements("FR-921-AC-29")]
#[allow(clippy::too_many_arguments)]
fn retain_point(
    out: &mut Vec<Point>,
    region: region::CheckerRegion,
    coordinates: usize,
    action_count: usize,
    storage: &mut u64,
    temporary: &mut u64,
    limits: ProbabilityDocumentLimits,
    enabled: impl FnOnce(&mut Vec<usize>) -> Result<(), ProbabilityDocumentError>,
) -> Result<(), ProbabilityDocumentError> {
    let capacity = if out.len() == out.capacity() {
        out.capacity().saturating_mul(2).max(1)
    } else {
        out.capacity()
    };
    let bytes = capacity
        .saturating_sub(out.capacity())
        .saturating_mul(std::mem::size_of::<Point>())
        .saturating_add(region_bytes(coordinates))
        .saturating_add(action_count.saturating_mul(std::mem::size_of::<usize>()));
    reserve_temporary(storage, temporary, bytes, limits)?;
    // Charge spare slots before geometric growth; enabled identities remain
    // borrowed through indices rather than cloned into every chain point.
    out.reserve_exact(capacity.saturating_sub(out.len()));
    let mut indices = Vec::with_capacity(action_count);
    enabled(&mut indices)?;
    out.push(Point {
        region,
        enabled: indices,
    });
    Ok(())
}

/// The checker's mixed-race expansion. The only shared objects are source
/// semantics and wire labels; the chain and its row enumeration are local.
pub(super) struct Race<'a, 'm> {
    pub(super) run: WorkloadRun<'a, 'm>,
    pub(super) base: u64,
    pub(super) subdivisions: u64,
}

impl Race<'_, '_> {
    /// The clock cells, including active monitor clocks, before a fresh race.
    #[implements("FR-204-AC-11")]
    fn coordinates(
        &self,
        state: &RegionState,
    ) -> Result<(Vec<Rational>, Vec<u64>), ProbabilityDocumentError> {
        let mut values = state.timed.clocks().values().to_vec();
        let mut caps = place_caps(self.run.timed, self.base)?;
        match (self.run.watch, &state.phase) {
            (Watch::Residual { clause, .. }, Phase::Residual(owed)) => {
                for (age, cap) in residual::race_clocks(clause, owed)
                    .ok_or(ProbabilityDocumentError::Malformed)?
                {
                    values.push(age);
                    caps.push(cap);
                }
            }
            (Watch::Source | Watch::Until(_) | Watch::Activation { .. }, _) => {}
            _ => {
                values.push(rational_units(state.elapsed, self.run.scale)?);
                caps.push(self.run.deadline / self.subdivisions + 1);
            }
        }
        Ok((values, caps))
    }

    /// Place a symbolic cell in the graph's representation, after dropping w.
    #[implements("FR-204-AC-11")]
    fn state_in(
        &self,
        start: &RegionState,
        region: &region::CheckerRegion,
    ) -> Result<RegionState, ProbabilityDocumentError> {
        let projected = region
            .without_race_clock()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let model = self.run.caps.len();
        let window = matches!(self.run.watch, Watch::Residual { .. });
        // A window's clocks take the exact values of the region's
        // representative, one more part a unit than it has fraction classes;
        // the others are packed on the grid.
        let exact = if window {
            Some(
                projected
                    .representative(self.base)
                    .ok_or(ProbabilityDocumentError::Malformed)?,
            )
        } else {
            None
        };
        let packed = if window {
            Vec::new()
        } else {
            projected
                .packed(self.subdivisions)
                .ok_or(ProbabilityDocumentError::Unsupported)?
        };
        let clocks = match &exact {
            Some(values) => values
                .get(..model)
                .ok_or(ProbabilityDocumentError::Malformed)?
                .to_vec(),
            None => packed
                .get(..model)
                .ok_or(ProbabilityDocumentError::Malformed)?
                .iter()
                .map(|ticks| rational_units(*ticks, self.run.scale))
                .collect::<Result<Vec<_>, _>>()?,
        };
        let mut state = RegionState {
            timed: TimedState::new(start.timed.discrete().clone(), ClockValuation::new(clocks)),
            elapsed: start.elapsed,
            phase: start.phase.clone(),
            tail: start.tail,
            tied: Vec::new(),
        };
        match (self.run.watch, &start.phase, &exact) {
            (Watch::Residual { clause, .. }, Phase::Residual(owed), Some(values)) => {
                let old = residual::race_clocks(clause, owed)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let ages = values
                    .get(model..)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                state.phase = Phase::Residual(
                    residual::at_race_clocks(
                        clause,
                        owed,
                        &old,
                        ages,
                        state.timed.clocks().values(),
                        self.run.caps,
                        self.base,
                    )
                    .ok_or(ProbabilityDocumentError::Malformed)?,
                );
            }
            _ => {
                if matches!(
                    self.run.watch,
                    Watch::Source | Watch::Until(_) | Watch::Activation { .. }
                ) {
                    return Ok(state);
                }
                let elapsed = *packed
                    .get(model)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let (phase, elapsed) = self.run.watch.delay(
                    self.run.system,
                    self.run.binding,
                    state.timed.discrete(),
                    start.phase.clone(),
                    elapsed,
                    self.run.deadline,
                    self.run.cancel,
                )?;
                state.phase = phase;
                state.elapsed = elapsed;
            }
        }
        Ok(state)
    }

    #[implements("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-29")]
    #[allow(clippy::too_many_arguments)]
    fn chain(
        &self,
        current: &RegionState,
        timer_cap: u64,
        actions: &[fsl_eval::simulation::model::Action],
        meter: &ProbabilityCheck<'_>,
        storage: &mut u64,
        temporary: &mut u64,
    ) -> Result<Vec<Point>, ProbabilityDocumentError> {
        let (mut values, mut caps) = self.coordinates(current)?;
        let coordinates = values.len().saturating_add(1);
        // One successor region is live while the retained prefix owns the
        // preceding regions. Admit this scratch region before constructing it.
        reserve_temporary(
            storage,
            temporary,
            std::mem::size_of::<region::CheckerRegion>().saturating_add(region_bytes(coordinates)),
            self.run.limits,
        )?;
        values.push(zero());
        caps.push(timer_cap);
        let mut region = region::CheckerRegion::from_valuation(&values, &caps, self.base)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut out = Vec::new();
        loop {
            charge_work(meter, self.run.cancel, 1)?;
            if out.len() >= self.run.limits.states {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    bound: u64::try_from(self.run.limits.states).unwrap_or(u64::MAX),
                    actual: u64::try_from(out.len().saturating_add(1)).unwrap_or(u64::MAX),
                });
            }
            let delay = region
                .delay_from(&values, self.base)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let Some(delayed) = self
                .run
                .timed
                .delay(&current.timed, &delay)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?
            else {
                break;
            };
            retain_point(
                &mut out,
                region,
                coordinates,
                actions.len(),
                storage,
                temporary,
                self.run.limits,
                |indices| {
                    let enabled = digital_enabled_actions(
                        self.run.system,
                        self.run.timed,
                        &delayed,
                        self.run.claim,
                        self.run.cancel,
                    )?;
                    for (at, action) in actions.iter().enumerate() {
                        charge_work(
                            meter,
                            self.run.cancel,
                            u64::try_from(enabled.len()).unwrap_or(u64::MAX).max(1),
                        )?;
                        if enabled
                            .iter()
                            .any(|candidate| candidate.identity == action.identity)
                        {
                            indices.push(at);
                        }
                    }
                    Ok(())
                },
            )?;
            let retained = &out
                .last()
                .ok_or(ProbabilityDocumentError::Malformed)?
                .region;
            let next = retained.successor();
            let done = next == *retained;
            if done {
                break;
            }
            region = next;
        }
        Ok(out)
    }

    fn key(&self, state: &RegionState) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        region_key(
            self.run.system,
            self.run.timed,
            self.run.watch.clause(),
            self.run.binding,
            state,
            self.run.caps,
            self.base,
            self.subdivisions,
            self.run.scale,
            self.run.deadline,
        )
    }

    /// Rebuild all drawn vectors and each vector's complete joint-class set.
    #[implements("FR-204-AC-9", "FR-204-AC-11", "FR-923-AC-3", "FR-920-AC-4")]
    pub(super) fn choices(
        &self,
        current: &RegionState,
        actions: &[fsl_eval::simulation::model::Action],
        meter: &ProbabilityCheck<'_>,
        storage: &mut u64,
        reached: &mut BTreeMap<ProbabilityProductKey, RegionState>,
        pending: &mut VecDeque<ProbabilityProductKey>,
    ) -> Result<DigitalWorkloadChoices, ProbabilityDocumentError> {
        let mut temporary = 0_u64;
        let result = self.choices_inner(
            current,
            actions,
            meter,
            storage,
            reached,
            pending,
            &mut temporary,
        );
        *storage = storage.saturating_sub(temporary);
        result
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-204-AC-9", "FR-204-AC-11", "FR-923-AC-3", "FR-920-AC-4")]
    fn choices_inner(
        &self,
        current: &RegionState,
        actions: &[fsl_eval::simulation::model::Action],
        meter: &ProbabilityCheck<'_>,
        storage: &mut u64,
        reached: &mut BTreeMap<ProbabilityProductKey, RegionState>,
        pending: &mut VecDeque<ProbabilityProductKey>,
        temporary: &mut u64,
    ) -> Result<DigitalWorkloadChoices, ProbabilityDocumentError> {
        let mut supports = Vec::new();
        let mut free = Vec::new();
        let mut largest = 0;
        for action in actions {
            if let Some(support) = discrete_delay(self.run.system, &action.identity.operation) {
                let support = support
                    .into_iter()
                    .map(|(delay, weight)| {
                        let ticks = time_units(&delay, self.base)
                            .ok_or(ProbabilityDocumentError::Unsupported)?;
                        largest = largest.max(ticks);
                        Ok((ticks, weight))
                    })
                    .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
                supports.push((action.identity.clone(), support));
            } else {
                free.push(action.identity.clone());
            }
        }
        let points = self.chain(
            current,
            largest
                .checked_add(1)
                .ok_or(ProbabilityDocumentError::Unsupported)?,
            actions,
            meter,
            storage,
            temporary,
        )?;
        if points.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let sets = free
            .iter()
            .map(|identity| {
                points
                    .iter()
                    .enumerate()
                    .filter(|(_, point)| point.enables(identity, actions))
                    .map(|(at, _)| {
                        u32::try_from(at).map_err(|_| ProbabilityDocumentError::Unsupported)
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        // An identity with an empty enabled window does not race.
        let active: Vec<_> = free
            .into_iter()
            .zip(sets)
            .filter(|(_, set)| !set.is_empty())
            .collect();
        let (free, sets): (Vec<_>, Vec<_>) = active.into_iter().unzip();
        let mut given = Vec::new();
        for (identity, support) in supports {
            let mut kept = Vec::new();
            for (delay, weight) in support {
                if let Some(at) = points.iter().position(|point| {
                    point.region.race_integer() == Some(delay) && point.enables(&identity, actions)
                }) {
                    kept.push((
                        delay,
                        weight,
                        u32::try_from(at).map_err(|_| ProbabilityDocumentError::Unsupported)?,
                    ));
                }
            }
            let total = kept
                .iter()
                .fold(zero(), |sum, (_, weight, _)| sum.add(weight));
            if total.is_zero() {
                continue;
            }
            for (_, weight, _) in &mut kept {
                *weight = weight
                    .div(&total)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
            }
            given.push((identity, kept));
        }
        if free.is_empty() {
            if given.is_empty() {
                return Ok((Vec::new(), Vec::new()));
            }
            let given_actions = actions
                .iter()
                .filter(|action| {
                    discrete_delay(self.run.system, &action.identity.operation).is_some()
                })
                .cloned()
                .collect::<Vec<_>>();
            let race = region_given_race(RegionGivenRaceRequest {
                system: self.run.system,
                timed: self.run.timed,
                claim: self.run.claim,
                watch: self.run.watch,
                binding: self.run.binding,
                current,
                actions: &given_actions,
                caps: self.run.caps,
                base_scale: self.base,
                subdivisions: self.subdivisions,
                scale: self.run.scale,
                deadline: self.run.deadline,
                limits: self.run.limits,
                cancel: self.run.cancel,
                meter,
                storage,
                reached,
                pending,
            })?;
            return Ok((
                race.into_iter()
                    .filter(|choice| !choice.is_empty())
                    .collect(),
                Vec::new(),
            ));
        }
        let mut assignments = Vec::new();
        let row_bytes = std::mem::size_of::<Vec<ClassDelta>>()
            .saturating_add(free.len().saturating_mul(std::mem::size_of::<ClassDelta>()));
        let mut class_bytes = 0_usize;
        enumerate_classes_accounted(
            &points
                .iter()
                .map(|point| point.region.instant())
                .collect::<Vec<_>>(),
            &sets,
            self.run.limits.states,
            self.run.cancel,
            &mut assignments,
            &mut |count| {
                let bytes = count.saturating_mul(row_bytes);
                if bytes > class_bytes {
                    reserve_temporary(storage, temporary, bytes - class_bytes, self.run.limits)?;
                    class_bytes = bytes;
                }
                Ok(())
            },
        )?;
        if assignments.is_empty() {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut selected = vec![0; given.len()];
        let mut per_draw: Vec<Vec<(Vec<ProbabilityEdge>, FreeDelayRow)>> = Vec::new();
        loop {
            charge_work(meter, self.run.cancel, 1)?;
            let mut probability = one();
            let mut drawn = Vec::new();
            let mut winner: Option<ClassDelta> = None;
            let mut drawn_classes = Vec::new();
            for ((identity, support), at) in given.iter().zip(&selected) {
                let (delay, share, steps) = &support[*at];
                probability = probability.mul(share);
                drawn.push((identity.clone(), *delay));
                let class = ClassDelta {
                    steps: *steps,
                    rank: 0,
                };
                winner = Some(winner.map_or(class, |old| old.min(class)));
                drawn_classes.push((identity.clone(), class));
            }
            let mut options = Vec::new();
            for assignment in &assignments {
                charge_work(meter, self.run.cancel, 1)?;
                let least = assignment
                    .iter()
                    .copied()
                    .fold(winner, |best, class| {
                        Some(best.map_or(class, |old| old.min(class)))
                    })
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let tied = drawn_classes
                    .iter()
                    .filter(|(_, class)| *class == least)
                    .map(|(identity, _)| identity.clone())
                    .chain(
                        free.iter()
                            .zip(assignment)
                            .filter(|(_, class)| **class == least)
                            .map(|(identity, _)| identity.clone()),
                    )
                    .collect::<Vec<_>>();
                let point = points
                    .get(
                        usize::try_from(least.steps)
                            .map_err(|_| ProbabilityDocumentError::Malformed)?,
                    )
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let state = self.state_in(current, &point.region)?;
                let branches = self.outcomes(&state, &tied, &probability)?;
                let mut edges: Vec<ProbabilityEdge> = Vec::new();
                for (share, state) in branches {
                    let key = self.key(&state)?;
                    admit_region_state(
                        key.clone(),
                        state,
                        reached,
                        pending,
                        self.run.limits,
                        storage,
                    )?;
                    if let Some(edge) = edges.iter_mut().find(|edge| edge.target == key) {
                        edge.probability = edge.probability.add(&share);
                    } else {
                        reserve_temporary(
                            storage,
                            temporary,
                            key.as_bytes()
                                .len()
                                .saturating_add(std::mem::size_of::<ProbabilityEdge>()),
                            self.run.limits,
                        )?;
                        edges.push(ProbabilityEdge {
                            target: key,
                            probability: share,
                        });
                    }
                }
                edges.sort_by(|left, right| left.target.cmp(&right.target));
                reserve_temporary(
                    storage,
                    temporary,
                    std::mem::size_of::<(Vec<ProbabilityEdge>, FreeDelayRow)>()
                        .saturating_add(
                            drawn
                                .len()
                                .saturating_mul(std::mem::size_of::<(ScheduledIdentity, u64)>()),
                        )
                        .saturating_add(
                            free.len()
                                .saturating_mul(
                                    std::mem::size_of::<(ScheduledIdentity, FreeDelay)>(),
                                ),
                        ),
                    self.run.limits,
                )?;
                options.push((
                    edges,
                    FreeDelayRow {
                        given: drawn.clone(),
                        free: free
                            .iter()
                            .zip(assignment)
                            .map(|(identity, class)| (identity.clone(), FreeDelay::Class(*class)))
                            .collect(),
                    },
                ));
            }
            per_draw.push(options);
            let Some(at) = (0..selected.len())
                .rev()
                .find(|at| selected[*at] + 1 < given[*at].1.len())
            else {
                break;
            };
            selected[at] += 1;
            selected[at + 1..].fill(0);
        }
        self.row_choices(&per_draw, meter, storage, temporary)
    }

    #[implements("FR-204-AC-9", "FR-204-AC-11", "FR-923-AC-3")]
    fn outcomes(
        &self,
        state: &RegionState,
        tied: &[ScheduledIdentity],
        probability: &Rational,
    ) -> Result<Vec<(Rational, RegionState)>, ProbabilityDocumentError> {
        // A workload's terminal deadline key retains the complete physical
        // race even when expiry during its delay has fixed the verdict.
        let committed_deadline =
            matches!(
                self.run.claim.scheduler(),
                filament_checked::model::probabilistic::ProbScheduler::Workload(_)
            ) && matches!(self.run.watch, Watch::Deadline(_) | Watch::Bounded { .. });
        if state.phase.decided()
            && !matches!(self.run.watch, Watch::Residual { .. })
            && !committed_deadline
        {
            return Ok(vec![(probability.clone(), state.clone())]);
        }
        if tied.len() > 1
            && !matches!(
                self.run.claim.scheduler(),
                filament_checked::model::probabilistic::ProbScheduler::Workload(_)
            )
        {
            return Ok(vec![(
                probability.clone(),
                RegionState {
                    tied: tied.to_vec(),
                    ..state.clone()
                },
            )]);
        }
        let mut orders = Vec::new();
        if matches!(
            self.run.claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        ) {
            let weighted = tied
                .iter()
                .map(|identity| {
                    Ok((
                        identity.clone(),
                        workload_weight(self.run.system, self.run.claim, &identity.operation)?,
                    ))
                })
                .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
            weighted_orderings(
                &weighted,
                probability,
                &mut Vec::new(),
                &mut orders,
                self.run.limits.edges,
            )?;
        } else {
            orders.push((tied.to_vec(), probability.clone()));
        }
        let mut out = Vec::new();
        for (order, share) in orders {
            for (branch, state) in digital_fire_chain(
                self.run.system,
                self.run.timed,
                self.run.claim,
                self.run.watch,
                self.run.binding,
                state,
                &order,
                self.run.caps,
                self.run.scale,
                self.run.deadline,
                self.run.cancel,
            )? {
                out.push((share.mul(&branch), state));
            }
        }
        Ok(out)
    }
}

/// Enumerate ordered partitions within each open time class. Unlike integer
/// instants, an open class admits every weak ordering of its identities.
#[cfg(test)]
fn enumerate_classes(
    instants: &[bool],
    sets: &[Vec<u32>],
    limit: usize,
    cancel: &Cancel,
    out: &mut Vec<Vec<ClassDelta>>,
) -> Result<(), ProbabilityDocumentError> {
    enumerate_classes_accounted(instants, sets, limit, cancel, out, &mut |_| Ok(()))
}

#[implements("FR-204-AC-9", "FR-204-AC-11")]
pub(super) fn enumerate_classes_accounted(
    instants: &[bool],
    sets: &[Vec<u32>],
    limit: usize,
    cancel: &Cancel,
    out: &mut Vec<Vec<ClassDelta>>,
    account: &mut impl FnMut(usize) -> Result<(), ProbabilityDocumentError>,
) -> Result<(), ProbabilityDocumentError> {
    enumerate_classes_with_buffers(
        instants,
        sets,
        limit,
        cancel,
        out,
        account,
        |account, actual| account(actual),
        |_| Ok(vec![Vec::new()]),
        |_, prefix, _| Ok(prefix.to_vec()),
        |_, _, _| Ok(()),
        |_, prefix, class| {
            prefix.push(class);
            Ok(())
        },
        |_, rows| {
            rows.sort();
            Ok(())
        },
    )
}

/// The original rank generator with caller-owned prefix and row buffers.
/// `copy` requests spare ClassDelta slots beyond the borrowed prefix; `pending`
/// supplies the original one-empty-prefix frontier. Buffer and sort refusals
/// return before the corresponding allocation or mutation.
#[allow(
    clippy::too_many_arguments,
    reason = "The original rank loop borrows its caller's distinct vector and admission owners."
)]
#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-29", "FR-204-AC-45")]
pub(super) fn enumerate_classes_with_buffers<C>(
    instants: &[bool],
    sets: &[Vec<u32>],
    limit: usize,
    cancel: &Cancel,
    out: &mut Vec<Vec<ClassDelta>>,
    context: &mut C,
    mut account: impl FnMut(&mut C, usize) -> Result<(), ProbabilityDocumentError>,
    mut pending: impl FnMut(&mut C) -> Result<Vec<Vec<ClassDelta>>, ProbabilityDocumentError>,
    mut copy: impl FnMut(
        &mut C,
        &[ClassDelta],
        usize,
    ) -> Result<Vec<ClassDelta>, ProbabilityDocumentError>,
    mut reserve_rows: impl FnMut(
        &mut C,
        &mut Vec<Vec<ClassDelta>>,
        usize,
    ) -> Result<(), ProbabilityDocumentError>,
    mut append: impl FnMut(
        &mut C,
        &mut Vec<ClassDelta>,
        ClassDelta,
    ) -> Result<(), ProbabilityDocumentError>,
    mut sort: impl FnMut(&mut C, &mut Vec<Vec<ClassDelta>>) -> Result<(), ProbabilityDocumentError>,
) -> Result<(), ProbabilityDocumentError> {
    #[implements("FR-921-AC-29", "FR-204-AC-45")]
    fn keep<C>(
        pending: &mut Vec<Vec<ClassDelta>>,
        completed: usize,
        next: Vec<ClassDelta>,
        limit: usize,
        context: &mut C,
        account: &mut impl FnMut(&mut C, usize) -> Result<(), ProbabilityDocumentError>,
        reserve_rows: &mut impl FnMut(
            &mut C,
            &mut Vec<Vec<ClassDelta>>,
            usize,
        ) -> Result<(), ProbabilityDocumentError>,
    ) -> Result<(), ProbabilityDocumentError> {
        let actual = pending.len().saturating_add(completed).saturating_add(1);
        if actual > limit {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                bound: u64::try_from(limit).unwrap_or(u64::MAX),
                actual: u64::try_from(actual).unwrap_or(u64::MAX),
            });
        }
        account(context, actual)?;
        reserve_rows(context, pending, 1)?;
        pending.push(next);
        Ok(())
    }
    if sets.iter().any(Vec::is_empty) {
        return Ok(());
    }
    let mut pending = pending(context)?;
    'prefix: while let Some(chosen) = pending.pop() {
        poll(cancel)?;
        let identity = chosen.len();
        if identity == sets.len() {
            if out.len() >= limit {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    bound: u64::try_from(limit).unwrap_or(u64::MAX),
                    actual: u64::try_from(out.len().saturating_add(1)).unwrap_or(u64::MAX),
                });
            }
            reserve_rows(context, out, 1)?;
            out.push(chosen);
            continue;
        }
        for step in &sets[identity] {
            let instant = *instants
                .get(usize::try_from(*step).map_err(|_| ProbabilityDocumentError::Malformed)?)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if instant && sets[identity].len() == 1 {
                let mut next = chosen;
                append(
                    context,
                    &mut next,
                    ClassDelta {
                        steps: *step,
                        rank: 0,
                    },
                )?;
                keep(
                    &mut pending,
                    out.len(),
                    next,
                    limit,
                    context,
                    &mut account,
                    &mut reserve_rows,
                )?;
                continue 'prefix;
            }
            let members = chosen.iter().filter(|class| class.steps == *step).count();
            let top = chosen
                .iter()
                .filter(|class| class.steps == *step)
                .map(|class| class.rank)
                .max();
            if instant || members == 0 {
                let mut next = copy(context, &chosen, 1)?;
                append(
                    context,
                    &mut next,
                    ClassDelta {
                        steps: *step,
                        rank: 0,
                    },
                )?;
                keep(
                    &mut pending,
                    out.len(),
                    next,
                    limit,
                    context,
                    &mut account,
                    &mut reserve_rows,
                )?;
                continue;
            }
            // Join an existing block, or insert a new block before, between,
            // or after the blocks already assigned to this class.
            let blocks = top.unwrap_or(0) + 1;
            for rank in 0..blocks {
                let mut next = copy(context, &chosen, 1)?;
                append(context, &mut next, ClassDelta { steps: *step, rank })?;
                keep(
                    &mut pending,
                    out.len(),
                    next,
                    limit,
                    context,
                    &mut account,
                    &mut reserve_rows,
                )?;
            }
            for rank in 0..=blocks {
                let mut next = copy(context, &chosen, 1)?;
                for earlier in next
                    .iter_mut()
                    .filter(|class| class.steps == *step && class.rank >= rank)
                {
                    earlier.rank += 1;
                }
                append(context, &mut next, ClassDelta { steps: *step, rank })?;
                keep(
                    &mut pending,
                    out.len(),
                    next,
                    limit,
                    context,
                    &mut account,
                    &mut reserve_rows,
                )?;
            }
        }
    }
    sort(context, out)?;
    Ok(())
}

/// Heap-sort the native rows lexicographically without scratch allocation. Every
/// comparison and row exchange admits work before reading or moving its data;
/// a refusal returns immediately without running an infallible comparator.
#[implements("FR-204-AC-11", "FR-921-AC-29", "FR-204-AC-45")]
#[cfg(test)]
pub(super) fn sort_class_rows_with<C>(
    rows: &mut [Vec<ClassDelta>],
    context: &mut C,
    mut work: impl FnMut(&mut C, usize) -> Result<(), ProbabilityDocumentError>,
) -> Result<(), ProbabilityDocumentError> {
    #[implements("FR-921-AC-29", "FR-204-AC-45")]
    fn compare<C>(
        left: &[ClassDelta],
        right: &[ClassDelta],
        context: &mut C,
        work: &mut impl FnMut(&mut C, usize) -> Result<(), ProbabilityDocumentError>,
    ) -> Result<std::cmp::Ordering, ProbabilityDocumentError> {
        work(context, 1)?;
        for (left, right) in left.iter().zip(right) {
            work(context, 1)?;
            let ordering = left.cmp(right);
            if !ordering.is_eq() {
                return Ok(ordering);
            }
        }
        Ok(left.len().cmp(&right.len()))
    }
    #[implements("FR-921-AC-29", "FR-204-AC-45")]
    fn sift<C>(
        rows: &mut [Vec<ClassDelta>],
        mut root: usize,
        end: usize,
        context: &mut C,
        work: &mut impl FnMut(&mut C, usize) -> Result<(), ProbabilityDocumentError>,
    ) -> Result<(), ProbabilityDocumentError> {
        while let Some(left) = root.checked_mul(2).and_then(|index| index.checked_add(1)) {
            if left >= end {
                break;
            }
            let right = left + 1;
            let mut largest = left;
            if right < end && compare(&rows[left], &rows[right], context, work)?.is_lt() {
                largest = right;
            }
            if !compare(&rows[root], &rows[largest], context, work)?.is_lt() {
                break;
            }
            work(context, 1)?;
            rows.swap(root, largest);
            root = largest;
        }
        Ok(())
    }
    let length = rows.len();
    for root in (0..length / 2).rev() {
        sift(rows, root, length, context, &mut work)?;
    }
    for end in (1..length).rev() {
        work(context, 1)?;
        rows.swap(0, end);
        sift(rows, 0, end, context, &mut work)?;
    }
    Ok(())
}

impl Race<'_, '_> {
    #[implements("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-29")]
    fn row_choices(
        &self,
        per_draw: &[Vec<(Vec<ProbabilityEdge>, FreeDelayRow)>],
        meter: &ProbabilityCheck<'_>,
        storage: &mut u64,
        temporary: &mut u64,
    ) -> Result<DigitalWorkloadChoices, ProbabilityDocumentError> {
        let limits = self.run.limits;
        let cancel = self.run.cancel;
        let edge_limit = limits.edges;
        if per_draw.is_empty() || per_draw.iter().any(Vec::is_empty) {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut choices = Vec::new();
        let mut aliases = Vec::new();
        let mut edges = 0usize;
        for options in per_draw {
            for (distribution, row) in options {
                poll(cancel)?;
                edges = edges.saturating_add(distribution.len());
                if edges > edge_limit {
                    return Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::Edges,
                        bound: u64::try_from(edge_limit).unwrap_or(u64::MAX),
                        actual: u64::try_from(edges).unwrap_or(u64::MAX),
                    });
                }
                let before = *storage;
                let result = {
                    let mut admission =
                        crate::probability_certificate::ProbabilityKeyAdmission::new(
                            meter,
                            storage,
                            limits.storage_bytes,
                            cancel,
                        );
                    super::source_action::free_delays(
                        self.run.system,
                        std::slice::from_ref(row),
                        filament_semantic_value::identity_limits::IdentityLimits {
                            input_bytes: limits.bytes,
                        },
                        &mut admission,
                        cancel,
                    )
                    .map_err(|error| admission.refusal(error))
                };
                // Successful scopes own the retained row label. Keep their
                // conservative reservation, including codec scratch, while
                // the returned scheduler aliases remain live.
                if result.is_err() {
                    *temporary = temporary.saturating_add(storage.saturating_sub(before));
                }
                let action = result?;
                reserve_storage(
                    storage,
                    std::mem::size_of::<Vec<ProductAction>>()
                        .saturating_add(std::mem::size_of::<Vec<ProbabilityEdge>>())
                        .saturating_add(
                            distribution
                                .iter()
                                .map(|edge| {
                                    edge.target
                                        .as_bytes()
                                        .len()
                                        .saturating_add(std::mem::size_of::<ProbabilityEdge>())
                                })
                                .fold(0_usize, usize::saturating_add),
                        ),
                    limits,
                )?;
                choices.push(distribution.clone());
                aliases.push(vec![action]);
            }
        }
        Ok((choices, aliases))
    }
}

#[implements("FR-921-AC-29")]
fn reserve_temporary(
    storage: &mut u64,
    temporary: &mut u64,
    bytes: usize,
    limits: ProbabilityDocumentLimits,
) -> Result<(), ProbabilityDocumentError> {
    reserve_storage(storage, bytes, limits)?;
    *temporary = temporary.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
    Ok(())
}

struct RowGroup {
    probability: Rational,
    alternatives: Vec<usize>,
    vector: Vec<u64>,
}

#[implements("FR-204-AC-9", "FR-204-AC-11")]
fn graph_rows(
    graph: &CheckerGraph,
    key: &ProbabilityProductKey,
) -> Result<Option<Vec<RowGroup>>, ProbabilityDocumentError> {
    let Some(aliases) = graph.scheduler_actions.get(key) else {
        return Ok(None);
    };
    if !aliases.iter().any(|aliases| aliases.iter().any(|action| matches!(action, ProductAction::FreeDelays(rows)
        if rows.len() == 1 && rows[0].free.iter().all(|(_, delay)| matches!(delay, FreeDelay::Class(_)))))) { return Ok(None); }
    let state = graph
        .states
        .get(key)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    if state.choices.len() != aliases.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let mut groups: BTreeMap<Vec<u64>, RowGroup> = BTreeMap::new();
    for (at, (aliases, edges)) in aliases.iter().zip(&state.choices).enumerate() {
        let [ProductAction::FreeDelays(rows)] = aliases.as_slice() else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        let [row] = rows.as_slice() else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        let vector = row
            .given
            .iter()
            .map(|(_, delay)| *delay)
            .collect::<Vec<_>>();
        let probability = edges
            .iter()
            .fold(zero(), |sum, edge| sum.add(&edge.probability));
        if probability <= zero() {
            return Err(ProbabilityDocumentError::Malformed);
        }
        if let Some(group) = groups.get_mut(&vector) {
            if group.probability != probability {
                return Err(ProbabilityDocumentError::Malformed);
            }
            group.alternatives.push(at);
        } else {
            groups.insert(
                vector.clone(),
                RowGroup {
                    probability,
                    alternatives: vec![at],
                    vector,
                },
            );
        }
    }
    if groups
        .values()
        .fold(zero(), |sum, group| sum.add(&group.probability))
        != one()
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(Some(groups.into_values().collect()))
}

#[implements("FR-920-AC-4")]
pub(super) fn residual_choices(graph: &CheckerGraph) -> Result<bool, ProbabilityDocumentError> {
    for (key, state) in &graph.states {
        if let Some(groups) = graph_rows(graph, key)? {
            if groups.iter().any(|group| group.alternatives.len() > 1) {
                return Ok(true);
            }
        } else if state.choices.len() > 1 {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Check public values on a private normalized graph. No private row state
/// is accepted from, or returned to, a certificate document.
#[implements(
    "FR-203-AC-27",
    "FR-921-AC-29",
    "FR-204-AC-9",
    "FR-204-AC-11",
    "FR-921-AC-7"
)]
#[allow(clippy::too_many_arguments)]
pub(super) fn check_values(
    graph: &CheckerGraph,
    certificate: &ExactProbabilityCertificate,
    objective: ProbabilityObjective,
    bound: &Bound,
    relation: super::super::super::ValueRelation,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let public = certificate
        .values
        .iter()
        .map(|row| (row.state.clone(), row.value.clone()))
        .collect::<BTreeMap<_, _>>();
    if public.len() != certificate.values.len()
        || public.len() != graph.states.len()
        || graph.states.keys().any(|key| !public.contains_key(key))
    {
        return Ok(rejected(
            ProbabilityCertificateRule::Malformed,
            graph.initial.clone(),
        ));
    }
    let mut rows_present = false;
    for key in graph.states.keys() {
        rows_present |= graph_rows(graph, key)?.is_some();
    }
    if !rows_present {
        return super::super::super::check_reachability_values(
            graph,
            certificate,
            objective,
            bound,
            super::super::super::GraphCycles::CollapseNonprogressive,
            relation,
            cancel,
            &mut super::super::super::GraphWork::default(),
        )
        .map_err(ProbabilityDocumentError::Graph);
    }
    for (key, state) in &graph.states {
        let bytes = key
            .as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, CheckerState)>())
            .saturating_add(
                state
                    .choices
                    .len()
                    .saturating_mul(std::mem::size_of::<ProbabilityChoice>()),
            )
            .saturating_add(
                state
                    .choices
                    .iter()
                    .flatten()
                    .map(|edge| {
                        edge.target
                            .as_bytes()
                            .len()
                            .saturating_add(std::mem::size_of::<ProbabilityEdge>())
                    })
                    .fold(0_usize, usize::saturating_add),
            );
        reserve_storage(storage, bytes, limits)?;
    }
    for value in &certificate.values {
        reserve_storage(
            storage,
            value
                .state
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<ExactProbabilityValue>()),
            limits,
        )?;
    }
    for initial in &graph.initial_states {
        reserve_storage(
            storage,
            initial
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
            limits,
        )?;
    }
    let mut evaluated = CheckerGraph {
        initial: graph.initial.clone(),
        initial_states: graph.initial_states.clone(),
        states: graph.states.clone(),
        scheduler_actions: BTreeMap::new(),
        actions_by_state: None,
    };
    let mut values = certificate.clone();
    let mut owners = BTreeMap::new();
    for (owner, state) in &graph.states {
        let Some(groups) = graph_rows(graph, owner)? else {
            continue;
        };
        let mut root = Vec::new();
        for (at, group) in groups.into_iter().enumerate() {
            charge_work(meter, cancel, group.alternatives.len() as u64)?;
            if evaluated.states.len() >= limits.states {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    bound: u64::try_from(limits.states).unwrap_or(u64::MAX),
                    actual: u64::try_from(evaluated.states.len().saturating_add(1))
                        .unwrap_or(u64::MAX),
                });
            }
            reserve_storage(
                storage,
                owner.as_bytes().len().saturating_mul(2).saturating_add(128),
                limits,
            )?;
            let owner_json: JsonValue = serde_json::from_slice(owner.as_bytes())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            let bytes = canonical_json(&json!(["checker-class-row", owner_json, at.to_string()]))
                .map_err(ProbabilityDocumentError::Graph)?;
            let key = ProbabilityProductKey::from_canonical_bytes(bytes);
            let mut choices = Vec::new();
            let mut each = Vec::new();
            for selected in group.alternatives {
                let mut choice = Vec::new();
                let mut expected = zero();
                for edge in &state.choices[selected] {
                    charge_work(meter, cancel, 1)?;
                    let probability = edge
                        .probability
                        .div(&group.probability)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    check_scalar(&probability, limits)?;
                    expected = expected.add(
                        &probability.mul(
                            public
                                .get(&edge.target)
                                .ok_or(ProbabilityDocumentError::Malformed)?,
                        ),
                    );
                    check_scalar(&expected, limits)?;
                    reserve_storage(
                        storage,
                        edge.target
                            .as_bytes()
                            .len()
                            .saturating_add(std::mem::size_of::<ProbabilityEdge>()),
                        limits,
                    )?;
                    choice.push(ProbabilityEdge {
                        target: edge.target.clone(),
                        probability,
                    });
                }
                choices.push(choice);
                each.push(expected);
            }
            let value = if objective == ProbabilityObjective::Maximum {
                each.into_iter().max()
            } else {
                each.into_iter().min()
            }
            .ok_or(ProbabilityDocumentError::Malformed)?;
            values.values.push(ExactProbabilityValue {
                state: key.clone(),
                value,
            });
            owners.insert(key.clone(), owner.clone());
            evaluated.states.insert(
                key.clone(),
                CheckerState {
                    terminal: None,
                    choices,
                },
            );
            root.push(ProbabilityEdge {
                target: key,
                probability: group.probability,
            });
        }
        evaluated
            .states
            .get_mut(owner)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .choices = vec![root];
    }
    values
        .values
        .sort_by(|left, right| left.state.cmp(&right.state));
    let mut checked = super::super::super::check_reachability_values(
        &evaluated,
        &values,
        objective,
        bound,
        super::super::super::GraphCycles::CollapseNonprogressive,
        relation,
        cancel,
        &mut super::super::super::GraphWork::default(),
    )
    .map_err(ProbabilityDocumentError::Graph)?;
    match &mut checked {
        ExactProbabilityCertificateCheck::Accepted(accepted) => {
            accepted.certificate = certificate.clone();
            accepted.policy.retain(|(key, _)| !owners.contains_key(key));
        }
        ExactProbabilityCertificateCheck::Rejected(rejection) => match &mut rejection.at {
            ProbabilityCertificateLocus::ProductState(key)
            | ProbabilityCertificateLocus::ProductPart { key, .. } => {
                if let Some(owner) = owners.get(key) {
                    *key = owner.clone();
                }
            }
            ProbabilityCertificateLocus::Member(_) => {}
        },
        ExactProbabilityCertificateCheck::AcceptedVacuous(_)
        | ExactProbabilityCertificateCheck::AcceptedInfinite(_)
        | ExactProbabilityCertificateCheck::NoInitialState
        | ExactProbabilityCertificateCheck::NoInstance => {}
    }
    Ok(checked)
}

/// Reconstruct only the one whole policy a witness supplies. Premise graphs
/// retain rows; policy extraction never enumerates all row combinations.
#[implements("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11")]
pub(super) fn selected_graph<'a>(
    graph: &'a CheckerGraph,
    witness: &super::super::super::ProbabilisticCounterexample,
    cancel: &Cancel,
) -> Result<std::borrow::Cow<'a, CheckerGraph>, ProbabilityDocumentError> {
    let mut rows_present = false;
    for key in graph.states.keys() {
        rows_present |= graph_rows(graph, key)?.is_some();
    }
    if !rows_present {
        return Ok(std::borrow::Cow::Borrowed(graph));
    }
    let mut selected = graph.clone();
    for (owner, state) in &graph.states {
        let Some(groups) = graph_rows(graph, owner)? else {
            continue;
        };
        poll(cancel)?;
        let supplied = witness
            .scheduler
            .iter()
            .find(|(key, _)| key == owner)
            .map(|(_, choice)| choice);
        let supplied = match supplied {
            Some(super::super::super::ProbabilisticSchedulerChoice::Deterministic(
                ProductAction::FreeDelays(rows),
            )) => Some(rows),
            Some(_) => return Err(ProbabilityDocumentError::Malformed),
            None => None,
        };
        if supplied.is_some_and(|rows| rows.len() != groups.len()) {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let mut used = BTreeSet::new();
        let mut edges: Vec<ProbabilityEdge> = Vec::new();
        let mut policy = Vec::new();
        for group in groups {
            let aliases = graph
                .scheduler_actions
                .get(owner)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let mut chosen = None;
            for at in &group.alternatives {
                let [ProductAction::FreeDelays(rows)] = aliases[*at].as_slice() else {
                    return Err(ProbabilityDocumentError::Malformed);
                };
                let [row] = rows.as_slice() else {
                    return Err(ProbabilityDocumentError::Malformed);
                };
                if let Some(supplied) = supplied {
                    if let Some(index) = supplied.iter().position(|candidate| candidate == row) {
                        if !used.insert(index) {
                            return Err(ProbabilityDocumentError::Malformed);
                        }
                        chosen = Some(*at);
                        break;
                    }
                } else {
                    chosen = Some(*at);
                    break;
                }
            }
            let at = chosen.ok_or(ProbabilityDocumentError::Malformed)?;
            let [ProductAction::FreeDelays(rows)] = aliases[at].as_slice() else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let [row] = rows.as_slice() else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            if row
                .given
                .iter()
                .map(|(_, delay)| *delay)
                .collect::<Vec<_>>()
                != group.vector
            {
                return Err(ProbabilityDocumentError::Malformed);
            }
            policy.push(row.clone());
            for edge in &state.choices[at] {
                if let Some(existing) = edges
                    .iter_mut()
                    .find(|existing| existing.target == edge.target)
                {
                    existing.probability = existing.probability.add(&edge.probability);
                } else {
                    edges.push(edge.clone());
                }
            }
        }
        if supplied.is_some_and(|rows| used.len() != rows.len()) {
            return Err(ProbabilityDocumentError::Malformed);
        }
        selected
            .states
            .get_mut(owner)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .choices = vec![edges];
        selected
            .scheduler_actions
            .insert(owner.clone(), vec![vec![ProductAction::FreeDelays(policy)]]);
    }
    Ok(std::borrow::Cow::Owned(selected))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn native_vector<T>(
        admission: &mut crate::ProbabilityKeyAdmission<'_>,
        capacity: usize,
    ) -> Result<Vec<T>, ProbabilityDocumentError> {
        let cancel = admission.cancel();
        let result = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            admission,
            cancel,
        )
        .vector(capacity);
        result.map_err(|error| admission.refusal(error))
    }

    fn native_work(
        admission: &mut crate::ProbabilityKeyAdmission<'_>,
        amount: usize,
    ) -> Result<(), ProbabilityDocumentError> {
        let amount =
            u64::try_from(amount).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
        filament_exact::IntegerDecimalBudget::work(admission, amount)
            .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))
    }

    fn native_classes(
        instants: &[bool],
        sets: &[Vec<u32>],
        limit: usize,
        cancel: &Cancel,
        out: &mut Vec<Vec<ClassDelta>>,
        admission: &mut crate::ProbabilityKeyAdmission<'_>,
    ) -> Result<(), ProbabilityDocumentError> {
        enumerate_classes_with_buffers(
            instants,
            sets,
            limit,
            cancel,
            out,
            admission,
            |admission, _| native_work(admission, 1),
            |admission| {
                let mut pending = native_vector(admission, 1)?;
                pending.push(Vec::new());
                Ok(pending)
            },
            |admission, prefix, spare| {
                native_work(admission, prefix.len())?;
                let capacity = prefix
                    .len()
                    .checked_add(spare)
                    .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
                let mut next = native_vector(admission, capacity)?;
                next.extend_from_slice(prefix);
                Ok(next)
            },
            |admission, rows, additional| {
                native_work(admission, 0)?;
                let capacity = rows
                    .len()
                    .checked_add(additional)
                    .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
                if capacity > rows.capacity() {
                    native_work(admission, rows.len())?;
                    let mut next = native_vector(admission, capacity)?;
                    next.append(rows);
                    *rows = next;
                }
                Ok(())
            },
            |admission, prefix, class| {
                native_work(admission, 0)?;
                if prefix.len() == prefix.capacity() {
                    native_work(admission, prefix.len())?;
                    let capacity = prefix
                        .len()
                        .checked_add(1)
                        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
                    let mut next = native_vector(admission, capacity)?;
                    next.append(prefix);
                    *prefix = next;
                }
                prefix.push(class);
                Ok(())
            },
            |admission, rows| sort_class_rows_with(rows, admission, native_work),
        )
    }

    #[test]
    #[trace("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-29", "FR-204-AC-45")]
    fn admitted_class_buffers_preserve_all_thirteen_weak_orders_and_native_29_rows() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 17;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        let mut rows = Vec::new();
        native_classes(
            &[false],
            &[vec![0], vec![0], vec![0]],
            20,
            &cancel,
            &mut rows,
            &mut admission,
        )
        .unwrap();
        let ranks = [
            [0, 0, 0],
            [0, 0, 1],
            [0, 1, 0],
            [0, 1, 1],
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 0],
            [1, 0, 1],
            [1, 0, 2],
            [1, 1, 0],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let expected = ranks
            .into_iter()
            .map(|ranks| {
                ranks
                    .into_iter()
                    .map(|rank| ClassDelta { steps: 0, rank })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        assert_eq!(
            rows, expected,
            "every native weak order has exactly its original sorted rank vector"
        );
        let instants = [true, false, true, false, true, false, true];
        let enabled = vec![2, 3, 4, 5, 6];
        let sets = [enabled.clone(), enabled];
        let mut legacy = Vec::new();
        enumerate_classes(&instants, &sets, 100, &cancel, &mut legacy).unwrap();
        let mut funded = Vec::new();
        native_classes(&instants, &sets, 100, &cancel, &mut funded, &mut admission).unwrap();
        assert_eq!(funded.len(), 29);
        assert_eq!(
            funded, legacy,
            "native vector callbacks preserve original row order and ranks"
        );
        drop(admission);
        assert!(
            storage > 17,
            "all original requested class/frontier/output capacities stay paid"
        );
    }

    #[test]
    #[trace("FR-921-AC-29", "FR-204-AC-45")]
    fn admitted_class_buffers_keep_spent_prefix_and_deny_seed_copy_append_frontier_or_output_first()
    {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let row = u64::try_from(std::mem::size_of::<Vec<ClassDelta>>()).unwrap();
        let class = u64::try_from(std::mem::size_of::<ClassDelta>()).unwrap();
        for (instants, sets, bound, retained, actual) in [
            (vec![false], vec![vec![0]], 17, 17, 17 + row),
            (
                vec![false],
                vec![vec![0]],
                17 + row,
                17 + row,
                17 + row + class,
            ),
            (
                vec![true],
                vec![vec![0]],
                17 + row,
                17 + row,
                17 + row + class,
            ),
            (
                vec![false],
                vec![vec![0]],
                17 + row + class,
                17 + row + class,
                17 + 2 * row + class,
            ),
            (
                vec![false, false],
                vec![vec![0, 1]],
                17 + row + 2 * class,
                17 + row + 2 * class,
                17 + 3 * row + 2 * class,
            ),
        ] {
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let mut storage = 17;
            let mut rows = Vec::new();
            let mut admission =
                crate::ProbabilityKeyAdmission::new(meter, &mut storage, bound, &cancel);
            let error = native_classes(&instants, &sets, 100, &cancel, &mut rows, &mut admission)
                .unwrap_err();
            assert!(
                matches!(error,ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes, bound: offered, actual: requested,
            } if offered == bound && requested == actual),
                "the first native vector denial survives: {error:?}"
            );
            drop(admission);
            assert_eq!(
                storage, retained,
                "no paid prefix is refunded after dropping a partial frontier"
            );
            assert!(
                rows.is_empty() && rows.capacity() == 0,
                "denial precedes any completed output allocation"
            );
        }
    }

    #[test]
    #[trace("FR-204-AC-9", "FR-204-AC-11", "FR-921-AC-29")]
    fn class_buffer_factor_preserves_legacy_limit_error_partial_output_and_account_order() {
        let instants = [false];
        let sets = [vec![0], vec![0], vec![0]];
        let cancel = Cancel::new();
        let mut old_rows = Vec::new();
        let mut old_counts = Vec::new();
        let old = enumerate_classes_accounted(
            &instants,
            &sets,
            12,
            &cancel,
            &mut old_rows,
            &mut |count| {
                old_counts.push(count);
                Ok(())
            },
        );
        let mut rows = Vec::new();
        let mut counts = Vec::new();
        let actual = enumerate_classes_with_buffers(
            &instants,
            &sets,
            12,
            &cancel,
            &mut rows,
            &mut counts,
            |counts, count| {
                counts.push(count);
                Ok(())
            },
            |_| Ok(vec![Vec::new()]),
            |_, prefix, spare| {
                assert_eq!(spare, 1);
                Ok(prefix.to_vec())
            },
            |_, _, _| Ok(()),
            |_, prefix, class| {
                prefix.push(class);
                Ok(())
            },
            |_, _| panic!("the original state limit returns before final sorting"),
        );
        for error in [old, actual] {
            assert!(matches!(
                error,
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    bound: 12,
                    actual: 13,
                })
            ));
        }
        assert_eq!(rows, old_rows);
        assert_eq!(
            counts,
            [1, 1, 2, 3, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 11, 12],
            "the thirteenth live row is refused before its original account call"
        );
        let partial = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 2, 0],
            [0, 1, 1],
            [0, 1, 0],
            [1, 0, 2],
            [2, 0, 1],
            [2, 1, 0],
            [1, 0, 1],
            [1, 0, 0],
        ]
        .into_iter()
        .map(|ranks| {
            ranks
                .into_iter()
                .map(|rank| ClassDelta { steps: 0, rank })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
        assert_eq!(
            rows, partial,
            "an early state refusal preserves the original unsorted completed DFS prefix"
        );
        assert_eq!(
            counts, old_counts,
            "limit checks still precede account and keep in the same DFS order"
        );
        let mut empty = vec![vec![ClassDelta { steps: 0, rank: 1 }]];
        let mut calls = 0;
        enumerate_classes_with_buffers(
            &[],
            &[Vec::new()],
            0,
            &cancel,
            &mut empty,
            &mut calls,
            |_, _| panic!("empty enabled set does not account"),
            |_| panic!("empty enabled set does not allocate pending"),
            |_, _, _| panic!("empty enabled set does not copy"),
            |_, _, _| panic!("empty enabled set does not grow rows"),
            |_, _, _| panic!("empty enabled set does not append"),
            |_, _| panic!("empty enabled set does not sort"),
        )
        .unwrap();
        assert_eq!(empty, [vec![ClassDelta { steps: 0, rank: 1 }]]);
    }

    #[test]
    #[trace("FR-204-AC-11", "FR-921-AC-29", "FR-204-AC-45")]
    fn fallible_class_heap_sort_preserves_reversed_equal_and_prefix_row_values_without_storage() {
        let mut rows = vec![
            vec![ClassDelta { steps: 2, rank: 0 }],
            vec![ClassDelta { steps: 1, rank: 2 }],
            vec![
                ClassDelta { steps: 1, rank: 1 },
                ClassDelta { steps: 3, rank: 0 },
            ],
            vec![ClassDelta { steps: 1, rank: 1 }],
            vec![ClassDelta { steps: 1, rank: 1 }],
            Vec::new(),
        ];
        let mut expected = rows.clone();
        expected.sort();
        let pointer = rows.as_ptr();
        let capacity = rows.capacity();
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 17;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        sort_class_rows_with(&mut rows, &mut admission, native_work).unwrap();
        drop(admission);
        assert_eq!(
            rows, expected,
            "native lexicographic ClassDelta/length order and multiplicities survive"
        );
        assert_eq!(rows.as_ptr(), pointer);
        assert_eq!(rows.capacity(), capacity);
        assert_eq!(
            storage, 17,
            "row sort requests no native scratch allocation"
        );
    }

    #[test]
    #[trace("FR-921-AC-29", "FR-204-AC-45")]
    fn fallible_class_heap_sort_stops_on_original_first_work_denial_or_late_cancel_before_swap() {
        let original = vec![
            vec![ClassDelta { steps: 0, rank: 0 }],
            vec![ClassDelta { steps: 1, rank: 0 }],
        ];
        let cancel = Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting.work_units = 0;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 17;
        let mut rows = original.clone();
        let mut admission = crate::ProbabilityKeyAdmission::new(
            meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        let error = sort_class_rows_with(&mut rows, &mut admission, native_work).unwrap_err();
        assert!(matches!(error, ProbabilityDocumentError::Accounting(_)));
        assert_eq!(
            rows, original,
            "first comparison denial precedes the heap's first swap"
        );
        drop(admission);
        assert_eq!(storage, 17);
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let scope = filament_exact::WorkScope::new(limits.accounting);
        let mut meter = scope.meter();
        let mut admission = crate::ProbabilityKeyAdmission::new(
            meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        let mut visits = 0;
        let error = sort_class_rows_with(&mut rows, &mut admission, |admission, amount| {
            visits += 1;
            if visits == 3 {
                cancel.cancel(filament_exact::CancelCause::Deadline);
            }
            native_work(admission, amount)
        })
        .unwrap_err();
        assert!(matches!(
            error,
            ProbabilityDocumentError::Cancelled(filament_exact::CancelCause::Deadline)
        ));
        assert_eq!(
            visits, 3,
            "no comparator or move continues after the first native refusal"
        );
        assert!(
            scope.consumed_work() > 0,
            "cancellation happens after paid comparisons"
        );
        assert_eq!(
            rows, original,
            "late cancellation is polled before the first row exchange"
        );
        drop(admission);
        assert_eq!(storage, 17);
    }

    #[test]
    #[trace("FR-921-AC-29", "FR-204-AC-45")]
    fn admitted_class_buffers_preserve_precancel_and_empty_enabled_set_early_return() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 17;
        let mut rows = Vec::new();
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let mut admission = crate::ProbabilityKeyAdmission::new(
            meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        let error = native_classes(
            &[false],
            &[vec![0]],
            100,
            &cancel,
            &mut rows,
            &mut admission,
        )
        .unwrap_err();
        assert!(matches!(
            error,
            ProbabilityDocumentError::Cancelled(filament_exact::CancelCause::Deadline)
        ));
        assert!(rows.is_empty() && rows.capacity() == 0);
        native_classes(&[], &[Vec::new()], 0, &cancel, &mut rows, &mut admission).unwrap();
        drop(admission);
        assert_eq!(
            storage, 17,
            "neither pre-cancel nor empty enabled-set control allocates pending/output"
        );
    }

    #[test]
    #[trace("FR-204-AC-9", "FR-921-AC-7")]
    fn given_rows_are_normalized_independently_and_private_values_stay_private() {
        let key = |name: &str| {
            ProbabilityProductKey::from_canonical_bytes(
                canonical_json(&json!(name)).expect("a canonical test key"),
            )
        };
        let root = key("root");
        let win = key("win");
        let lose = key("lose");
        let part =
            |n: i64, d: i64| Rational::new(n.into(), d.into()).expect("a positive denominator");
        let action = |given: u64, steps: u32| {
            let a = r#"[{"op":"A"},{"o":"1"},[]]"#;
            let b = r#"[{"op":"B"},{"o":"1"},[]]"#;
            let text = format!(
                r#"["free-delays",[[[[{a},"{given}"]],[[{b},{{"rank":"0","steps":"{steps}"}}]]]]]"#
            );
            ProductAction::parse(text.as_bytes()).expect("one class row")
        };
        let edge = |to: &ProbabilityProductKey, n, d| ProbabilityEdge {
            target: to.clone(),
            probability: part(n, d),
        };
        let graph = CheckerGraph {
            initial: root.clone(),
            initial_states: vec![root.clone()],
            states: BTreeMap::from([
                (
                    root.clone(),
                    CheckerState {
                        terminal: None,
                        choices: vec![
                            vec![edge(&win, 1, 4), edge(&lose, 1, 4)],
                            vec![edge(&lose, 1, 2)],
                            vec![edge(&win, 1, 2)],
                            vec![edge(&win, 1, 4), edge(&lose, 1, 4)],
                        ],
                    },
                ),
                (
                    win.clone(),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
                (
                    lose.clone(),
                    CheckerState {
                        terminal: Some(false),
                        choices: Vec::new(),
                    },
                ),
            ]),
            scheduler_actions: BTreeMap::from([(
                root.clone(),
                vec![
                    vec![action(1, 2)],
                    vec![action(1, 3)],
                    vec![action(3, 2)],
                    vec![action(3, 6)],
                ],
            )]),
            actions_by_state: None,
        };
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            accounting: crate::AccountingLimits::default().0,
        };
        for (objective, value) in [
            (ProbabilityObjective::Maximum, part(3, 4)),
            (ProbabilityObjective::Minimum, part(1, 4)),
        ] {
            let certificate = ExactProbabilityCertificate {
                values: BTreeMap::from([
                    (root.clone(), value.clone()),
                    (win.clone(), one()),
                    (lose.clone(), zero()),
                ])
                .into_iter()
                .map(|(state, value)| ExactProbabilityValue { state, value })
                .collect(),
            };
            let cancel = Cancel::new();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let checked = check_values(
                &graph,
                &certificate,
                objective,
                &Bound::AtMost(one()),
                super::super::super::super::ValueRelation::Exact,
                limits,
                &cancel,
                meter,
                &mut 0,
            )
            .expect("independent row evaluation");
            let ExactProbabilityCertificateCheck::Accepted(accepted) = checked else {
                panic!("the hand-valued rows must certify")
            };
            assert_eq!(accepted.value(), &value);
            assert_eq!(accepted.certificate, certificate);
            assert_eq!(graph.states[&root].choices.len(), 4);
        }
    }

    #[test]
    #[trace("FR-921-AC-29")]
    fn race_class_rows_refuse_before_retained_bytes_exceed_the_document_limit() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 40,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            accounting: crate::AccountingLimits::default().0,
        };
        let mut storage = 0;
        let mut temporary = 0;
        let mut retained = 0;
        let mut rows = Vec::new();
        let result = enumerate_classes_accounted(
            &[true, false, true],
            &[vec![0, 1, 2]],
            100,
            &Cancel::new(),
            &mut rows,
            &mut |count| {
                let bytes = count * 32;
                if bytes > retained {
                    reserve_temporary(&mut storage, &mut temporary, bytes - retained, limits)?;
                    retained = bytes;
                }
                Ok(())
            },
        );
        assert!(matches!(
            result,
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: 40,
                actual: 64
            })
        ));
        assert!(rows.is_empty());
        assert_eq!(storage, 32);
        assert_eq!(temporary, 32);
    }

    #[test]
    #[trace("FR-921-AC-29")]
    fn race_chain_denies_the_next_region_and_enabled_payload_before_retaining_it() {
        let coordinates = 2;
        let actions = 1_024;
        let bytes = std::mem::size_of::<Point>()
            + region_bytes(coordinates)
            + actions * std::mem::size_of::<usize>();
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: u64::try_from(2 * bytes).expect("two small points"),
            states: 1_000_000,
            edges: 1_000_000,
            scalar_bits: 128,
            accounting: crate::AccountingLimits::default().0,
        };
        let mut region = region::CheckerRegion::from_places(
            &[1_000_001, 1_000_001],
            &[crate::ClockPlace::Integer(0), crate::ClockPlace::Integer(0)],
        )
        .expect("a chain with far more regions than its byte allowance");
        let mut retained = Vec::new();
        let mut storage = 0;
        let mut temporary = 0;
        let mut constructed = 0;
        let failure = loop {
            let result = retain_point(
                &mut retained,
                region,
                coordinates,
                actions,
                &mut storage,
                &mut temporary,
                limits,
                |enabled| {
                    constructed += 1;
                    enabled.extend(0..actions);
                    Ok(())
                },
            );
            if let Err(error) = result {
                break error;
            }
            region = retained
                .last()
                .expect("an admitted point")
                .region
                .successor();
        };
        assert!(matches!(failure, ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound, actual
        } if bound == limits.storage_bytes && actual == u64::try_from(3 * bytes + std::mem::size_of::<Point>()).expect("three points and a spare slot")));
        assert_eq!(retained.len(), 2);
        assert_eq!(constructed, 2, "denial precedes enabled-list construction");
        assert_eq!(storage, limits.storage_bytes);
        assert_eq!(temporary, storage);
        assert_eq!(retained[0].enabled.len(), actions);
        assert!(storage > u64::try_from(2 * std::mem::size_of::<Point>()).expect("shallow points"));
    }

    #[test]
    #[trace("FR-204-AC-11")]
    fn a_large_deterministic_class_row_uses_no_recursive_call_stack() {
        let identities = 100_000;
        let mut rows = Vec::new();
        enumerate_classes(
            &[true],
            &vec![vec![0]; identities],
            1,
            &Cancel::new(),
            &mut rows,
        )
        .expect("one joint instantaneous row");
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].len(), identities);
        assert!(rows[0]
            .iter()
            .all(|class| *class == ClassDelta { steps: 0, rank: 0 }));
    }

    #[test]
    #[trace("FR-204-AC-9", "FR-204-AC-11")]
    fn class_sets_preserve_25_actions_and_29_joint_classes() {
        let instants = [true, false, true, false, true, false, true];
        let enabled = vec![2, 3, 4, 5, 6];
        let mut one = Vec::new();
        enumerate_classes(
            &instants,
            std::slice::from_ref(&enabled),
            100,
            &Cancel::new(),
            &mut one,
        )
        .expect("one identity");
        assert_eq!(one.len().pow(2), 25);
        let mut two = Vec::new();
        enumerate_classes(
            &instants,
            &[enabled.clone(), enabled],
            100,
            &Cancel::new(),
            &mut two,
        )
        .expect("two identities");
        assert_eq!(two.len(), 29);
        assert!(two
            .iter()
            .any(|row| row[0].steps == 3 && row[1].steps == 3 && row[0].rank < row[1].rank));
    }

    #[test]
    #[trace("FR-204-AC-11")]
    fn saturated_class_keeps_all_weak_orders_and_stops_before_the_limit() {
        let mut rows = Vec::new();
        enumerate_classes(
            &[false],
            &[vec![0], vec![0], vec![0]],
            20,
            &Cancel::new(),
            &mut rows,
        )
        .expect("three identities");
        assert_eq!(rows.len(), 13);
        let error = enumerate_classes(
            &[false],
            &[vec![0], vec![0], vec![0]],
            12,
            &Cancel::new(),
            &mut Vec::new(),
        )
        .expect_err("the thirteenth row exceeds the limit");
        assert!(matches!(
            error,
            ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                bound: 12,
                actual: 13
            }
        ));
    }
}
