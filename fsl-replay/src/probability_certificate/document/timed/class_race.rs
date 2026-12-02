// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent reconstruction of the symbolic mixed-race rows (FR-204).

use super::*;
use crate::{ClassDelta, FreeDelay, FreeDelayRow, ProductAction};
use fsl_eval::simulation::model::ScheduledIdentity;
use ix_trace_rs::implements;

struct Point {
    region: region::CheckerRegion,
    state: RegionState,
    enabled: Vec<ScheduledIdentity>,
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
    fn coordinates(
        &self,
        state: &RegionState,
    ) -> Result<(Vec<Rational>, Vec<u64>), ProbabilityDocumentError> {
        let mut values = state.timed.clocks().values().to_vec();
        let mut caps = place_caps(self.run.timed, self.base)?;
        match (self.run.watch, &state.phase) {
            (Watch::Residual { clause, .. }, Phase::Residual(owed)) => {
                for (mark, cap) in residual::race_clocks(clause, owed)
                    .ok_or(ProbabilityDocumentError::Malformed)?
                {
                    values.push(rational_units(mark, self.run.scale)?);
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
    fn state_in(
        &self,
        start: &RegionState,
        region: &region::CheckerRegion,
    ) -> Result<RegionState, ProbabilityDocumentError> {
        let projected = region
            .without_race_clock()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let packed = projected
            .packed(self.subdivisions)
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let model = self.run.caps.len();
        let clocks = packed
            .get(..model)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .iter()
            .map(|ticks| rational_units(*ticks, self.run.scale))
            .collect::<Result<Vec<_>, _>>()?;
        let mut state = RegionState {
            timed: TimedState::new(start.timed.discrete().clone(), ClockValuation::new(clocks)),
            elapsed: start.elapsed,
            phase: start.phase.clone(),
            tail: start.tail,
            tied: Vec::new(),
        };
        match (self.run.watch, &start.phase) {
            (Watch::Residual { clause, .. }, Phase::Residual(owed)) => {
                let old = residual::race_clocks(clause, owed)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let marks = packed
                    .get(model..)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let model_ticks = packed[..model]
                    .iter()
                    .copied()
                    .zip(self.run.caps.iter().copied())
                    .collect::<Vec<_>>();
                state.phase = Phase::Residual(
                    residual::at_race_clocks(
                        clause,
                        owed,
                        &old,
                        marks,
                        &model_ticks,
                        self.subdivisions,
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

    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    fn chain(
        &self,
        current: &RegionState,
        timer_cap: u64,
        meter: &mut filament_exact::Meter,
    ) -> Result<Vec<Point>, ProbabilityDocumentError> {
        let (mut values, caps) = self.coordinates(current)?;
        let mut region = region::CheckerRegion::from_valuation(&values, &caps, self.base)
            .and_then(|region| region.with_race_clock(timer_cap))
            .ok_or(ProbabilityDocumentError::Malformed)?;
        values.push(zero());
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
            if self
                .run
                .timed
                .delay(&current.timed, &delay)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?
                .is_none()
            {
                break;
            }
            let state = self.state_in(current, &region)?;
            let enabled = digital_enabled_actions(
                self.run.system,
                self.run.timed,
                &state.timed,
                self.run.claim,
                self.run.cancel,
            )?
            .into_iter()
            .map(|action| action.identity)
            .collect();
            let next = region.successor();
            let done = next == region;
            out.push(Point {
                region,
                state,
                enabled,
            });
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
        meter: &mut filament_exact::Meter,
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
    fn choices_inner(
        &self,
        current: &RegionState,
        actions: &[fsl_eval::simulation::model::Action],
        meter: &mut filament_exact::Meter,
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
            meter,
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
                    .filter(|(_, point)| point.enabled.contains(identity))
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
                    point.region.race_integer() == Some(delay) && point.enabled.contains(&identity)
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
            let race = region_given_race(
                self.run.system,
                self.run.timed,
                self.run.claim,
                self.run.watch,
                self.run.binding,
                current,
                &given_actions,
                self.run.caps,
                self.base,
                self.subdivisions,
                self.run.scale,
                self.run.deadline,
                self.run.limits,
                self.run.cancel,
                meter,
                storage,
                reached,
                pending,
            )?;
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
                let branches = self.outcomes(&point.state, &tied, &probability)?;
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
        combine(
            self.run.system,
            &per_draw,
            self.run.limits.edges,
            self.run.cancel,
            storage,
            temporary,
            self.run.limits,
        )
    }

    fn outcomes(
        &self,
        state: &RegionState,
        tied: &[ScheduledIdentity],
        probability: &Rational,
    ) -> Result<Vec<(Rational, RegionState)>, ProbabilityDocumentError> {
        if state.phase.decided() && !matches!(self.run.watch, Watch::Residual { .. }) {
            return Ok(vec![(probability.clone(), state.clone())]);
        }
        if tied.len() > 1
            && !matches!(
                self.run.claim.scheduler,
                fsl_semantics::check::ProbScheduler::Workload(_)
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
            self.run.claim.scheduler,
            fsl_semantics::check::ProbScheduler::Workload(_)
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
    fn keep(
        pending: &mut Vec<Vec<ClassDelta>>,
        completed: usize,
        next: Vec<ClassDelta>,
        limit: usize,
        account: &mut impl FnMut(usize) -> Result<(), ProbabilityDocumentError>,
    ) -> Result<(), ProbabilityDocumentError> {
        let actual = pending.len().saturating_add(completed).saturating_add(1);
        if actual > limit {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                bound: u64::try_from(limit).unwrap_or(u64::MAX),
                actual: u64::try_from(actual).unwrap_or(u64::MAX),
            });
        }
        account(actual)?;
        pending.push(next);
        Ok(())
    }
    if sets.iter().any(Vec::is_empty) {
        return Ok(());
    }
    let mut pending: Vec<Vec<ClassDelta>> = vec![Vec::new()];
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
            out.push(chosen);
            continue;
        }
        for step in &sets[identity] {
            let instant = *instants
                .get(usize::try_from(*step).map_err(|_| ProbabilityDocumentError::Malformed)?)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if instant && sets[identity].len() == 1 {
                let mut next = chosen;
                next.push(ClassDelta {
                    steps: *step,
                    rank: 0,
                });
                keep(&mut pending, out.len(), next, limit, account)?;
                continue 'prefix;
            }
            let members = chosen.iter().filter(|class| class.steps == *step).count();
            let top = chosen
                .iter()
                .filter(|class| class.steps == *step)
                .map(|class| class.rank)
                .max();
            if instant || members == 0 {
                let mut next = chosen.clone();
                next.push(ClassDelta {
                    steps: *step,
                    rank: 0,
                });
                keep(&mut pending, out.len(), next, limit, account)?;
                continue;
            }
            // Join an existing block, or insert a new block before, between,
            // or after the blocks already assigned to this class.
            let blocks = top.unwrap_or(0) + 1;
            for rank in 0..blocks {
                let mut next = chosen.clone();
                next.push(ClassDelta { steps: *step, rank });
                keep(&mut pending, out.len(), next, limit, account)?;
            }
            for rank in 0..=blocks {
                let mut next = chosen.clone();
                for earlier in next
                    .iter_mut()
                    .filter(|class| class.steps == *step && class.rank >= rank)
                {
                    earlier.rank += 1;
                }
                next.push(ClassDelta { steps: *step, rank });
                keep(&mut pending, out.len(), next, limit, account)?;
            }
        }
    }
    out.sort();
    Ok(())
}

fn combine(
    system: &ModelSystem<'_>,
    per_draw: &[Vec<(Vec<ProbabilityEdge>, FreeDelayRow)>],
    edge_limit: usize,
    cancel: &Cancel,
    storage: &mut u64,
    temporary: &mut u64,
    limits: ProbabilityDocumentLimits,
) -> Result<DigitalWorkloadChoices, ProbabilityDocumentError> {
    if per_draw.is_empty() || per_draw.iter().any(Vec::is_empty) {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut choices = Vec::new();
    let mut aliases = Vec::new();
    let mut selected = vec![0; per_draw.len()];
    let mut edges = 0usize;
    loop {
        poll(cancel)?;
        let mut choice: Vec<ProbabilityEdge> = Vec::new();
        let mut rows = Vec::new();
        for (options, at) in per_draw.iter().zip(&selected) {
            let (distribution, row) = &options[*at];
            rows.push(row.clone());
            for edge in distribution {
                if let Some(existing) = choice
                    .iter_mut()
                    .find(|existing| existing.target == edge.target)
                {
                    existing.probability = existing.probability.add(&edge.probability);
                } else {
                    reserve_temporary(
                        storage,
                        temporary,
                        edge.target
                            .as_bytes()
                            .len()
                            .saturating_add(std::mem::size_of::<ProbabilityEdge>()),
                        limits,
                    )?;
                    choice.push(edge.clone());
                }
            }
        }
        edges = edges.saturating_add(choice.len());
        if edges > edge_limit {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound: u64::try_from(edge_limit).unwrap_or(u64::MAX),
                actual: u64::try_from(edges).unwrap_or(u64::MAX),
            });
        }
        let action = ProductAction::free_delays(system, &rows)
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        reserve_temporary(
            storage,
            temporary,
            action
                .to_bytes()
                .map_err(|_| ProbabilityDocumentError::Malformed)?
                .len()
                .saturating_add(std::mem::size_of::<Vec<ProductAction>>())
                .saturating_add(std::mem::size_of::<Vec<ProbabilityEdge>>()),
            limits,
        )?;
        choices.push(choice);
        aliases.push(vec![action]);
        let Some(at) = (0..selected.len())
            .rev()
            .find(|at| selected[*at] + 1 < per_draw[*at].len())
        else {
            break;
        };
        selected[at] += 1;
        selected[at + 1..].fill(0);
    }
    Ok((choices, aliases))
}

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

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-196-AC-19")]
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
        enumerate_classes(&instants, &[enabled.clone()], 100, &Cancel::new(), &mut one)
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
