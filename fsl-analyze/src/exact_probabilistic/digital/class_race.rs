// SPDX-License-Identifier: AGPL-3.0-or-later
//! Symbolic row-factored mixed races. The class chain is over the live
//! clocks and a reset race timer; no grid delay names an action.

use super::*;
use crate::exact_probabilistic::class_rows::Chain;
use fsl_replay::{ClassDelta, FreeDelay};

impl Builder<'_, '_, '_> {
    #[implements("FR-204-AC-11", "FR-877-AC-22")]
    fn class_work(&self) -> Step<()> {
        self.poll()?;
        if !(self.symbolic_elapsed || self.lattice_probe) {
            self.system
                .fresh_meter()
                .charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                        .work(Integer::one()),
                )
                .map_err(|error| {
                    Halt::from(ProductRefusal::PredicateRefused(
                        fsl_eval::simulation::model::ClauseOutcome::Incomplete(error),
                    ))
                })?;
        }
        Ok(())
    }

    #[implements("FR-204-AC-9", "FR-204-AC-11", "FR-877-AC-22")]
    fn admit_class_bytes(&self, retained: u64) -> Step<()> {
        if self.caller_admission.is_some() {
            return self.check_working_bytes(retained);
        }
        if self
            .working_bytes
            .as_ref()
            .ok_or_else(|| fault("legacy-working-storage-exists"))?
            .get()
            .checked_add(retained)
            .is_none_or(|bytes| bytes > self.max_working_bytes)
        {
            return Err(Self::stopped(
                ModelCheckLimit::CertificateMaxWorkingBytes,
                usize::try_from(self.max_working_bytes).unwrap_or(usize::MAX),
            ));
        }
        Ok(())
    }
    /// The mixed race on regions, or `None` when this state has no mixture.
    #[implements(
        "FR-204-AC-9",
        "FR-204-AC-10",
        "FR-204-AC-11",
        "FR-204-AC-35",
        "FR-877-AC-20",
        "FR-877-AC-21"
    )]
    pub(super) fn class_race(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
    ) -> Step<Option<Vec<Planned>>> {
        if self.subdivisions == 1
            || !state.tied.is_empty()
            || matches!(self.form, Form::MeanTime { .. } | Form::Window(_))
            || matches!(self.claim.form, ProbForm::Quantile { .. })
                && super::super::route::every_delay_free(self.system, self.claim)
            || !matches!(
                self.claim.form,
                ProbForm::Reach { .. }
                    | ProbForm::Probability {
                        event: Event::Formula { .. },
                        ..
                    }
                    | ProbForm::Quantile {
                        measure: BoundedMeasure::Elapsed { .. },
                        ..
                    }
            )
        {
            return Ok(None);
        }
        let mut supports = Vec::new();
        let mut has_free = false;
        for action in &local.actions {
            match self.given(&action.identity.operation) {
                Some(support) => {
                    let support = support
                        .into_iter()
                        .map(|(delay, mass)| {
                            let full = self.bound_units(&delay)?;
                            if full % self.subdivisions != 0 {
                                return Err(fault("given-support-on-base-grid").into());
                            }
                            Ok((full / self.subdivisions, mass))
                        })
                        .collect::<Step<Vec<_>>>()?;
                    supports.push((
                        self.schedule_key(&action.identity)?,
                        action.identity.clone(),
                        support,
                    ));
                }
                None => has_free = true,
            }
        }
        if !has_free || (supports.is_empty() && self.workload.is_none()) {
            return Ok(None);
        }
        supports.sort_by(|a, b| a.0.cmp(&b.0));
        let max_draw = supports
            .iter()
            .flat_map(|(_, _, support)| support.iter().map(|(delay, _)| *delay))
            .max()
            .unwrap_or(0);
        let cap = max_draw
            .checked_add(1)
            .ok_or_else(|| fault("race-timer-cap"))?;
        let model_caps: Vec<_> = self
            .caps
            .iter()
            .map(|cap| u64::div_ceil(*cap, self.subdivisions))
            .collect();
        let (initial, obligation_clocks) = if let Some(source) = &state.residual {
            let (region, clocks) = residual::region_clocks(
                self.formula()?,
                &model_caps,
                &self.tick_places(&state.clocks),
                source,
            )
            .ok_or_else(|| fault("race-monitor-region"))?;
            (region, clocks)
        } else {
            (self.region_of(state)?, Vec::new())
        };
        let start = initial
            .with_timer(cap)
            .ok_or_else(|| fault("race-timer-region"))?;
        // A region holds coordinate vectors and ordered-set nodes. Reserve
        // those and the retained enabled-identity lists before growing the
        // chain; row limits alone do not bound identities times classes.
        let region_bytes = u64::try_from(start.caps().len())
            .unwrap_or(u64::MAX)
            .saturating_mul(128)
            .saturating_add(256);
        self.admit_class_bytes(region_bytes)?;
        let chain = Chain::try_walk(&start, |region, count| -> Step<bool> {
            self.poll()?;
            if count >= self.max_states {
                return Err(Self::stopped(
                    ModelCheckLimit::ExactProbMaxStates,
                    self.max_states,
                ));
            }
            if local.urgent {
                return Ok(false);
            }
            self.admit_class_bytes(
                u64::try_from(count)
                    .unwrap_or(u64::MAX)
                    .saturating_add(1)
                    .saturating_mul(region_bytes),
            )?;
            let reached = self.state_in(&region.without_timer(), state)?;
            let clocks = self.valuation(&reached.clocks)?;
            Ok(local.invariants.iter().all(|bound| bound.holds(&clocks)))
        })?;
        let mut available = Vec::new();
        let mut states = Vec::new();
        let mut retained = u64::try_from(chain.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(region_bytes);
        for step in 0..chain.len() {
            self.poll()?;
            let region = chain.region(step).ok_or_else(|| fault("class-in-chain"))?;
            let projected = region.without_timer();
            let mut reached = self.state_in(&projected, state)?;
            if let Some(source) = &state.residual {
                let (places, delayed) = residual::at_region(
                    self.formula()?,
                    &model_caps,
                    &projected.places(),
                    source.clone(),
                    &obligation_clocks,
                );
                reached.clocks = self.place_ticks(&places, &state.clocks);
                reached.residual = Some(delayed);
            }
            let enabled = self.enabled(local, &reached.model, &reached.clocks)?;
            let mut identities = Vec::new();
            for action in enabled {
                let identity_bytes = self.schedule_key(&action.identity)?;
                retained = retained
                    .saturating_add(u64::try_from(identity_bytes.len()).unwrap_or(u64::MAX))
                    .saturating_add(
                        u64::try_from(std::mem::size_of::<ScheduledIdentity>()).unwrap_or(u64::MAX),
                    );
                self.admit_class_bytes(retained)?;
                identities.push(action.identity);
            }
            available.push(identities);
            states.push(reached);
        }
        let mut free: Vec<(Vec<u8>, ScheduledIdentity, Vec<u32>)> = Vec::new();
        for (step, enabled) in available.iter().enumerate() {
            for identity in enabled {
                if self.given(&identity.operation).is_some() {
                    continue;
                }
                let step = u32::try_from(step).map_err(|_| fault("class-index"))?;
                if let Some((_, _, classes)) = free.iter_mut().find(|(_, own, _)| own == identity) {
                    classes.push(step);
                } else {
                    free.push((self.schedule_key(identity)?, identity.clone(), vec![step]));
                }
            }
        }
        if free.is_empty() {
            return Ok(None);
        }
        free.sort_by(|a, b| a.0.cmp(&b.0));
        let mut given = Vec::new();
        for (_, identity, support) in supports {
            let mut conditioned = Vec::new();
            for (delay, mass) in support {
                let step = (0..chain.len()).find(|step| {
                    chain
                        .region(*step)
                        .and_then(|region| region.places().last().copied())
                        == Some(ClockPlace::Integer(delay))
                        && available[*step].contains(&identity)
                });
                if let Some(step) = step {
                    conditioned.push((
                        delay,
                        mass,
                        u32::try_from(step).map_err(|_| fault("class-index"))?,
                    ));
                }
            }
            let total = conditioned
                .iter()
                .fold(zero(), |sum, (_, mass, _)| sum.add(mass));
            if total.is_zero() {
                continue;
            }
            for (_, mass, _) in &mut conditioned {
                *mass = mass
                    .div(&total)
                    .ok_or_else(|| fault("conditioned-given-mass"))?;
            }
            conditioned.sort_by_key(|(delay, _, _)| *delay);
            given.push((identity, conditioned));
        }
        // Empty given windows leave one empty draw vector, as in an all-free
        // workload race; the row still chooses finite free delays.
        let sets: Vec<_> = free.iter().map(|(_, _, set)| set.clone()).collect();
        let row_bytes = u64::try_from(free.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(u64::try_from(std::mem::size_of::<ClassDelta>()).unwrap_or(u64::MAX))
            .saturating_add(
                u64::try_from(std::mem::size_of::<Vec<ClassDelta>>()).unwrap_or(u64::MAX),
            );
        let mut classes = chain.joint_bounded(
            &sets,
            || self.class_work(),
            |count| -> Step<()> {
                self.poll()?;
                if count >= self.max_states {
                    return Err(Self::stopped(
                        ModelCheckLimit::ExactProbMaxStates,
                        self.max_states,
                    ));
                }
                let row_retained = u64::try_from(count)
                    .unwrap_or(u64::MAX)
                    .saturating_add(1)
                    .saturating_mul(row_bytes);
                self.admit_class_bytes(retained.saturating_add(row_retained))?;
                Ok(())
            },
        )?;
        // Equal-valued policies retain the first choice. Prefer an attaining
        // integer delay before an open class, then the least class vector;
        // every class remains in the product (FR-204, canonical witnesses).
        let non_integer = |row: &[ClassDelta]| {
            row.iter().any(|class| {
                !chain
                    .region(class.steps as usize)
                    .and_then(|region| region.places().last().copied())
                    .is_some_and(|place| matches!(place, ClockPlace::Integer(_)))
            })
        };
        classes.sort_by(|left, right| {
            non_integer(left)
                .cmp(&non_integer(right))
                .then_with(|| left.cmp(right))
        });
        let representative = free[0].1.clone();
        let mut planned = Vec::new();
        let mut rows = 0_usize;
        for draw in Odometer::new(given.iter().map(|(_, support)| support.len())) {
            let mut probability = one();
            let mut drawn = Vec::new();
            let mut given_steps = Vec::new();
            for ((identity, support), index) in given.iter().zip(&draw) {
                let (delay, mass, steps) = &support[*index];
                probability = probability.mul(mass);
                drawn.push((identity.clone(), *delay));
                given_steps.push((
                    identity.clone(),
                    ClassDelta {
                        steps: *steps,
                        rank: 0,
                    },
                ));
            }
            for row in &classes {
                self.poll()?;
                if rows >= self.max_states {
                    return Err(Self::stopped(
                        ModelCheckLimit::ExactProbMaxStates,
                        self.max_states,
                    ));
                }
                rows += 1;
                let least = given_steps
                    .iter()
                    .map(|(_, class)| *class)
                    .chain(row.iter().copied())
                    .min()
                    .ok_or_else(|| fault("mixed-race-has-a-racer"))?;
                let mut tied: Vec<_> = given_steps
                    .iter()
                    .filter(|(_, class)| *class == least)
                    .map(|(identity, _)| identity.clone())
                    .collect();
                tied.extend(
                    free.iter()
                        .zip(row)
                        .filter(|(_, class)| **class == least)
                        .map(|((_, identity, _), _)| identity.clone()),
                );
                let reached = states
                    .get(least.steps as usize)
                    .ok_or_else(|| fault("class-in-chain"))?
                    .clone();
                self.race_residual = reached.residual.clone();
                let region = chain
                    .region(least.steps as usize)
                    .ok_or_else(|| fault("class-in-chain"))?;
                let timer = region
                    .places()
                    .last()
                    .copied()
                    .ok_or_else(|| fault("race-timer-present"))?;
                let ticks = match timer {
                    ClockPlace::Integer(whole) => whole.saturating_mul(self.subdivisions),
                    ClockPlace::Open { integer, class } => integer
                        .saturating_mul(self.subdivisions)
                        .saturating_add(u64::from(class)),
                    ClockPlace::Saturated => cap.saturating_mul(self.subdivisions),
                };
                let choice = ProductAction::FreeDelays(vec![FreeDelayRow {
                    given: drawn.clone(),
                    free: free
                        .iter()
                        .zip(row)
                        .map(|((_, identity, _), class)| {
                            (
                                identity.clone(),
                                FreeDelay::Class(ClassDelta {
                                    steps: class.steps,
                                    rank: class.rank,
                                }),
                            )
                        })
                        .collect(),
                }]);
                let first = planned.len();
                let censored = matches!(self.form, Form::Elapsed { .. })
                    && state.deadline.is_some()
                    && reached
                        .deadline
                        .zip(self.deadline_bound()?)
                        .is_some_and(|(elapsed, bound)| elapsed > bound);
                if censored {
                    // A winning draw after the objective's horizon is no
                    // completing observation of that elapsed objective.
                    let delayed = TraceStep {
                        choice_source: self.scheduler_choice_source(at)?,
                        choice: Some(self.copy_source_action(&choice)?),
                        action: None,
                        draw: None,
                        probability: probability.clone(),
                        elapsed_ticks: ticks,
                        chain: Vec::new(),
                    };
                    let target = self.arrive(
                        at,
                        reached.clone(),
                        ticks,
                        &[],
                        Some(&delayed),
                        &planned,
                        |_| false,
                    )?;
                    self.admit_edge(planned.len())?;
                    planned.push(Planned {
                        choice: ProductAction::Identity(representative.clone()),
                        action: None,
                        draw: None,
                        target,
                        probability: probability.clone(),
                        rewards: self.system.zero_rewards(),
                        elapsed_ticks: ticks,
                        step: Some(delayed),
                        zero_delay: ticks == 0,
                    });
                } else if let Some(workload) = self.workload {
                    let weighted = tied
                        .iter()
                        .map(|identity| {
                            Ok((
                                identity.clone(),
                                self.weight_of(workload, &identity.operation)?,
                            ))
                        })
                        .collect::<Step<Vec<_>>>()?;
                    each_ordering(
                        &weighted,
                        probability.clone(),
                        &mut Vec::new(),
                        &mut Vec::new(),
                        &mut |mass, identities, factors| {
                            self.chain_edges(
                                at,
                                &reached,
                                TieOrder {
                                    identities,
                                    factors,
                                },
                                &probability,
                                (mass, ticks == 0, ticks, &representative),
                                Some(&choice),
                                Edges {
                                    planned: &mut planned,
                                    scope: first,
                                },
                            )
                        },
                    )?;
                } else if let [identity] = tied.as_slice() {
                    self.chain_edges(
                        at,
                        &reached,
                        TieOrder {
                            identities: std::slice::from_ref(identity),
                            factors: &[one()],
                        },
                        &probability,
                        (probability.clone(), ticks == 0, ticks, &representative),
                        Some(&choice),
                        Edges {
                            planned: &mut planned,
                            scope: first,
                        },
                    )?;
                } else {
                    let delayed = TraceStep {
                        choice_source: self.scheduler_choice_source(at)?,
                        choice: Some(self.copy_source_action(&choice)?),
                        action: None,
                        draw: None,
                        probability: probability.clone(),
                        elapsed_ticks: ticks,
                        chain: Vec::new(),
                    };
                    let decision = DState { tied, ..reached };
                    let target =
                        self.arrive(at, decision, ticks, &[], Some(&delayed), &planned, |_| {
                            false
                        })?;
                    self.admit_edge(planned.len())?;
                    planned.push(Planned {
                        choice: ProductAction::Identity(representative.clone()),
                        action: None,
                        draw: None,
                        target,
                        probability: probability.clone(),
                        rewards: self.system.zero_rewards(),
                        elapsed_ticks: ticks,
                        step: Some(delayed),
                        zero_delay: ticks == 0,
                    });
                }
                for edge in &mut planned[first..] {
                    edge.choice = choice.clone();
                }
            }
        }
        self.decisions = true;
        Ok(Some(planned))
    }
}
