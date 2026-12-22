// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's common timestamp cells for weighted native histories.

use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, Rational};
use fsl_engine_kernel::zone_check::dbm::Dbm;
use fsl_eval::automaton::{
    copy_policy_delay, grow_policy_storage, plan_clock_scale, policy_states_equal,
    policy_timed_initial, AutomatonError, PolicyStateError,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::plan_zone::{restrict_clock, JointClockZone};
use fsl_eval::simulation::model::{
    native_plan_regions, weighted_plan_regions, Action, ModelSimState, NativeWeightedPlanHistory,
    NativeWeightedPlanScenario, PlanRegionFailure, TimedState, TimedStop, TimedSystem,
};
use fsl_replay_base::plan_certificate_transport::TimedCertificateCell;
use ix_trace_rs::implements;

use super::timed_regions::partition_goal_comparisons;
use super::timed_regions::{kernel_stop, PlanZones};
use super::{PlanCertificateChecker, PlanOutcome, PlanScenario, Search, Stop};
use crate::plan_source::PlanOperations;
use crate::route::RouteParts;
use std::sync::Arc;

#[derive(Debug)]
pub(super) struct Timing {
    initial: TimedState,
    scale: Integer,
    goals: Vec<(bool, Rational)>,
}

#[derive(Debug)]
pub(super) struct Cell {
    pub(super) zone: Dbm,
    pub(super) support: Vec<NativeWeightedPlanScenario>,
}

impl Timing {
    pub(super) fn goal_regions(
        &self,
        ctx: &EvalContext<'_>,
        cell: &Cell,
    ) -> Result<super::timed_regions::Regions, PlanRegionFailure> {
        let cut = cell.zone.dim().checked_sub(1).ok_or_else(broken)?;
        let mut owner = PlanZones {
            exec: RouteParts::of(ctx),
            scale: &self.scale,
            cut,
        };
        let zone = owner.copy_zone(&cell.zone)?;
        let mut phases = Vec::new();
        partition_goal_comparisons(&mut owner, zone, cut, &self.goals, |owner, phase| {
            owner.reserve(&mut phases, 1)?;
            phases.push(phase);
            Ok(())
        })?;
        let scale = self
            .scale
            .checked_copy(ctx.bounds(), ctx.builder())
            .map_err(kernel_stop)?;
        Ok(super::timed_regions::Regions { scale, cut, phases })
    }

    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub(super) fn initial<'replay>(
        timed: &TimedSystem<'_, '_>,
        ctx: &mut EvalContext<'_>,
        discrete: &ModelSimState,
        goals: Vec<(bool, Rational)>,
        recorded_delays: impl Iterator<Item = &'replay Rational>,
    ) -> Result<(Self, Cell), PlanRegionFailure> {
        let system = timed.system();
        let mut matched = None;
        for state in policy_timed_initial(timed, ctx)?.map_err(TimedStop::Expansion)? {
            ctx.bounds().poll().map_err(kernel_stop)?;
            if policy_states_equal(system, state.discrete(), discrete, ctx)? {
                matched = Some(state);
                break;
            }
        }
        let initial = matched.ok_or_else(broken)?;
        // The identity map shortens the recorded delays' lifetime to the
        // goals' borrow so one iterator chains both.
        #[allow(clippy::map_identity)]
        let scale = plan_clock_scale(
            timed,
            goals
                .iter()
                .map(|(_, bound)| bound)
                .chain(recorded_delays.map(|delay| delay)),
            ctx,
        )?;
        let mut owner = PlanZones {
            exec: RouteParts::of(ctx),
            scale: &scale,
            cut: 0,
        };
        let root = owner.universe()?;
        let mut cell = None;
        native_plan_regions(
            timed,
            &initial,
            None,
            std::iter::once(discrete),
            std::iter::empty(),
            &mut owner,
            root,
            |owner, zone, offsets, ctx| {
                let history =
                    NativeWeightedPlanHistory::initial(timed, &initial, offsets(owner)?, ctx)?;
                let mut scenario = Vec::new();
                owner.reserve(&mut scenario, 1)?;
                scenario.push(history);
                let mut support = Vec::new();
                owner.reserve(&mut support, 1)?;
                support.push(scenario);
                cell = Some(Cell { zone, support });
                Ok(())
            },
            ctx,
        )?;
        Ok((
            Self {
                initial,
                scale,

                goals,
            },
            cell.ok_or_else(broken)?,
        ))
    }

    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-19")]
    pub(super) fn advance(
        &self,
        timed: &TimedSystem<'_, '_>,
        ctx: &mut EvalContext<'_>,
        parent: &Cell,
        position: usize,
        actions: &[&Action],
        recorded: Option<&Rational>,
    ) -> Result<Vec<Cell>, PlanRegionFailure> {
        let mut owner = PlanZones {
            exec: RouteParts::of(ctx),
            scale: &self.scale,
            cut: position,
        };
        let domain = owner.extend_timestamps(&parent.zone)?;
        let domain = if let Some(elapsed) = recorded {
            let Some(domain) =
                restrict_clock(&mut owner, &domain, position, 0, ClockOp::Equal, elapsed)?
            else {
                return Ok(Vec::new());
            };
            domain
        } else {
            domain
        };
        let mut cells = Vec::new();
        weighted_plan_regions(
            timed,
            &self.initial,
            (&parent.support, actions),
            position,
            (&mut owner, domain),
            (
                |owner: &mut PlanZones<'_>, zone: &Dbm, left, right| {
                    owner.membership_bound(zone, left, right)
                },
                |owner: &mut PlanZones<'_>, zone, support| {
                    owner.reserve(&mut cells, 1)?;
                    cells.push(Cell { zone, support });
                    Ok(())
                },
            ),
            ctx,
        )?;
        Ok(cells)
    }

    #[implements("FSpec-FR-809-AC-2", "FR-1012-AC-19")]
    pub(super) fn evidence(
        &self,
        ctx: &EvalContext<'_>,
        cell: &Cell,
    ) -> Result<TimedCertificateCell, PlanRegionFailure> {
        PlanZones {
            exec: RouteParts::of(ctx),
            scale: &self.scale,
            cut: cell.zone.dim() - 1,
        }
        .retain_cell(&cell.zone, false)
    }

    #[implements("FSpec-FR-809-AC-2", "FR-1012-AC-19")]
    pub(super) fn schedules(
        &self,
        ctx: &EvalContext<'_>,
        cell: &Cell,

        minimize_elapsed: bool,
    ) -> Result<super::timed_regions::Schedules, PlanRegionFailure> {
        let cut = cell.zone.dim().checked_sub(1).ok_or_else(broken)?;
        let mut owner = PlanZones {
            exec: RouteParts::of(ctx),
            scale: &self.scale,
            cut,
        };
        let zone = owner.copy_zone(&cell.zone)?;
        let mut schedules = Vec::new();
        let mut evidence = Vec::new();
        partition_goal_comparisons(&mut owner, zone, cut, &self.goals, |owner, phase| {
            let cell = owner.retain_cell(&phase, false)?;
            owner.reserve(&mut evidence, 1)?;
            evidence.push(cell);
            let witness = owner.witness(phase, minimize_elapsed)?;
            owner.reserve(&mut schedules, 1)?;
            schedules.push(witness);
            Ok(())
        })?;
        Ok((schedules, evidence))
    }
}

fn broken() -> AutomatonError {
    AutomatonError::Invariant {
        invariant: "weighted-plan-admits-its-original-timed-initial-and-cells",
    }
}

/// The dense cell a probabilistic search starts in and its certificate
/// evidence; neither when the search has no dense timing.
type WeightedBegin = (Option<Arc<Cell>>, Option<TimedCertificateCell>);

impl<R, O: PlanOperations<R>, C: PlanCertificateChecker<O::Stop, O::Retained>>
    Search<'_, '_, '_, R, O, C>
{
    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub(super) fn begin_weighted_timing(
        &mut self,
        start: &ModelSimState,
    ) -> Result<WeightedBegin, Stop<O::Stop, O::Retained>> {
        if !self.ops.probabilistic(self.rules) {
            return Ok((None, None));
        }
        let goals = self
            .ops
            .timed_goal_bounds(self.rules, self.ctx)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        let Some(timed) = self.ops.dense_timed_system(self.rules) else {
            return Ok((None, None));
        };
        let (timing, cell) = Timing::initial(
            timed,
            self.ctx,
            start,
            goals,
            self.ops.dense_policy_bounds(self.rules),
        )
        .map_err(|original| Stop::Cause(self.ops.timed_region_stop(original, self.ctx)))?;
        let evidence = timing
            .evidence(self.ctx, &cell)
            .map_err(|original| Stop::Cause(self.ops.timed_region_stop(original, self.ctx)))?;
        self.weighted_timing = Some(timing);
        Ok((Some(Arc::new(cell)), Some(evidence)))
    }

    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-19")]
    pub(super) fn expand_weighted_timed(
        &mut self,
        parent: usize,
        next: &mut Vec<usize>,
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        let cell = self.nodes[parent]
            .weighted
            .as_ref()
            .map(Arc::clone)
            .ok_or_else(|| Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx)))?;
        let mut action_sets = Vec::new();
        let system = self.system;
        for history in cell.support.iter().flatten() {
            self.poll()?;
            let state = history.states.last().ok_or_else(|| {
                Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
            })?;
            let Some(actions) = self.actions_at(state)? else {
                return Ok(());
            };
            grow_policy_storage(&mut action_sets, 1, self.ctx)
                .map_err(|stop| Stop::Cause(self.ops.timed_region_stop(stop.into(), self.ctx)))?;
            action_sets.push(actions);
        }
        self.nodes[parent].expanded = true;
        let Some(first) = action_sets.first() else {
            return Ok(());
        };
        for action in first {
            self.poll()?;
            let mut scheduled = Vec::new();
            grow_policy_storage(&mut scheduled, action_sets.len(), self.ctx)
                .map_err(|stop| Stop::Cause(self.ops.timed_region_stop(stop.into(), self.ctx)))?;
            for candidates in &action_sets {
                self.poll()?;
                let mut matched = None;
                for candidate in candidates {
                    self.poll()?;
                    if candidate.identity == action.identity {
                        matched = Some(candidate);
                        break;
                    }
                }
                if let Some(matched) = matched {
                    scheduled.push(matched);
                } else {
                    break;
                }
            }
            if scheduled.len() != action_sets.len() {
                continue;
            }
            let draw = action.draws.first().ok_or_else(|| {
                Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
            })?;
            let step = self
                .ops
                .retain_action_step(action, draw, system, self.ctx)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let position = usize::try_from(self.nodes[parent].depth)
                .ok()
                .and_then(|depth| depth.checked_add(1))
                .ok_or_else(|| {
                    Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
                })?;
            let variants = {
                let timed = self.ops.dense_timed_system(self.rules).ok_or_else(|| {
                    Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
                })?;
                let timing = self.weighted_timing.as_ref().ok_or_else(|| {
                    Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
                })?;
                timing
                    .advance(timed, self.ctx, &cell, position, &scheduled, None)
                    .map_err(|original| {
                        Stop::Cause(self.ops.timed_region_stop(original, self.ctx))
                    })?
            };
            let key = self
                .ops
                .step_key(self.rules, self.ctx, &step)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            for cell in variants {
                self.poll()?;
                if self.has_dense_policies()? {
                    let timing = self.weighted_timing.as_ref().ok_or_else(|| {
                        Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
                    })?;
                    let regions = timing.goal_regions(self.ctx, &cell).map_err(|original| {
                        Stop::Cause(self.ops.timed_region_stop(original, self.ctx))
                    })?;
                    let words = super::dense_policies::weighted_histories(&cell.support, self.ctx)
                        .map_err(|original| {
                            Stop::Cause(self.ops.timed_region_stop(original, self.ctx))
                        })?;
                    let mut parents = words;
                    for history in &mut parents {
                        self.poll()?;
                        history.pop();
                    }
                    if !self.dense_prefix_viable(&regions, &parents, None)? {
                        continue;
                    }
                }
                let timing = self.weighted_timing.as_ref().ok_or_else(|| {
                    Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
                })?;
                self.ops.dense_timed_system(self.rules).ok_or_else(|| {
                    Stop::Cause(self.ops.timed_region_stop(broken().into(), self.ctx))
                })?;
                let claim = timing.evidence(self.ctx, &cell).map_err(|original| {
                    Stop::Cause(self.ops.timed_region_stop(original, self.ctx))
                })?;
                self.poll()?;
                let scenarios = project_support(
                    system,
                    &self.nodes[parent].scenarios,
                    &cell.support,
                    self.ctx,
                )
                .map_err(|stop| Stop::Cause(self.ops.timed_region_stop(stop, self.ctx)))?;
                let step = self
                    .ops
                    .copy_step(self.ctx, &step)
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                self.admit_scenarios(
                    parent,
                    next,
                    (
                        self.ops
                            .copy_step_key(&*self.rules, self.ctx, &key)
                            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?,
                        None,
                    ),
                    step,
                    scenarios,
                    (Some((cell, claim)), None),
                )?;
            }
        }
        Ok(())
    }
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(super) fn project_support(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    parent: &[PlanScenario],
    histories: &[NativeWeightedPlanScenario],
    ctx: &EvalContext<'_>,
) -> Result<Vec<PlanScenario>, PlanRegionFailure> {
    let mut scenarios = Vec::new();
    grow_policy_storage(&mut scenarios, histories.len(), ctx)?;
    for support in histories {
        ctx.bounds().poll().map_err(kernel_stop)?;
        let mut outcomes = Vec::new();
        grow_policy_storage(&mut outcomes, support.len(), ctx)?;
        for actual in support {
            ctx.bounds().poll().map_err(kernel_stop)?;
            let (prior, outcome) = actual.predecessor.ok_or_else(broken)?;
            let parent = parent
                .get(prior)
                .and_then(|scenario| scenario.outcomes.get(outcome))
                .ok_or_else(broken)?;
            let last = actual.states.last().ok_or_else(broken)?;
            let state = system
                .clone_state_with_budget(last, system.identity_limits(), ctx)
                .map_err(PolicyStateError::NativeKey)?;
            let probability = copy_policy_delay(&actual.probability, ctx)?;
            let monitors = fsl_eval::automaton::StepPolicy::copy_states(&parent.monitors, ctx)?;
            outcomes.push(PlanOutcome {
                state,
                probability,
                monitors,
            });
        }
        scenarios.push(PlanScenario { outcomes });
    }
    Ok(scenarios)
}

#[implements("FSpec-FR-809-AC-2", "FR-1012-AC-19")]
pub(super) fn representative_states(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    cell: &Cell,
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelSimState>, PlanRegionFailure> {
    let history = cell
        .support
        .first()
        .and_then(|scenario| scenario.first())
        .ok_or_else(broken)?;
    let mut states = Vec::new();
    grow_policy_storage(&mut states, history.states.len(), ctx)?;
    for state in &history.states {
        ctx.bounds().poll().map_err(kernel_stop)?;
        let state = system
            .clone_state_with_budget(state, system.identity_limits(), ctx)
            .map_err(PolicyStateError::NativeKey)?;
        states.push(state);
    }
    Ok(states)
}
