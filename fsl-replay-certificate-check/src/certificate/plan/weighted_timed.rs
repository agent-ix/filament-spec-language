// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned timestamp regions and original stochastic histories.

use filament_exact::{Integer, Rational};
use fsl_eval::automaton::{
    copy_policy_delay, grow_policy_storage, plan_clock_scale, policy_states_equal,
    policy_timed_initial, AutomatonError, PolicyStateError, StepPolicy,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::plan_zone::JointClockZone;
use fsl_eval::simulation::model::{
    native_plan_regions, Action, ModelSimState, ModelSystem, NativeWeightedPlanHistory,
    NativeWeightedPlanScenario, PlanRegionFailure, TimedState, TimedStop, TimedSystem,
};
use ix_trace_rs::implements;

use super::timed_regions::PlanZones;
use super::types::{PlanOutcome, PlanScenario};
use crate::certificate::exact_ops::RouteParts;
use crate::certificate::zone::Zone;
use crate::plan_certificate_transport::TimedCertificateCell;

mod closure;

pub(super) struct Timing {
    initial: TimedState,
    scale: Integer,
    goals: Vec<(bool, Rational)>,
}

pub(super) struct Cell {
    zone: Zone<Integer>,
    pub(super) support: Vec<NativeWeightedPlanScenario>,
}

impl Timing {
    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-18")]
    pub(super) fn initial<'p>(
        timed: &TimedSystem<'_, '_>,
        exec: &mut EvalContext<'_>,
        discrete: &ModelSimState,
        goals: Vec<(bool, Rational)>,
        policy_bounds: impl IntoIterator<Item = &'p Rational>,
    ) -> Result<(Self, Cell), PlanRegionFailure> {
        let system = timed.system();
        let mut matched = None;
        for state in policy_timed_initial(timed, exec)?.map_err(TimedStop::Expansion)? {
            if policy_states_equal(
                system,
                state.discrete(),
                discrete,
                exec,
            )? {
                matched = Some(state);
                break;
            }
        }
        let initial = matched.ok_or_else(broken)?;
        let scale = plan_clock_scale(timed, goals.iter().map(|(_, bound)| bound)
            .chain(policy_bounds.into_iter().map(|bound| -> &Rational { bound })), exec)?;
        let mut owner = PlanZones {
            system,
            exec: RouteParts::of(exec),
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
                let history = NativeWeightedPlanHistory::initial(timed, &initial, offsets(owner)?, ctx)?;
                let mut scenario = Vec::new();
                owner.reserve(&mut scenario, 1)?;
                scenario.push(history);
                let mut support = Vec::new();
                owner.reserve(&mut support, 1)?;
                support.push(scenario);
                cell = Some(Cell { zone, support });
                Ok(())
            },
            exec,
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

    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-18")]
    pub(super) fn advance(
        &self,
        timed: &TimedSystem<'_, '_>,
        exec: &mut EvalContext<'_>,
        parent: &Cell,
        position: usize,
        actions: &[&Action],
    ) -> Result<Vec<Cell>, PlanRegionFailure> {
        let mut owner = PlanZones {
            system: timed.system(),
            exec: RouteParts::of(exec),
            scale: &self.scale,
            cut: position,
        };
        let domain = owner.extend_timestamps(&parent.zone)?;
        closure::successors(
            timed,
            &self.initial,
            &parent.support,
            actions,
            &mut owner,
            domain,
            exec,
        )
    }

    #[implements("FSpec-FR-809-AC-2", "FR-1012-AC-18")]
    pub(super) fn agrees(
        &self,
        timed: &TimedSystem<'_, '_>,
        exec: &EvalContext<'_>,
        cell: &Cell,
        claimed: &TimedCertificateCell,
    ) -> Result<bool, PlanRegionFailure> {
        let cut = cell.zone.dim().checked_sub(1).ok_or_else(broken)?;
        PlanZones {
            system: timed.system(),
            exec: RouteParts::of(exec),
            scale: &self.scale,
            cut,
        }
        .reads_cell(&cell.zone, false, claimed)
    }

    #[implements("FSpec-FR-809-AC-2", "FR-1012-AC-18")]
    pub(super) fn schedules(
        &self,
        system: &fsl_eval::simulation::model::ModelSystem<'_>,
        exec: &EvalContext<'_>,
        cell: &Cell,

        minimize_elapsed: bool,
        claimed: &[TimedCertificateCell],
    ) -> Result<super::timed_regions::Schedules, PlanRegionFailure> {
        let cut = cell.zone.dim().checked_sub(1).ok_or_else(broken)?;
        let mut owner = PlanZones {
            system,
            exec: RouteParts::of(exec),
            scale: &self.scale,
            cut,
        };
        let zone = owner.copy_zone(&cell.zone)?;
        let mut schedules = Vec::new();
        let mut rows = claimed.iter();

        for phase in owner.goal_cells(zone, &self.goals)? {
            let Some(claim) = rows.next() else {
                return Ok(None);
            };
            if !owner.reads_cell(&phase, false, claim)? {
                return Ok(None);
            }
            let witness = owner.witness(phase, minimize_elapsed)?;
            owner.reserve(&mut schedules, 1)?;
            schedules.push(witness);
        }
        Ok((rows.next().is_none()).then_some(schedules))
    }
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-18")]
pub(super) fn project_support(
    system: &ModelSystem<'_>,
    parent: &[PlanScenario],
    histories: &[NativeWeightedPlanScenario],
    exec: &EvalContext<'_>,
) -> Result<Vec<PlanScenario>, PlanRegionFailure> {
    let mut scenarios = Vec::new();
    grow_policy_storage(
        &mut scenarios,
        histories.len(),
        exec,
    )?;
    for support in histories {
        let mut outcomes = Vec::new();
        grow_policy_storage(&mut outcomes, support.len(), exec)?;
        for actual in support {
            let (previous, index) = actual.predecessor.ok_or_else(broken)?;
            let previous = parent
                .get(previous)
                .and_then(|scenario| scenario.outcomes.get(index))
                .ok_or_else(broken)?;
            let last = actual.states.last().ok_or_else(broken)?;
            let state = system
            .clone_state_with_budget(last, system.identity_limits(), exec)
            .map_err(PolicyStateError::NativeKey)?;
            let probability =
                copy_policy_delay(&actual.probability, exec)?;
            let monitors =
                StepPolicy::copy_states(&previous.monitors, exec)?;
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

#[implements("FSpec-FR-809-AC-2", "FR-1012-AC-18")]
pub(super) fn representative_states(
    system: &ModelSystem<'_>,
    cell: &Cell,
    exec: &EvalContext<'_>,
) -> Result<Vec<ModelSimState>, PlanRegionFailure> {
    let history = cell
        .support
        .first()
        .and_then(|scenario| scenario.first())
        .ok_or_else(broken)?;
    let mut states = Vec::new();
    grow_policy_storage(
        &mut states,
        history.states.len(),
        exec,
    )?;
    for state in &history.states {
        let state = system
        .clone_state_with_budget(state, system.identity_limits(), exec)
        .map_err(PolicyStateError::NativeKey)?;
        states.push(state);
    }
    Ok(states)
}

fn broken() -> AutomatonError {
    AutomatonError::Invariant {
        invariant: "checker-weighted-plan-admits-its-original-timed-cells",
    }
}
// Settle additions to Core's checker-private weighted_timed module after the
// single reviewed parent merge. There is no candidate or support filter here.
impl Cell {
    pub(super) fn history_words(
        &self,
    ) -> impl Iterator<Item = &[filament_exact::StorageBox<ModelSimState>]> {
        self.support
            .iter()
            .flatten()
            .map(|history| history.states.as_slice())
    }
}

impl Timing {
    #[implements("FR-1012-AC-18", "FR-1012-AC-24")]
    pub(super) fn goal_regions(
        &self,
        system: &ModelSystem<'_>,
        exec: &EvalContext<'_>,
        cell: &Cell,
    ) -> Result<super::timed_regions::Regions, PlanRegionFailure> {
        let cut = cell.zone.dim().checked_sub(1).ok_or_else(broken)?;
        let mut owner = PlanZones {
            system,
            exec: RouteParts::of(exec),
            scale: &self.scale,
            cut,
        };
        let zone = owner.copy_zone(&cell.zone)?;
        let phases = owner.goal_cells(zone, &self.goals)?;
        let scale = owner.add_dense(&self.scale, &Integer::zero())?;
        Ok(super::timed_regions::Regions { scale, cut, phases })
    }
}
