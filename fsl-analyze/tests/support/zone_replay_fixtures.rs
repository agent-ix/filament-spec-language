// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the zone_replay tests that other binaries use. A binary that does not hold those tests loads this file as `crate::zone_replay`.

use crate::timed_world::World;
use crate::zone_support::exact;
use filament_exact::Rational;
use fsl_eval::simulation::model::TimedState;
use fsl_eval::simulation::model::TimedSystem;
use fsl_eval::simulation::ExplorationLimits;
use fsl_replay::CounterexampleKind;
use fsl_replay::Lasso;
use fsl_replay::ModelStep;
use fsl_replay::ModelTraceReplayResult;
use fsl_replay::ModelTraceSettlement;
use fsl_replay::ReplayRefusal;
use fsl_replay::StrongFairnessHint;
use fsl_replay::TemporalCounterexample;

/// Replay `payload` over `world`'s timed subject: as its first clause's
/// counterexample, or as a derived item's when `derived`.
pub(crate) fn replay_on(
    world: &World,
    payload: &TemporalCounterexample,
    derived: bool,
    exploration: &ExplorationLimits,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    replay_with_hints(world, payload, derived, exploration).map(|(settlement, _)| settlement)
}

/// [`replay_on`] with the FR-133 hints of a reproduced lasso.
pub(crate) fn replay_with_hints(
    world: &World,
    payload: &TemporalCounterexample,
    derived: bool,
    exploration: &ExplorationLimits,
) -> Result<(ModelTraceSettlement, Vec<StrongFairnessHint>), ReplayRefusal> {
    let node = &world.package.checked().temporal_clauses()[0];
    let request = world.request();
    let subject =
        fsl_replay::checked_subject(&request, Vec::new()).expect("the native timed subject");
    let (key, occurrence) = if derived {
        crate::model_settle_support::model_anchor(crate::timed_world::PACKAGE)
    } else {
        (node.identity().clone(), fsl_replay::node_occurrence(node))
    };
    let replayed = fsl_replay::replay_timed_counterexample(
        &subject,
        &fsl_replay::TimedReplay {
            model: "M".to_owned(),
            exploration: *exploration,
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            digital: false,
        },
        &crate::model_settle_support::envelope_at(payload.clone(), key, occurrence),
        &filament_exact::Cancel::new(),
    )?;
    Ok((replayed.settlement, replayed.hints))
}

pub(crate) fn replay(
    world: &World,
    payload: &TemporalCounterexample,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    let derived = matches!(
        payload.kind,
        CounterexampleKind::Deadlock | CounterexampleKind::TimeLock
    );
    replay_on(world, payload, derived, &ExplorationLimits::default())
}

pub(crate) fn reproduced(settlement: &ModelTraceSettlement) -> bool {
    matches!(settlement, ModelTraceSettlement::Reproduced { .. })
}

/// The steps `moves` take from `world`'s initial state, each after its
/// delay, by the first step of the named operation enabled then.
pub(crate) fn walk(world: &World, moves: &[(&str, Rational)]) -> Vec<ModelStep> {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let mut state: TimedState = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let mut steps = Vec::new();
    for (operation, delay) in moves {
        state = timed
            .delay(&state, delay)
            .expect("decided")
            .expect("an admissible delay");
        let (step, next) = timed
            .steps(&state)
            .expect("decided")
            .into_iter()
            .find(|(step, _)| step.operation().contains(&format!("Call/{operation}\"")))
            .unwrap_or_else(|| panic!("`{operation}` is enabled"));
        steps.push(ModelStep {
            transition: step.transition().clone(),
            post_state: timed.state_key(&next).expect("a key"),
            delay: Some(delay.clone()),
        });
        state = next;
    }
    steps
}

/// A counterexample of `kind` with `prefix`, over `world`'s instance `c`.
pub(crate) fn payload(
    world: &World,
    prefix: Vec<ModelStep>,
    kind: CounterexampleKind,
    lasso: Option<Lasso>,
) -> TemporalCounterexample {
    let system = world.system();
    let node = &world.package.checked().temporal_clauses()[0];
    let instance = system
        .instances(&node.clause().over().1)
        .expect("instances")
        .remove(0);
    TemporalCounterexample {
        initial_state: 0,
        prefix,
        over_binding: Some(instance),
        fairness: node.clause().fairness().to_vec(),
        kind,
        lasso,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

pub(crate) fn whole(value: i64) -> Rational {
    exact(value, 1)
}

/// A replay result with no hints.
pub(crate) fn replayed(settlement: ModelTraceSettlement) -> ModelTraceReplayResult {
    ModelTraceReplayResult {
        settlement,
        hints: Vec::new(),
        terminals: Default::default(),
    }
}
