// SPDX-License-Identifier: AGPL-3.0-or-later
//! Extract the small ring's table from the native sampler's ordered expansions.

use filament_exact::Value;
use filament_semantic_value::selection::DefinitionRef;
use fsl_bench::world::World;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    sample_model_runs, sample_model_walk_observed_keyed, ModelSimState, ModelSystem,
    ModelWalkSettings, SampledRuns, WalkMemo,
};
use fsl_eval::simulation::{
    ObservedSample, ObserverDecision, SampleExpansion, StateKey, StopReason, TransitionSystem,
    BOUND_POSITIONS,
};

use super::{HIT_STATE, SEED, VISITED};

const STATES: usize = 4;
const MAX_CONCRETE_STATES: usize = 16;

pub(super) struct Ring {
    pub rows: [[u32; 2]; STATES],
    keys: [StateKey; STATES],
}

impl Ring {
    pub fn checked(
        world: &World,
        system: &ModelSystem<'_>,
        sampler: &DefinitionRef,
        ctx: &mut EvalContext<'_>,
    ) -> Self {
        let [initial] = system
            .initial_states(ctx)
            .expect("the ring initial state admits")
        else {
            panic!("the ring requires one initial state");
        };
        assert_eq!(rank(world, initial), 0);
        let mut pending = vec![(0, initial.clone())];
        let mut keys = [const { None }; STATES];
        let mut rows = [None; STATES];
        let mut cursor = 0;

        // A rank has one canonical identity but can be reached with
        // different native payloads. Expand each distinct payload and
        // require it to have the same ordered row before using the rank.
        while let Some((state, current)) = pending.get(cursor).cloned() {
            cursor += 1;
            let settings = ModelWalkSettings {
                position_limit: BOUND_POSITIONS,
                sampler,
                seed: SEED,
                trace: 0,
                max_steps: 0,
            };
            let result = sample_model_walk_observed_keyed(
                system,
                &current,
                settings,
                &WalkMemo::new(),
                |observation, _| {
                    assert_eq!(observation.step, 0);
                    assert_eq!(
                        &*keys[state].get_or_insert_with(|| observation.key.clone()),
                        observation.key
                    );
                    let SampleExpansion::Complete {
                        ref successors,
                        findings,
                    } = observation.expansion
                    else {
                        panic!("a reachable ring expansion stopped");
                    };
                    assert!(findings.is_empty(), "the ring has no expansion findings");
                    let mut successors = successors.iter();
                    let row = std::array::from_fn(|_| {
                        let next = successors.next().expect("the ring has two successors");
                        let rank = rank(world, next.state);
                        assert_eq!(
                            &*keys[rank].get_or_insert_with(|| next.key.clone()),
                            next.key
                        );
                        if !pending.iter().any(|(prior_rank, prior)| {
                            *prior_rank == rank && system.same_successor_payload(prior, next.state)
                        }) {
                            assert!(pending.len() < MAX_CONCRETE_STATES, "ring closure bound");
                            pending.push((rank, next.state.clone()));
                        }
                        u32::try_from(rank).expect("the ring has four ranks")
                    });
                    assert!(
                        successors.next().is_none(),
                        "the ring has only two successors"
                    );
                    assert_eq!(*rows[state].get_or_insert(row), row);
                    ObserverDecision::Stop
                },
                ctx,
            )
            .expect("the ring's canonical expansion admits");
            assert!(matches!(result, ObservedSample::ObserverStopped(_)));
        }

        let keys = keys.map(|key| key.expect("all four ring ranks have a canonical key"));
        for (rank, key) in keys.iter().enumerate() {
            assert!(
                !keys[..rank].contains(key),
                "each ring rank has a distinct identity"
            );
        }
        Self {
            rows: rows.map(|row| row.expect("all four ring ranks have a closed row")),
            keys,
        }
    }

    pub fn packed_rows(&self) -> u32 {
        self.rows
            .iter()
            .flatten()
            .rev()
            .fold(0, |word, rank| (word << 2) | rank)
    }

    pub fn native(
        &self,
        system: &ModelSystem<'_>,
        sampler: &DefinitionRef,
        samples: usize,
        max_steps: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Vec<u32> {
        let draw = sample_model_runs(
            system,
            BOUND_POSITIONS,
            sampler,
            SampledRuns {
                seed: SEED,
                samples: u64::try_from(samples).expect("trace count fits u64"),
                max_steps,
            },
            || false,
            ctx,
        )
        .expect("the checked native sample admits");
        assert!(draw.stopped.is_none());
        assert_eq!(draw.traces.len(), samples);
        draw.traces
            .into_iter()
            .enumerate()
            .map(|(index, trace)| {
                assert_eq!(trace.initial, self.keys[0]);
                assert_eq!(trace.steps.len(), max_steps);
                assert!(trace.findings.is_empty());
                let provenance = trace.provenance.expect("native sample provenance");
                assert_eq!(provenance.seed, SEED);
                assert_eq!(provenance.trace, u64::try_from(index).unwrap());
                assert_eq!(&provenance.sampler, sampler);
                assert_eq!(provenance.stopped, StopReason::StepLimit);
                let last = trace.steps.last().map_or(&trace.initial, |step| &step.key);
                let rank = self
                    .keys
                    .iter()
                    .position(|key| key == last)
                    .expect("the native endpoint stays in the closed ring");
                let hit = &self.keys[HIT_STATE as usize];
                let visited =
                    &trace.initial == hit || trace.steps.iter().any(|step| &step.key == hit);
                rank as u32 | if visited { VISITED } else { 0 }
            })
            .collect()
    }
}

fn rank(world: &World, state: &ModelSimState) -> usize {
    let cells = &state.state().populations[&world.population];
    let field = world.key("Cell/v");
    assert_eq!(cells.len(), 2);
    let bit = |key| {
        let Value::Integer(value) = cells[key].fields[&field].as_ref() else {
            panic!("the checked ring stores integer cells");
        };
        let bit = value.to_u64().expect("ring value is nonnegative");
        assert!(bit <= 1);
        bit as usize
    };
    bit("c0") | (bit("c1") << 1)
}
