// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared bounded probability witness copies and sampled replay for integration targets.
#![allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]

use filament_checked::model::probabilistic::ProbScheduler;
use fsl_analyze::statistical::witness_reader;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::statistical::{
    replay_sampled_witness, MeasureHorizon, MeasureValue, SampledWitness, SampledWitnessRefusal,
    SampledWitnessReplay, StatisticalProvenance, WitnessReplay, WitnessValue,
};
use fsl_replay::{
    ProbabilisticCounterexample, ProbabilisticSchedulerChoice, ProbabilityWitnessPath,
    ProbabilityWitnessStep,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_storage, FixtureCheckedCopy, FixtureContext,
};

use crate::prob_world::World;

pub(crate) fn sampler() -> filament_semantic_value::selection::DefinitionRef {
    filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("a valid DefinitionRef")
}

/// `witness` replayed over `world` under `provenance`, reading `claim`.
pub(crate) fn replay(
    world: &World,
    claim: &str,
    provenance: &StatisticalProvenance,
    witness: &SampledWitness,
) -> Result<SampledWitnessReplay, SampledWitnessRefusal> {
    let root = crate::route::TestRoot::new();
    let system =
        ModelSystem::new(world.subject().simulation, &mut root.exec()).expect("the subject admits");
    let checked = world.claim(claim);
    let ProbScheduler::Workload(name) = &checked.scheduler() else {
        panic!("a workload claim");
    };
    let evaluator_model = world.package.checked().probabilistic_model();
    let workload = evaluator_model
        .workload(name)
        .expect("the workload is declared");
    let mut reader = witness_reader(&system, &world.package, checked, &sampler(), root.exec())
        .expect("the claim is read");
    replay_sampled_witness(
        &WitnessReplay {
            system: &system,
            timed: None,
            workload,
            provenance,
        },
        witness,
        &mut reader,
        &mut root.exec(),
    )
}

pub(crate) fn copy_value(value: &WitnessValue) -> WitnessValue {
    match value {
        WitnessValue::Event(value) => WitnessValue::Event(*value),
        WitnessValue::Fraction(value) => WitnessValue::Fraction(value.fixture_copy()),
        WitnessValue::Measure(MeasureValue::Value(value)) => {
            WitnessValue::Measure(MeasureValue::Value(value.fixture_copy()))
        }
        WitnessValue::Measure(MeasureValue::Censored { horizon }) => {
            WitnessValue::Measure(MeasureValue::Censored {
                horizon: horizon.as_ref().map(|horizon| match horizon {
                    MeasureHorizon::Steps(steps) => MeasureHorizon::Steps(*steps),
                    MeasureHorizon::Time { value, unit } => MeasureHorizon::Time {
                        value: value.fixture_copy(),
                        unit: unit.clone(),
                    },
                }),
            })
        }
        WitnessValue::Undefined(evaluation) => WitnessValue::Undefined(
            evaluation
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("the fixture undefined evaluation fits"),
        ),
    }
}

pub(crate) fn copy_witness(witness: &SampledWitness) -> SampledWitness {
    SampledWitness {
        test: witness.test,
        trace: witness.trace,
        steps: witness.steps.clone(),
        end: witness.end.clone(),
        path_probability: witness.path_probability.fixture_copy(),
        value: copy_value(&witness.value),
        wire: witness.wire.clone(),
    }
}

pub(crate) fn copy_provenance(provenance: &StatisticalProvenance) -> StatisticalProvenance {
    use fsl_replay_base::statistical::verdict::TestProvenance;
    StatisticalProvenance {
        seed: provenance.seed,
        sampler: provenance.sampler.clone(),
        timed_horizon: provenance
            .timed_horizon
            .as_ref()
            .map(FixtureCheckedCopy::fixture_copy),
        delay_grid_bits: provenance.delay_grid_bits,
        max_sample_steps: provenance.max_sample_steps,
        tests: provenance
            .tests
            .iter()
            .map(|test| TestProvenance {
                index: test.index,
                initial: test.initial,
                binding: test.binding.clone(),
                reference: test.reference.as_ref().map(|reference| {
                    copy_reference(reference, fixture_bounds(), fixture_storage())
                }),
                binding_wire: test.binding_wire.clone(),
                traces: test.traces,
            })
            .collect(),
    }
}

/// Copy a path step under the fixture's native model bounds and storage.
pub(crate) fn copy_step(
    system: &ModelSystem<'_>,
    step: &ProbabilityWitnessStep,
    fixture: &FixtureContext,
) -> ProbabilityWitnessStep {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let bounds = fixture.bounds();
    let storage = fixture.storage();
    ProbabilityWitnessStep {
        choice: step.choice.clone(),
        action: step.action.as_ref().map(|action| {
            system
                .clone_scheduled_identity_within(action, identity, bounds, storage)
                .expect("the scheduled identity copies within fixture limits")
        }),
        transition: step.transition.as_ref().map(|transition| {
            system
                .clone_transition_within(transition, identity, bounds, storage)
                .expect("the transition copies within fixture limits")
        }),
        draw: step.draw.as_ref().map(|draw| {
            draw.iter()
                .map(|value| {
                    value
                        .checked_copy(bounds, storage)
                        .expect("the drawn value copies within fixture limits")
                })
                .collect()
        }),
        post: system
            .clone_state_within(&step.post, identity, bounds, storage)
            .expect("the post-state copies within fixture limits"),
        post_key: step.post_key.clone(),
        resolved: step.resolved.clone(),
        elapsed: step.elapsed.fixture_copy(),
    }
}

/// Copy exact witness evidence using an already admitted model subject.
pub(crate) fn copy_witness_with_system(
    system: &ModelSystem<'_>,
    witness: &ProbabilisticCounterexample,
) -> ProbabilisticCounterexample {
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let storage = fixture.storage();
    let copy = |reference| copy_reference(reference, bounds, storage);
    ProbabilisticCounterexample {
        item: witness.item.clone(),
        binding: witness.binding.as_ref().map(copy),
        instance: witness.instance.as_ref().map(copy),
        initial: system
            .clone_state_within(&witness.initial, Default::default(), bounds, storage)
            .expect("the initial state copies within fixture limits"),
        initial_key: witness.initial_key.clone(),
        scheduler: witness
            .scheduler
            .iter()
            .map(|(state, choice)| {
                let choice = match choice {
                    ProbabilisticSchedulerChoice::Deterministic(action) => {
                        ProbabilisticSchedulerChoice::Deterministic(action.clone())
                    }
                    ProbabilisticSchedulerChoice::Randomized(distribution) => {
                        ProbabilisticSchedulerChoice::Randomized(
                            distribution
                                .iter()
                                .map(|(action, weight)| (action.clone(), weight.fixture_copy()))
                                .collect(),
                        )
                    }
                };
                (state.clone(), choice)
            })
            .collect(),
        paths: witness
            .paths
            .iter()
            .map(|path| ProbabilityWitnessPath {
                steps: path
                    .steps
                    .iter()
                    .map(|step| copy_step(system, step, &fixture))
                    .collect(),
            })
            .collect(),
        subsystem: witness.subsystem.clone(),
    }
}

fn copy_reference(
    reference: &filament_exact::ObjectReference,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> filament_exact::ObjectReference {
    let universe = filament_exact::UniverseId::construct(
        reference.universe().root_type().clone(),
        bounds,
        storage,
    )
    .expect("the fixture universe fits the route bounds");
    let object_type = reference
        .object_type()
        .checked_copy(bounds, storage)
        .expect("the fixture object type fits the route bounds");
    let object = filament_exact::ObjectId::construct(
        reference.object().as_str().to_owned(),
        bounds,
        storage,
    )
    .expect("the fixture object identifier fits the route bounds");
    filament_exact::ObjectReference::construct(universe, object_type, object, bounds, storage)
        .expect("the fixture reference fits the route bounds")
}
