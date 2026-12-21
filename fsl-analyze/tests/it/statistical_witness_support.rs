// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared sampled-witness replay helper for integration targets.

use filament_checked::model::probabilistic::ProbScheduler;
use filament_exact::Cancel;
use fsl_analyze::statistical::witness_reader;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::statistical::{
    replay_sampled_witness, SampledWitness, SampledWitnessRefusal, SampledWitnessReplay,
    StatisticalProvenance, WitnessReplay,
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
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let cancel = Cancel::new();
    let checked = world.claim(claim);
    let ProbScheduler::Workload(name) = &checked.scheduler() else {
        panic!("a workload claim");
    };
    let evaluator_model = world.package.checked().probabilistic_model();
    let workload = evaluator_model
        .workload(name)
        .expect("the workload is declared");
    let mut reader = witness_reader(&system, &world.package, checked, &sampler(), &cancel)
        .expect("the claim is read");
    replay_sampled_witness(
        &WitnessReplay {
            system: &system,
            timed: None,
            workload,
            provenance,
            cancel: &cancel,
        },
        witness,
        &mut reader,
    )
}
