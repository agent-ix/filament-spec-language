// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full trace parity for the supplied checked-walk backend.

use std::convert::Infallible;

use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::selection::DefinitionRef;
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::walk::{
    sample_model_runs_with_walk_backend, SampledWalkBackend, SampledWalkError, WalkChunk,
};
use fsl_eval::simulation::model::{sample_model_runs, ModelSystem, SampledDraw, SampledRuns};
use fsl_eval::simulation::{replay_with, BOUND_POSITIONS};
use fsl_gpu_plan::walk::{CudaWalk, ParallelWalk};
use ix_trace_rs::trace;

fn sampler() -> DefinitionRef {
    DefinitionRef::new("filament", "filament.simulation.sampler/v1").unwrap()
}

fn world() -> World {
    World::build_with_context(&ring(2, 2, false, ""), &fsl_cst::ParserContext::new()).unwrap()
}

fn assert_equal(
    model: &ModelSystem<'_>,
    expected: &SampledDraw,
    actual: &SampledDraw,
    ctx: &mut EvalContext<'_>,
) {
    assert_eq!(expected.coverage, actual.coverage);
    assert_eq!(expected.stop_limits, actual.stop_limits);
    assert_eq!(expected.stopped, actual.stopped);
    assert_eq!(expected.traces.len(), actual.traces.len());
    for (expected, actual) in expected.traces.iter().zip(&actual.traces) {
        assert_eq!(actual.initial, expected.initial);
        assert_eq!(actual.steps, expected.steps);
        assert_eq!(actual.provenance, expected.provenance);
        assert_eq!(actual.findings.len(), expected.findings.len());
        for (expected, actual) in expected.findings.iter().zip(&actual.findings) {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.depth, expected.depth);
            assert!(model
                .findings_equal(
                    &actual.findings,
                    &expected.findings,
                    ctx.bounds(),
                    ctx.builder()
                )
                .unwrap());
        }
        let bounds = ctx.bounds();
        let storage = ctx.builder().clone();
        replay_with(
            model,
            actual,
            IdentityLimits::default(),
            |current, recorded| model.findings_equal(current, recorded, bounds, &storage),
            ctx,
        )
        .expect("the complete settled trace replays");
    }
}

fn parity<B: SampledWalkBackend>(backend: &mut B, count: u64) {
    let world = world();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let runs = SampledRuns {
        seed: 719,
        samples: count,
        max_steps: 17,
    };
    let sampler = sampler();
    let expected =
        sample_model_runs(&model, BOUND_POSITIONS, &sampler, runs, || false, &mut ctx).unwrap();
    let actual = sample_model_runs_with_walk_backend(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        &mut ctx,
        backend,
    )
    .unwrap();
    assert!(actual.used_backend, "the closed checked ring must dispatch");
    assert_equal(&model, &expected, &actual.draw, &mut ctx);
}

#[test]
#[trace("FR-1072-AC-3")]
fn compiled_walk_replays_the_native_trace_order_and_coverage() {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()
        .unwrap();
    parity(&mut ParallelWalk::new(&pool), 9);
}

#[test]
#[ignore = "requires a qualified CUDA device"]
#[trace("FR-1072-AC-3")]
fn cuda_walk_replays_the_native_trace_order_and_coverage() {
    parity(&mut CudaWalk::new(8 * 257), 257);
}

enum Probe {
    Decline,
    Corrupt,
}

impl SampledWalkBackend for Probe {
    type Error = Infallible;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        _: &Cancel,
    ) -> Result<Option<Vec<u32>>, Infallible> {
        match self {
            Self::Decline => Ok(None),
            Self::Corrupt => {
                let mut words: Vec<_> = chunk
                    .input()
                    .iter()
                    .map(|&word| chunk.cpu_word(word))
                    .collect();
                words[0] ^= 1;
                Ok(Some(words))
            }
        }
    }
}

#[test]
#[trace("FR-1072-AC-2", "FR-1072-AC-3")]
fn unavailable_walk_falls_back_and_a_wrong_path_cannot_settle() {
    let world = world();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let runs = SampledRuns {
        seed: 51,
        samples: 3,
        max_steps: 3,
    };
    let sampler = sampler();
    let expected =
        sample_model_runs(&model, BOUND_POSITIONS, &sampler, runs, || false, &mut ctx).unwrap();
    let fallback = sample_model_runs_with_walk_backend(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        &mut ctx,
        &mut Probe::Decline,
    )
    .unwrap();
    assert!(!fallback.used_backend);
    assert_equal(&model, &expected, &fallback.draw, &mut ctx);

    let wrong = sample_model_runs_with_walk_backend(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        &mut ctx,
        &mut Probe::Corrupt,
    );
    assert!(matches!(
        wrong,
        Err(SampledWalkError::Disagreement { trace: 0, step: 1 })
    ));
}
