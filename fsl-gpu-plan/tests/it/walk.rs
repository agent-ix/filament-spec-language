// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full trace parity for the supplied checked-walk backend.

use std::cell::Cell;

use filament_exact::{Cancel, CancelCause};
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
use fsl_eval::simulation::{replay_with, ExpansionLimit, StopReason, BOUND_POSITIONS};
use fsl_gpu_plan::walk::{CudaWalk, ParallelWalk};
use fsl_semantics::model::observation::DocumentRef;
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

enum Probe<'a> {
    Decline,
    Corrupt,
    Short,
    Fail(&'a Cell<usize>),
    Interrupt,
}

impl SampledWalkBackend for Probe<'_> {
    type Error = std::io::Error;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error> {
        match self {
            Self::Decline => Ok(None),
            Self::Fail(calls) => {
                calls.set(calls.get() + 1);
                Err(std::io::Error::other("device fault"))
            }
            Self::Interrupt => {
                cancel.cancel(CancelCause::Requested);
                Ok(None)
            }
            Self::Short => Ok(Some(vec![0; chunk.input().len() - 1])),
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
    assert!(matches!(
        sample_model_runs_with_walk_backend(
            &model,
            BOUND_POSITIONS,
            &sampler,
            runs,
            || false,
            &mut ctx,
            &mut Probe::Short,
        ),
        Err(SampledWalkError::MalformedPaths)
    ));

    // One byte below the combined input/output ceiling for three lanes.
    let limited = sample_model_runs_with_walk_backend(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        &mut ctx,
        &mut CudaWalk::new(23),
    )
    .unwrap();
    assert!(!limited.used_backend);
    assert_equal(&model, &expected, &limited.draw, &mut ctx);
}

#[test]
#[trace("FR-1072-AC-2", "FR-1072-AC-3")]
fn native_stopped_prefix_wins_over_a_failed_or_interrupted_dispatch() {
    let world = world();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let sampler = sampler();
    let runs = SampledRuns {
        seed: 5,
        samples: 3,
        max_steps: 3,
    };
    for prefix in [0, 1] {
        let mut next = 0;
        let poll = || {
            let stop = next == prefix;
            next += 1;
            stop
        };
        let mut reference_next = 0;
        let reference_poll = || {
            let stop = reference_next == prefix;
            reference_next += 1;
            stop
        };
        let expected = sample_model_runs(
            &model,
            BOUND_POSITIONS,
            &sampler,
            runs,
            reference_poll,
            &mut ctx,
        )
        .unwrap();
        let calls = Cell::new(0);
        let actual = sample_model_runs_with_walk_backend(
            &model,
            BOUND_POSITIONS,
            &sampler,
            runs,
            poll,
            &mut ctx,
            &mut Probe::Fail(&calls),
        )
        .unwrap();
        assert_eq!(calls.get(), prefix);
        assert!(!actual.used_backend);
        assert_eq!(actual.draw.traces.len(), prefix);
        assert_eq!(next, reference_next);
        assert_equal(&model, &expected, &actual.draw, &mut ctx);
    }

    let native_bounds = route::bounds(AMPLE);
    let mut native_ctx = route::root(&native_bounds);
    let native = sample_model_runs(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || {
            native_bounds.cancel().cancel(CancelCause::Requested);
            false
        },
        &mut native_ctx,
    );
    let interrupted = sample_model_runs_with_walk_backend(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        &mut ctx,
        &mut Probe::Interrupt,
    );
    assert!(
        bounds.cancel().poll(),
        "the dispatch reached its interruption"
    );
    match (native, interrupted) {
        (Err(expected), Err(SampledWalkError::Native(actual))) => assert_eq!(actual, expected),
        (Ok(expected), Ok(actual)) => {
            assert!(!actual.used_backend);
            assert_eq!(actual.draw.stopped, expected.stopped);
            assert_eq!(actual.draw.stop_limits, expected.stop_limits);
            assert_eq!(actual.draw.coverage, expected.coverage);
            assert_eq!(actual.draw.traces.len(), expected.traces.len());
        }
        _ => panic!("interrupted dispatch changed the native outcome"),
    }
}

#[test]
#[trace("FR-1072-AC-3")]
fn canonical_initials_terminal_paths_and_findings_match_native() {
    let mut world = World::build_with_context(
        &ring(
            1,
            2,
            false,
            "pre Enabled using v on M::Cell::step { self.v = 0 }\n\
             invariant Zero using v on M::Cell at current { self.v = 0 }",
        ),
        &fsl_cst::ParserContext::new(),
    )
    .unwrap();
    let other = DocumentRef {
        authority: "bench".to_owned(),
        identity: "s1".to_owned(),
    };
    world.snapshots.insert(
        other.clone(),
        br#"{
        "format":"filament.state.snapshot/v1",
        "identity":{"authority":"bench","identity":"s1"},
        "observation":"current","model":{"identity":"bench/ring"},
        "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":"ix://bench/ring/cells","complete":true,
            "objects":[{"key":"c0","type":"ix://bench/ring/Cell","fields":{"v":{"integer":"1"}}}]}]
    }"#
        .to_vec(),
    );
    world.initial.insert(0, other);
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let sampler = sampler();
    let runs = SampledRuns {
        seed: 2,
        samples: 4,
        max_steps: 3,
    };
    let expected =
        sample_model_runs(&model, BOUND_POSITIONS, &sampler, runs, || false, &mut ctx).unwrap();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()
        .unwrap();
    let actual = sample_model_runs_with_walk_backend(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        &mut ctx,
        &mut ParallelWalk::new(&pool),
    )
    .unwrap();
    assert!(actual.used_backend);
    assert_ne!(actual.draw.traces[0].initial, actual.draw.traces[1].initial);
    assert_eq!(actual.draw.traces[0].initial, actual.draw.traces[2].initial);
    assert!(actual
        .draw
        .traces
        .iter()
        .any(|trace| trace.steps.is_empty()));
    assert!(actual
        .draw
        .traces
        .iter()
        .any(|trace| trace.steps.len() == 1));
    assert!(actual
        .draw
        .traces
        .iter()
        .all(|trace| !trace.findings.is_empty()
            && trace.provenance.as_ref().unwrap().stopped == StopReason::NoSuccessors));
    assert_equal(&model, &expected, &actual.draw, &mut ctx);
}

#[test]
#[trace("FR-1072-AC-3")]
fn stopped_expansions_keep_their_limits_and_later_samples() {
    let world = world();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let mut request = world.simulation();
    request.limits.expansion.max_candidates = 1;
    let model = ModelSystem::new(request, &mut ctx).unwrap();
    let sampler = sampler();
    let runs = SampledRuns {
        seed: 5,
        samples: 3,
        max_steps: 3,
    };
    let expected =
        sample_model_runs(&model, BOUND_POSITIONS, &sampler, runs, || false, &mut ctx).unwrap();
    let calls = Cell::new(0);
    let actual = sample_model_runs_with_walk_backend(
        &model,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        &mut ctx,
        &mut Probe::Fail(&calls),
    )
    .unwrap();
    assert_eq!(calls.get(), 0);
    assert!(!actual.used_backend);
    assert_eq!(actual.draw.traces.len(), 3);
    assert_eq!(
        actual.draw.stop_limits,
        vec![Some(ExpansionLimit::MaxCandidates); 3]
    );
    assert_equal(&model, &expected, &actual.draw, &mut ctx);
}
