// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full trace parity for the supplied checked-walk backend.

use std::cell::Cell;
use std::num::{NonZeroU64, NonZeroUsize};

#[path = "walk/guided_timing.rs"]
mod guided_timing;

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::selection::DefinitionRef;
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{Operation, World, AMPLE};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::walk::{
    sample_model_runs_with_walk_backend, SampledWalkBackend, SampledWalkError, WalkChunk,
};
use fsl_eval::simulation::model::{
    run_guided_model_suite, run_guided_model_suite_with_walk_backend, sample_model_runs,
    BoundedCoverageClosure, BoundedCoverageLimits, BoundedCoverageStop, GuidedSuiteRequest,
    GuidedSuiteStop, GuidedWalkProbeFailure, GuidedWalkProbeLimits, ModelSystem, SampledDraw,
    SampledRuns,
};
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

struct GuidedBackend<B> {
    inner: B,
    attempted: usize,
    completed: Vec<(usize, u32)>,
}

impl<B: SampledWalkBackend> SampledWalkBackend for GuidedBackend<B> {
    type Error = B::Error;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error> {
        self.attempted += 1;
        let result = self.inner.execute(chunk, cancel)?;
        if result.is_some() {
            self.completed.push((chunk.input().len(), chunk.steps()));
        }
        Ok(result)
    }
}

fn guided_world(jump_target: u8) -> World {
    // Both roots lie on the four-state cycle. Only state zero branches, so
    // the native exact continuation search can close through both horizons.
    let mut fixture = ring(
        1,
        4,
        false,
        &format!(
            "pre CanJump using v on M::Cell::jump {{ self.v = 0 }}\n\
             post Jump using v on M::Cell::jump {{ self.v = {jump_target} }}"
        ),
    );
    fixture.operations.push(Operation {
        name: "jump".to_owned(),
        parameters: Vec::new(),
        modifies: vec!["v".to_owned()],
    });
    let mut world = World::build_with_context(&fixture, &fsl_cst::ParserContext::new()).unwrap();
    let other = DocumentRef {
        authority: "bench".to_owned(),
        identity: "s1".to_owned(),
    };
    let root = String::from_utf8(world.snapshots[&world.initial[0]].clone()).unwrap();
    let second =
        root.replace("\"s0\"", "\"s1\"")
            .replacen("\"integer\":\"0\"", "\"integer\":\"1\"", 1);
    world.snapshots.insert(other.clone(), second.into_bytes());
    world.initial.insert(0, other);
    world
}

fn guided_request(sampler: &DefinitionRef, horizon: usize, cases: usize) -> GuidedSuiteRequest<'_> {
    GuidedSuiteRequest {
        sampler,
        seed: 719,
        candidate_cases: cases,
        window_cases: NonZeroUsize::new(5).unwrap(),
        walk_horizon: horizon,
        coverage: BoundedCoverageLimits {
            horizon,
            max_path_steps: horizon,
            position_limit: BOUND_POSITIONS,
            max_contexts: 1024,
            max_transition_visits: 2048,
            max_suite_paths: 11,
            max_suite_steps: 11 * 17,
            max_report_bytes: 1 << 20,
        },
        proposals: None,
    }
}

fn guided_probe_limits() -> GuidedWalkProbeLimits {
    GuidedWalkProbeLimits {
        tile_cases: NonZeroU64::new(3).unwrap(),
        builder_bytes: 16 << 20,
        pending_bytes: 16 << 20,
        cache_bytes: 16 << 20,
        retained_bytes: 1 << 20,
        window_bytes: 1 << 20,
        window_steps: 5 * 17,
    }
}

fn guided_backend_parity<B: SampledWalkBackend>(backend: B, horizon: usize) {
    let world = guided_world(2);
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let sampler = sampler();
    let roots = sample_model_runs(
        &model,
        BOUND_POSITIONS,
        &sampler,
        SampledRuns {
            seed: 719,
            samples: 3,
            max_steps: 1,
        },
        || false,
        &mut ctx,
    )
    .unwrap();
    assert_ne!(roots.traces[0].initial, roots.traces[1].initial);
    assert_eq!(roots.traces[0].initial, roots.traces[2].initial);
    let request = || guided_request(&sampler, horizon, 11);
    let expected = run_guided_model_suite(&model, request(), &mut ctx).unwrap();
    assert_eq!(
        expected.coverage.closure,
        BoundedCoverageClosure::ClosedWithinBound
    );
    assert_eq!(expected.coverage.feasible_edges.len(), 5);
    assert_eq!(expected.coverage.feasible_pairs.len(), 6);
    assert!(!expected.coverage.observed_pairs.is_empty());

    let mut backend = GuidedBackend {
        inner: backend,
        attempted: 0,
        completed: Vec::new(),
    };
    let probe_limits = guided_probe_limits();
    let mut limited = request();
    limited.coverage.max_contexts = 2;
    let stopped = run_guided_model_suite_with_walk_backend(
        &model,
        limited,
        &mut ctx,
        probe_limits,
        &Cancel::new(),
        &mut backend,
    )
    .unwrap();
    assert_eq!(
        stopped.suite.coverage.closure,
        BoundedCoverageClosure::Undetermined(BoundedCoverageStop::ContextLimit(2))
    );
    assert!(matches!(
        stopped.suite.stopped,
        Some(GuidedSuiteStop::Denominator)
    ));
    assert!(stopped.suite.selected.is_empty());
    assert!(stopped.suite.coverage.observed_pairs.is_empty());
    assert_eq!(stopped.compared_windows, 0);
    assert_eq!(backend.attempted, 0);

    let actual = run_guided_model_suite_with_walk_backend(
        &model,
        request(),
        &mut ctx,
        probe_limits,
        &Cancel::new(),
        &mut backend,
    )
    .unwrap();
    assert!(actual.suite.stopped.is_none(), "{:?}", actual.suite.stopped);
    assert!(actual.failure.is_none(), "{:?}", actual.failure);
    assert_eq!(actual.compared_windows, 3);
    assert_eq!(actual.suite.selected, expected.selected);
    assert_eq!(actual.suite.coverage, expected.coverage);
    let chunks: Vec<_> = [3, 2, 3, 2, 1]
        .into_iter()
        .flat_map(|lanes| {
            [(lanes, 16), (lanes, 1)]
                .into_iter()
                .take(horizon.div_ceil(16))
        })
        .collect();
    assert_eq!(backend.attempted, chunks.len());
    assert_eq!(backend.completed, chunks);
}

#[test]
#[trace("FR-1074-AC-2")]
fn guided_backend_parallel_matches_native_tiled_windows() {
    for width in [1, 2, 4] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(width)
            .build()
            .unwrap();
        for horizon in [16, 17] {
            guided_backend_parity(ParallelWalk::new(&pool), horizon);
        }
    }
}

#[test]
#[ignore = "requires a qualified CUDA device"]
#[trace("FR-1074-AC-2")]
fn guided_backend_cuda_matches_native_tiled_windows() {
    for horizon in [16, 17] {
        guided_backend_parity(CudaWalk::new(3 * 2 * size_of::<u32>()), horizon);
    }
}

#[test]
#[trace("FR-1074-AC-2", "FR-1074-AC-3")]
fn guided_regression_three_lane_tile_fits_its_exact_host_budget() {
    let world = guided_world(2);
    let sampler = sampler();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let request = || guided_request(&sampler, 2, 3);
    let native = run_guided_model_suite(&model, request(), &mut ctx).unwrap();
    // Three lanes of eight packed words for retained window paths and tile
    // paths, plus three 128-bit choice tapes and two three-word transfers.
    let exact = 3 * (2 * 8 * size_of::<u32>() + size_of::<u128>() + 2 * size_of::<u32>());
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap();
    for bytes in [exact, exact - 1] {
        let mut backend = GuidedBackend {
            inner: ParallelWalk::new(&pool),
            attempted: 0,
            completed: Vec::new(),
        };
        let result = run_guided_model_suite_with_walk_backend(
            &model,
            request(),
            &mut ctx,
            GuidedWalkProbeLimits {
                window_bytes: bytes,
                ..guided_probe_limits()
            },
            &Cancel::new(),
            &mut backend,
        )
        .unwrap();
        let admitted = usize::from(bytes == exact);
        assert_eq!(backend.attempted, admitted);
        assert_eq!(result.compared_windows, admitted);
        assert!(result.failure.is_none());
        assert!(result.suite.stopped.is_none());
        assert_eq!(result.suite.selected, native.selected);
        assert_eq!(result.suite.coverage, native.coverage);
    }
}

#[derive(Clone, Copy)]
enum LateGuidedReply {
    Short,
    WrongRank,
    NativeDeadline,
}

struct LateGuidedTile<'a> {
    reply: LateGuidedReply,
    calls: usize,
    native_cancel: &'a Cancel,
}

impl SampledWalkBackend for LateGuidedTile<'_> {
    type Error = std::convert::Infallible;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        _: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error> {
        self.calls += 1;
        let mut words: Vec<_> = chunk
            .input()
            .iter()
            .map(|&word| chunk.cpu_word(word))
            .collect();
        // At horizon two, the fourth chunk is the last tile of window two.
        if self.calls == 4 {
            match self.reply {
                LateGuidedReply::Short => {
                    words.pop();
                }
                LateGuidedReply::WrongRank => words[0] ^= 1,
                LateGuidedReply::NativeDeadline => {
                    self.native_cancel.cancel(CancelCause::Deadline);
                    words.pop();
                }
            }
        }
        Ok(Some(words))
    }
}

#[test]
#[trace("FR-1074-AC-2", "FR-1074-AC-3")]
fn guided_regression_late_tile_withholds_an_improving_window() {
    let world = guided_world(2);
    let sampler = sampler();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let prefix = run_guided_model_suite(&model, guided_request(&sampler, 2, 5), &mut ctx).unwrap();
    let full = run_guided_model_suite(&model, guided_request(&sampler, 2, 11), &mut ctx).unwrap();
    assert_eq!(prefix.selected.len(), 1);
    assert!((5..8).contains(&full.selected[1].ordinal));
    assert!(full.coverage.observed_pairs.len() > prefix.coverage.observed_pairs.len());

    for reply in [
        LateGuidedReply::Short,
        LateGuidedReply::WrongRank,
        LateGuidedReply::NativeDeadline,
    ] {
        let native = route::bounds(AMPLE);
        let mut ctx = route::root(&native);
        let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
        let mut backend = LateGuidedTile {
            reply,
            calls: 0,
            native_cancel: native.cancel(),
        };
        let result = run_guided_model_suite_with_walk_backend(
            &model,
            guided_request(&sampler, 2, 11),
            &mut ctx,
            guided_probe_limits(),
            &Cancel::new(),
            &mut backend,
        )
        .unwrap();
        assert_eq!(backend.calls, 4);
        assert_eq!(result.compared_windows, 1);
        assert_eq!(result.suite.selected, prefix.selected);
        assert_eq!(result.suite.coverage, prefix.coverage);
        match reply {
            LateGuidedReply::Short => {
                assert!(matches!(
                    result.suite.stopped,
                    Some(GuidedSuiteStop::WalkProbe)
                ));
                assert!(matches!(
                    result.failure,
                    Some(GuidedWalkProbeFailure::Candidate(
                        SampledWalkError::MalformedPaths
                    ))
                ));
            }
            LateGuidedReply::WrongRank => {
                assert!(matches!(
                    result.suite.stopped,
                    Some(GuidedSuiteStop::WalkProbe)
                ));
                assert!(matches!(
                    result.failure,
                    Some(GuidedWalkProbeFailure::Candidate(
                        SampledWalkError::Disagreement { trace: 8, step: 1 }
                    ))
                ));
            }
            LateGuidedReply::NativeDeadline => {
                assert!(matches!(
                    result.suite.stopped,
                    Some(GuidedSuiteStop::Cancelled(CancelCause::Deadline))
                ));
                assert!(result.failure.is_none());
            }
        }
    }
}

#[test]
#[trace("FR-1074-AC-2", "FR-1074-AC-3")]
fn guided_regression_private_caps_and_cancellation_admit_no_tiles() {
    let world = guided_world(2);
    let sampler = sampler();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let request = || guided_request(&sampler, 2, 11);
    let expected = run_guided_model_suite(&model, request(), &mut ctx).unwrap();
    let calls = Cell::new(0);
    let limits = guided_probe_limits();
    for denied in [
        GuidedWalkProbeLimits {
            retained_bytes: 1,
            ..limits
        },
        GuidedWalkProbeLimits {
            window_bytes: 1,
            ..limits
        },
        GuidedWalkProbeLimits {
            window_steps: 1,
            ..limits
        },
    ] {
        let result = run_guided_model_suite_with_walk_backend(
            &model,
            request(),
            &mut ctx,
            denied,
            &Cancel::new(),
            &mut Probe::Fail(&calls),
        )
        .unwrap();
        assert!(result.failure.is_none());
        assert!(result.suite.stopped.is_none());
        assert_eq!(result.compared_windows, 0);
        assert_eq!(result.suite.selected, expected.selected);
        assert_eq!(result.suite.coverage, expected.coverage);
    }
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let result = run_guided_model_suite_with_walk_backend(
            &model,
            request(),
            &mut ctx,
            limits,
            &cancel,
            &mut Probe::Fail(&calls),
        )
        .unwrap();
        assert!(
            matches!(result.failure, Some(GuidedWalkProbeFailure::Cancelled(actual)) if actual == cause)
        );
        assert!(matches!(
            result.suite.stopped,
            Some(GuidedSuiteStop::WalkProbe)
        ));
        assert_eq!(
            result.suite.coverage.closure,
            BoundedCoverageClosure::ClosedWithinBound
        );
        assert_eq!(result.compared_windows, 0);
        assert!(result.suite.selected.is_empty());
        assert!(result.suite.coverage.observed_edges.is_empty());
        assert!(result.suite.coverage.observed_pairs.is_empty());
        assert!(bounds.cancel().cause().is_none());
    }
    assert_eq!(calls.get(), 0);
}

#[test]
#[trace("FR-1074-AC-2")]
fn guided_regression_same_rank_choices_retain_both_native_transitions() {
    let world = guided_world(1);
    let sampler = sampler();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let request = || guided_request(&sampler, 17, 11);
    let expected = run_guided_model_suite(&model, request(), &mut ctx).unwrap();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap();
    let result = run_guided_model_suite_with_walk_backend(
        &model,
        request(),
        &mut ctx,
        guided_probe_limits(),
        &Cancel::new(),
        &mut ParallelWalk::new(&pool),
    )
    .unwrap();
    assert!(result.failure.is_none());
    assert!(result.suite.stopped.is_none());
    assert_eq!(result.compared_windows, 3);
    assert_eq!(result.suite.selected, expected.selected);
    assert_eq!(result.suite.coverage, expected.coverage);
    let edges = &result.suite.coverage.observed_edges;
    assert!(edges.iter().any(|left| edges.iter().any(|right| {
        left.source == right.source
            && left.target == right.target
            && left.transition != right.transition
    })));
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
