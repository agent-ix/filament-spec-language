// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paired end-to-end cost of adding shared walk verification to a native suite.

use std::time::{Duration, Instant};

use fsl_eval::simulation::model::GuidedModelSuite;
use fsl_gpu::GpuDevice;

use super::*;

#[derive(Clone, Copy, Default, Debug)]
struct Trial {
    wall_us: u128,
    model_setup_us: u128,
    provider_us: u128,
    first_chunk_us: u128,
    chunks: usize,
}

struct TimedWalk<'a, B> {
    backend: &'a mut B,
    elapsed: Duration,
    first: Option<Duration>,
    chunks: usize,
}

impl<B: SampledWalkBackend> SampledWalkBackend for TimedWalk<'_, B> {
    type Error = B::Error;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error> {
        let start = Instant::now();
        let output = self.backend.execute(chunk, cancel);
        let elapsed = start.elapsed();
        self.first.get_or_insert(elapsed);
        self.elapsed += elapsed;
        self.chunks += 1;
        output
    }
}

fn with_fresh_model<R>(
    world: &World,
    run: impl FnOnce(&ModelSystem<'_>, &mut EvalContext<'_>) -> R,
) -> (R, u128) {
    let setup = Instant::now();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let model = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let setup_us = setup.elapsed().as_micros();
    (run(&model, &mut ctx), setup_us)
}

fn native_trial(world: &World, request: GuidedSuiteRequest<'_>) -> (GuidedModelSuite, Trial) {
    let (suite, model_setup_us) = with_fresh_model(world, |model, ctx| {
        run_guided_model_suite(model, request, ctx).unwrap()
    });
    (
        suite,
        Trial {
            model_setup_us,
            ..Trial::default()
        },
    )
}

fn compared_trial<B: SampledWalkBackend>(
    world: &World,
    request: GuidedSuiteRequest<'_>,
    backend: &mut B,
) -> (GuidedModelSuite, Trial) {
    let windows = request.candidate_cases.div_ceil(request.window_cases.get());
    let mut timed = TimedWalk {
        backend,
        elapsed: Duration::ZERO,
        first: None,
        chunks: 0,
    };
    let (compared, model_setup_us) = with_fresh_model(world, |model, ctx| {
        run_guided_model_suite_with_walk_backend(
            model,
            request,
            ctx,
            guided_probe_limits(),
            &Cancel::new(),
            &mut timed,
        )
        .unwrap()
    });
    assert!(compared.failure.is_none(), "{:?}", compared.failure);
    assert_eq!(compared.compared_windows, windows);
    assert!(timed.chunks >= windows);
    (
        compared.suite,
        Trial {
            model_setup_us,
            provider_us: timed.elapsed.as_micros(),
            first_chunk_us: timed.first.unwrap().as_micros(),
            chunks: timed.chunks,
            ..Trial::default()
        },
    )
}

fn assert_same_suite(replayed: &GuidedModelSuite, reference: &GuidedModelSuite) {
    assert!(replayed.stopped.is_none(), "{:?}", replayed.stopped);
    assert_eq!(replayed.selected, reference.selected);
    assert_eq!(replayed.coverage, reference.coverage);
    assert_eq!(replayed.proposal_stats, reference.proposal_stats);
}

#[test]
#[ignore = "paired guided verification overhead on a qualified CUDA device"]
fn paired_guided_native_parallel_and_cuda() {
    const PAIRS: usize = 11;
    const TILE_DEVICE_BYTES: usize = 3 * 2 * size_of::<u32>();
    const MODES: [&str; 4] = ["native", "parallel", "fresh_cuda", "reused_cuda"];
    let setup = Instant::now();
    let world = guided_world(2);
    let source_setup_us = setup.elapsed().as_micros();
    let pool_start = Instant::now();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()
        .unwrap();
    eprintln!(
        "pairs={PAIRS} logical_window=5 tile_lanes=3 device_bytes={TILE_DEVICE_BYTES} parallel_threads=4 debug_assertions={} available_workers={:?} source_setup_us={source_setup_us} pool_setup_us={}",
        cfg!(debug_assertions), std::thread::available_parallelism(), pool_start.elapsed().as_micros()
    );
    eprintln!("Each timed run admits a fresh native model and includes bounded closure, native selection/replay and checked staging. Provider time includes synchronous launches and transfers. Only reused CUDA keeps its device context, module and buffers between runs; checked source and the CPU pool are shared.");

    let sampler = sampler();
    for (cases, horizon) in [(11_usize, 2), (129, 17)] {
        let request = || {
            let mut request = guided_request(&sampler, horizon, cases);
            request.coverage.max_suite_paths = cases;
            request.coverage.max_suite_steps = cases * horizon;
            request
        };
        let (reference, _) = native_trial(&world, request());
        assert!(reference.stopped.is_none());
        assert_eq!(
            reference.coverage.closure,
            BoundedCoverageClosure::ClosedWithinBound
        );
        assert!(!reference.coverage.observed_pairs.is_empty());
        let mut reused = CudaWalk::new(TILE_DEVICE_BYTES);
        let startup = Instant::now();
        let (first, preparation) = compared_trial(&world, request(), &mut reused);
        let startup_us = startup.elapsed().as_micros();
        assert_same_suite(&first, &reference);
        eprintln!("cases={cases} horizon={horizon} first_cuda_suite_us={startup_us} first_preparation={preparation:?} capability={:?} committed_cases={} feasible_edges={} feasible_pairs={} observed_edges={} observed_pairs={}", GpuDevice::probe().unwrap().capability(), reference.selected.len(), reference.coverage.feasible_edges.len(), reference.coverage.feasible_pairs.len(), reference.coverage.observed_edges.len(), reference.coverage.observed_pairs.len());

        let mut trial_sets = [[Trial::default(); PAIRS]; MODES.len()];
        for pair in 0..PAIRS {
            let order = if pair.is_multiple_of(2) {
                [0, 1, 2, 3]
            } else {
                [3, 2, 1, 0]
            };
            for mode in order {
                let wall = Instant::now();
                let (actual, mut trial) = match mode {
                    0 => native_trial(&world, request()),
                    1 => compared_trial(&world, request(), &mut ParallelWalk::new(&pool)),
                    2 => compared_trial(&world, request(), &mut CudaWalk::new(TILE_DEVICE_BYTES)),
                    _ => compared_trial(&world, request(), &mut reused),
                };
                trial.wall_us = wall.elapsed().as_micros();
                assert_same_suite(&actual, &reference);
                assert_eq!(trial.chunks, if mode == 0 { 0 } else { preparation.chunks });
                trial_sets[mode][pair] = trial;
            }
        }
        for (mode, trials) in MODES.into_iter().zip(trial_sets) {
            let median = |read: fn(Trial) -> u128| {
                let mut values = trials.map(read);
                values.sort_unstable();
                values[PAIRS / 2]
            };
            eprintln!("cases={cases} horizon={horizon} mode={mode} median_wall_us={} median_model_setup_us={} median_provider_us={} median_first_chunk_us={} trials={trials:?}", median(|trial| trial.wall_us), median(|trial| trial.model_setup_us), median(|trial| trial.provider_us), median(|trial| trial.first_chunk_us));
        }
    }
    eprintln!("peak_rss_kib={:?}", fsl_bench::rss::peak_rss_kib());
}
