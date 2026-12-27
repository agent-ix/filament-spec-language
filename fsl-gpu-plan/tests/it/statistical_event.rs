// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paired checked EN-4 runs through the bounded event backend (FR-1073).

use std::mem::size_of;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use filament_checked::model::probabilistic::ProbScheduler;
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::selection::DefinitionRef;
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE, BOOLEAN};
use fsl_engine_statistical::statistical::{
    check_statistical, check_statistical_with_event_diagnostic,
    check_statistical_with_event_diagnostic_observed, check_statistical_with_worker_observer,
    witness_reader, ModelSampleEvent, StatisticalRequest,
};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::walk::{SampledWalkBackend, WalkChunk};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_gpu_plan::walk::{CudaWalk, ParallelWalk};
use fsl_replay::statistical::{
    replay_sampled_witness, SampledWitnessReplay, StatisticalBasis, StatisticalLimits,
    StatisticalMethod, StatisticalOutcome, StatisticalProvenance, StatisticalRefusal,
    StatisticalStop, StatisticalVerdict, TimedSampling, WitnessReplay,
};
use fsl_replay::ClaimRef;
use fsl_replay_base::statistical::wire::statistical_verdict_wire;
use ix_trace_rs::trace;

const WORKERS: usize = 4;
const DEVICE_BYTES: usize = WORKERS * 2 * size_of::<u32>();

fn world(horizon: u32, epsilon: u32) -> World {
    let mut fixture = ring(2, 4, false, "");
    fixture
        .profiles
        .push_str("profile ev = \"filament.temporal.event-position.false-extension/v1\";\n");
    fixture.operations[0]
        .parameters
        .push(("up".to_owned(), BOOLEAN.to_owned()));
    fixture.body = format!(
        "post Step using v on M::Cell::step {{ \
             (up and pre(self.v) < 3 and self.v = pre(self.v) + 1) or \
             (up and pre(self.v) = 3 and self.v = 0) or \
             (not up and self.v = pre(self.v)) }}\n\
         random Cell::step(up) ~ {{ true: 3, false: 1 }};\n\
         workload Traffic on M {{ weight Cell::step = 3; }}\n\
         probabilistic Reached using ev on M over (c: M::Cell) under Traffic on origin \
         with alpha 0.05, beta 0.05, indifference 0.{epsilon:04} \
         {{ probability >= 0.5 [ eventually[0,{horizon}] holds(c.v = 2) ] }}\n"
    );
    World::build_with_context(&fixture, &fsl_cst::ParserContext::new()).unwrap()
}

fn checked_claim(world: &World) -> ClaimRef<'_> {
    let graph = world.package.checker_record();
    let claim = &graph.checked().probabilistic_model().claims()[0];
    let facts = &graph.probabilistic_facts().claims()[0];
    ClaimRef::new(claim, facts)
}

fn sampler() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").unwrap()
}

fn request(world: &World, workers: usize) -> StatisticalRequest<'_> {
    StatisticalRequest {
        subject: world.subject(),
        claim: checked_claim(world),
        method: StatisticalMethod::Okamoto,
        seed: 7,
        workers,
        sampler: sampler(),
        limits: StatisticalLimits::default(),
        max_witnesses: 2,
        symmetry: Vec::new(),
        timed_sampling: TimedSampling::default(),
    }
}

fn completed(outcome: StatisticalOutcome) -> Box<StatisticalVerdict> {
    let StatisticalOutcome::Completed(verdict) = outcome else {
        panic!("the eligible fixed-sample request did not complete: {outcome:?}");
    };
    verdict
}

#[derive(Clone, Copy, Debug, Default)]
struct Trial {
    wall: Duration,
    provider: Duration,
    first_launch: Duration,
    batches: usize,
    lanes: usize,
    max_steps: u32,
    varied: bool,
}

struct Observed<'a, B> {
    backend: &'a mut B,
    trial: Trial,
}

impl<B: SampledWalkBackend> SampledWalkBackend for Observed<'_, B> {
    type Error = B::Error;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error> {
        let start = Instant::now();
        let result = self.backend.execute(chunk, cancel);
        let elapsed = start.elapsed();
        if let Ok(Some(_)) = &result {
            if self.trial.batches == 0 {
                self.trial.first_launch = elapsed;
            }
            self.trial.provider += elapsed;
            self.trial.batches += 1;
            self.trial.lanes += chunk.input().len();
            self.trial.max_steps = self.trial.max_steps.max(chunk.steps());
            self.trial.varied |= chunk.input().iter().any(|&word| word != 0);
        }
        result
    }
}

fn replay_witnesses(world: &World, verdict: &StatisticalVerdict, ctx: &mut EvalContext<'_>) {
    let system = ModelSystem::new(world.subject().simulation, ctx).unwrap();
    let claim = checked_claim(world);
    let ProbScheduler::Workload(name) = &claim.scheduler() else {
        panic!("a workload is required");
    };
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload(name)
        .unwrap();
    let witness_run = WitnessReplay {
        system: &system,
        timed: None,
        workload,
        provenance: &verdict.provenance,
    };
    let mut reader = witness_reader(
        &system,
        &world.package,
        claim,
        &sampler(),
        route::root(ctx.bounds()),
    )
    .unwrap();
    for witness in &verdict.witnesses {
        let actual = replay_sampled_witness(&witness_run, witness, &mut reader, ctx).unwrap();
        assert_eq!(actual, SampledWitnessReplay::Reproduced);
    }
}

fn trial(
    world: &World,
    run: impl FnOnce(StatisticalRequest<'_>, &mut EvalContext<'_>) -> StatisticalOutcome,
    workers: usize,
) -> (Box<StatisticalVerdict>, Vec<u8>) {
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let verdict = completed(run(request(world, workers), &mut ctx));
    replay_witnesses(world, &verdict, &mut ctx);
    let document = statistical_verdict_wire(&verdict, &WireLimits::new(&bounds, ctx.builder()))
        .unwrap()
        .unwrap();
    let bytes = serde_json::to_vec(&document).unwrap();
    (verdict, bytes)
}

fn native_trial(world: &World, workers: usize) -> (Box<StatisticalVerdict>, Vec<u8>) {
    trial(
        world,
        |request, ctx| check_statistical(request, ctx).unwrap(),
        workers,
    )
}

fn accelerated_trial(
    world: &World,
    workers: usize,
    backend: &mut impl SampledWalkBackend,
) -> ((Box<StatisticalVerdict>, Vec<u8>), Trial) {
    let mut observed = Observed {
        backend,
        trial: Trial::default(),
    };
    let result = trial(
        world,
        |request, ctx| {
            check_statistical_with_event_diagnostic(request, ctx, &mut observed).unwrap()
        },
        workers,
    );
    (result, observed.trial)
}

fn assert_two_test_parity(mut backend: impl SampledWalkBackend) {
    let world = world(2, 2500);
    let native = native_trial(&world, 1);
    assert_eq!(native.0.provenance.tests.len(), 2);
    for (index, test) in native.0.provenance.tests.iter().enumerate() {
        assert_eq!(test.traces.first, u64::try_from(index).unwrap());
        assert_eq!(test.traces.step, 2);
        assert!(test.traces.count > 1);
    }
    assert!(!native.0.witnesses.is_empty());
    assert!(native
        .0
        .witnesses
        .iter()
        .any(|witness| witness.steps.len() == 2));
    for workers in [1, WORKERS] {
        let (accelerated, stats) = accelerated_trial(&world, workers, &mut backend);
        assert_eq!(accelerated, native);
        assert!(
            stats.batches > 0,
            "the checked event never reached the backend"
        );
        assert!(stats.varied, "the weighted draws never activated the atom");
        assert_eq!(
            stats.max_steps, 3,
            "the event must read two model transitions"
        );
    }
}

#[trace("FR-1073-AC-1", "FR-1073-AC-3")]
#[test]
fn compiled_fixed_sample_event_matches_native() {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(WORKERS)
        .build()
        .unwrap();
    assert_two_test_parity(ParallelWalk::new(&pool));
}

#[trace("FR-1073-AC-1", "FR-1073-AC-3")]
#[test]
#[ignore = "mandatory CUDA parity on the qualification hosts"]
fn cuda_fixed_sample_event_matches_native() {
    assert_two_test_parity(CudaWalk::new(DEVICE_BYTES));
}

#[derive(Clone, Copy, Debug)]
enum Reply {
    Decline,
    Cut,
    Invalid,
    Wrong,
    Fault,
    Cancel,
}

struct Controlled {
    reply: Reply,
    calls: usize,
}

impl SampledWalkBackend for Controlled {
    type Error = std::io::Error;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error> {
        self.calls += 1;
        let output = match self.reply {
            Reply::Decline => return Ok(None),
            Reply::Cut => vec![0; chunk.input().len() - 1],
            Reply::Invalid => vec![u32::MAX; chunk.input().len()],
            Reply::Wrong => vec![0; chunk.input().len()],
            Reply::Fault => return Err(std::io::Error::other("test dispatch failure")),
            Reply::Cancel => {
                cancel.cancel(CancelCause::Deadline);
                return Ok(None);
            }
        };
        Ok(Some(output))
    }
}

#[trace("FR-1073-AC-2", "FR-1073-AC-3")]
#[test]
fn fixed_sample_preflight_fallback_and_failed_audit() {
    let eligible = world(2, 2500);
    let native = native_trial(&eligible, 1);
    let bounds = route::bounds(AMPLE);
    let mut declined = Controlled {
        reply: Reply::Decline,
        calls: 0,
    };
    let mut capped = request(&eligible, WORKERS);
    capped.limits.max_samples = native.0.provenance.tests[0].traces.count - 1;
    let starts = Arc::new(AtomicUsize::new(0));
    let outcome = check_statistical_with_event_diagnostic_observed(
        capped,
        &mut route::root(&bounds),
        &mut declined,
        count_started(&starts),
    )
    .unwrap();
    let StatisticalOutcome::Stopped { partial, .. } = outcome else {
        panic!("fixed preflight failed to stop before draws: {outcome:?}");
    };
    assert_eq!(partial.samples, 0);
    assert_eq!(partial.draws, 0);
    assert_eq!(starts.load(Ordering::Relaxed), 0);
    assert_eq!(declined.calls, 0);

    let (fallback, _) = accelerated_trial(&eligible, WORKERS, &mut declined);
    assert_eq!(fallback, native);
    assert_eq!(declined.calls, 1);

    let wide = world(5, 2500);
    let (fallback, _) = accelerated_trial(&wide, WORKERS, &mut declined);
    assert_eq!(fallback, native_trial(&wide, 1));
    assert_eq!(
        declined.calls, 1,
        "the unsupported event must decline before device work"
    );

    for reply in [Reply::Cut, Reply::Invalid, Reply::Wrong, Reply::Fault] {
        let mut bad = Controlled { reply, calls: 0 };
        let result = check_statistical_with_event_diagnostic(
            request(&eligible, WORKERS),
            &mut route::root(&bounds),
            &mut bad,
        );
        assert!(
            matches!(result, Err(StatisticalRefusal::Internal(_))),
            "{reply:?}: {result:?}"
        );
        assert!(bad.calls > 0);
    }
}

fn count_started(
    counter: &Arc<AtomicUsize>,
) -> impl Fn(u64, ModelSampleEvent) + Send + Sync + 'static {
    let counter = Arc::clone(counter);
    move |_, event| {
        if event == ModelSampleEvent::Started {
            counter.fetch_add(1, Ordering::Relaxed);
        }
    }
}

struct SuffixFault {
    per_test: usize,
    accepted: usize,
    batches: Vec<usize>,
}

impl SampledWalkBackend for SuffixFault {
    type Error = std::convert::Infallible;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        _cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error> {
        let remaining = self.per_test - self.accepted % self.per_test;
        self.batches.push(chunk.input().len());
        let output = chunk
            .input()
            .iter()
            .enumerate()
            .map(|(lane, &word)| {
                if lane < remaining {
                    chunk.cpu_word(word)
                } else {
                    u32::MAX
                }
            })
            .collect();
        self.accepted += chunk.input().len().min(remaining);
        Ok(Some(output))
    }
}

#[trace("FR-1073-AC-2", "FR-1073-AC-3")]
#[test]
fn fixed_event_never_submits_the_unused_suffix() {
    let world = world(2, 2300);
    let native = native_trial(&world, 1);
    let per_test = usize::try_from(native.0.provenance.tests[0].traces.count).unwrap();
    let mut backend = SuffixFault {
        per_test,
        accepted: 0,
        batches: Vec::new(),
    };
    let (actual, stats) = accelerated_trial(&world, WORKERS, &mut backend);
    assert_eq!(actual, native);
    assert_eq!(stats.lanes, 2 * per_test);
    let width = std::thread::available_parallelism()
        .unwrap()
        .get()
        .min(WORKERS);
    if width > 1 {
        let tail = per_test % width;
        assert!(
            tail > 0,
            "the fixture must have an otherwise speculative suffix"
        );
        assert_eq!(backend.batches.last(), Some(&tail));
    }
}

fn stopped(
    outcome: StatisticalOutcome,
) -> (
    StatisticalStop,
    Box<StatisticalBasis>,
    StatisticalProvenance,
) {
    match outcome {
        StatisticalOutcome::Stopped {
            stop,
            partial,
            provenance,
        } => (stop, partial, provenance),
        other => panic!("expected a typed stop, got {other:?}"),
    }
}

fn stopped_record(stop: StatisticalStop) -> StopRecord {
    match stop {
        StatisticalStop::Stopped(record)
        | StatisticalStop::Expansion(ExpansionFailure::Stopped(record)) => record,
        other => panic!("expected a native stop record, got {other:?}"),
    }
}

#[trace("FR-1073-AC-2")]
#[test]
fn event_diagnostic_preserves_the_completed_prefix_on_cancellation() {
    let world = world(2, 2500);
    let native_bounds = route::bounds(AMPLE);
    let native_cancel = native_bounds.cancel().clone();
    let native = check_statistical_with_worker_observer(
        request(&world, 1),
        &mut route::root(&native_bounds),
        move |trace, event| {
            if trace == 0 && event == ModelSampleEvent::Finished {
                native_cancel.cancel(CancelCause::Deadline);
            }
        },
    )
    .unwrap();
    let mut cancelling = Controlled {
        reply: Reply::Cancel,
        calls: 0,
    };
    let bounds = route::bounds(AMPLE);
    let diagnostic = check_statistical_with_event_diagnostic(
        request(&world, 1),
        &mut route::root(&bounds),
        &mut cancelling,
    )
    .unwrap();
    let (expected, basis, provenance) = stopped(native);
    let (actual, actual_basis, actual_provenance) = stopped(diagnostic);
    let record = stopped_record(actual);
    assert_eq!(record.cause, StopCause::Deadline);
    assert_eq!(record, stopped_record(expected));
    assert_eq!(*actual_basis, *basis);
    assert_eq!(actual_provenance, provenance);
    assert_eq!(cancelling.calls, 1);
}

#[trace("FR-1073-AC-2")]
#[test]
fn event_diagnostic_preserves_the_earliest_delayed_expansion_stop() {
    let world = world(2, 2500);
    let capped_request = |workers| {
        let mut request = request(&world, workers);
        request.subject.simulation.limits.expansion.max_candidates = 1;
        request
    };
    let bounds = route::bounds(AMPLE);
    let native = check_statistical(capped_request(1), &mut route::root(&bounds)).unwrap();
    let mut backend = Controlled {
        reply: Reply::Fault,
        calls: 0,
    };
    let completed = Arc::new((Mutex::new(Vec::new()), Condvar::new()));
    let observed = Arc::clone(&completed);
    let concurrent = std::thread::available_parallelism().unwrap().get() > 1;
    let diagnostic = check_statistical_with_event_diagnostic_observed(
        capped_request(WORKERS),
        &mut route::root(&bounds),
        &mut backend,
        move |trace, event| {
            let (order, changed) = &*observed;
            if concurrent && trace == 0 && event == ModelSampleEvent::Evaluating {
                let order = order.lock().unwrap();
                let (_order, timeout) = changed
                    .wait_timeout_while(order, Duration::from_secs(10), |order| !order.contains(&2))
                    .unwrap();
                assert!(
                    !timeout.timed_out(),
                    "trace two must finish before trace zero"
                );
            } else if event == ModelSampleEvent::Finished {
                order.lock().unwrap().push(trace);
                changed.notify_all();
            }
        },
    )
    .unwrap();
    let (expected, basis, provenance) = stopped(native);
    let (actual, actual_basis, actual_provenance) = stopped(diagnostic);
    let record = stopped_record(actual);
    assert_eq!(record.setting, Some("expansion.max_candidates"));
    assert_eq!(record, stopped_record(expected));
    assert_eq!(*actual_basis, *basis);
    assert_eq!(actual_provenance, provenance);
    assert_eq!(backend.calls, 0);
    if concurrent {
        let order = completed.0.lock().unwrap();
        let early = order.iter().position(|&trace| trace == 0).unwrap();
        let late = order.iter().position(|&trace| trace == 2).unwrap();
        assert!(late < early);
    }
}

fn physical_native_draws(world: &World, workers: usize, expected: &StatisticalVerdict) -> usize {
    let started = Arc::new(AtomicUsize::new(0));
    let bounds = route::bounds(AMPLE);
    let observed = check_statistical_with_worker_observer(
        request(world, workers),
        &mut route::root(&bounds),
        count_started(&started),
    )
    .unwrap();
    assert_eq!(*completed(observed), *expected);
    started.load(Ordering::Relaxed)
}

#[trace("FR-1073-AC-1", "FR-1073-AC-3")]
#[test]
#[ignore = "NFR-149 paired fixed-sample runs on the qualification hosts"]
fn paired_fixed_sample_event() {
    const PAIRS: usize = 11;
    const MODES: [&str; 5] = [
        "native_serial",
        "native_parallel",
        "compiled_parallel",
        "fresh_cuda",
        "reused_cuda",
    ];
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(WORKERS)
        .build()
        .unwrap();
    for (horizon, epsilon) in [(0, 2500), (0, 800), (0, 250), (2, 800), (2, 250)] {
        let start = Instant::now();
        let world = world(horizon, epsilon);
        let source_us = start.elapsed().as_micros();
        let reference = native_trial(&world, WORKERS);
        let serial_draws = physical_native_draws(&world, 1, &reference.0);
        let parallel_draws = physical_native_draws(&world, WORKERS, &reference.0);
        let mut reused = CudaWalk::new(DEVICE_BYTES);
        let (warmup, cold) = accelerated_trial(&world, WORKERS, &mut reused);
        assert_eq!(warmup, reference);
        assert!(cold.batches > 0);
        eprintln!(
            "horizon={horizon}, epsilon_10000={epsilon}, source_us={source_us}, samples={}, draws={}, serial_physical={serial_draws}, parallel_physical={parallel_draws}, witnesses={}, wire_bytes={}, cold_first_dispatch_us={}, device_bytes={DEVICE_BYTES}",
            reference.0.basis.samples,
            reference.0.provenance.tests.iter().map(|test| test.traces.count).sum::<u64>(),
            reference.0.witnesses.len(),
            reference.1.len(),
            cold.first_launch.as_micros(),
        );
        let mut trials = [[Trial::default(); PAIRS]; MODES.len()];
        for pair in 0..PAIRS {
            let order = if pair.is_multiple_of(2) {
                [0, 1, 2, 3, 4]
            } else {
                [4, 3, 2, 1, 0]
            };
            for mode in order {
                let start = Instant::now();
                let (actual, mut stats) = match mode {
                    0 => (native_trial(&world, 1), Trial::default()),
                    1 => (native_trial(&world, WORKERS), Trial::default()),
                    2 => accelerated_trial(&world, WORKERS, &mut ParallelWalk::new(&pool)),
                    3 => accelerated_trial(&world, WORKERS, &mut CudaWalk::new(DEVICE_BYTES)),
                    _ => accelerated_trial(&world, WORKERS, &mut reused),
                };
                stats.wall = start.elapsed();
                assert_eq!(actual, reference);
                if mode >= 2 {
                    assert_eq!(stats.batches, cold.batches);
                    assert_eq!(stats.lanes, cold.lanes);
                }
                trials[mode][pair] = stats;
            }
        }
        for (mode, samples) in MODES.into_iter().zip(trials) {
            let median = |read: fn(Trial) -> Duration| {
                let mut values = samples.map(read);
                values.sort_unstable();
                values[PAIRS / 2].as_micros()
            };
            let wall_us = samples.map(|trial| trial.wall.as_micros());
            eprintln!(
                "horizon={horizon}, epsilon_10000={epsilon}, mode={mode}, median_wall_us={}, median_provider_us={}, median_first_dispatch_us={}, batches={}, physical_lanes={}, raw_wall_us={wall_us:?}",
                median(|trial| trial.wall), median(|trial| trial.provider), median(|trial| trial.first_launch),
                samples[0].batches, samples[0].lanes,
            );
        }
    }
}
