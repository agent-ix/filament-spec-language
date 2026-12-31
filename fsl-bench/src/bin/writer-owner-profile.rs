// SPDX-License-Identifier: AGPL-3.0-or-later
//! Attribute checked-package emission allocations to the phases that create them.

use fsl_bench::package::{self, fixture_with_workload, OVERLAP_WORKLOADS};
use fsl_package::test_support::{EmitProbe, EmitProbeEvent, S4Phase, S4RetainedCounts};
use ix_trace_rs::implements;
use std::alloc::System;
use std::cell::RefCell;
use std::io;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use tracking_allocator::{
    AllocationGroupId, AllocationGroupToken, AllocationGuard, AllocationRegistry,
    AllocationTracker, Allocator,
};

#[global_allocator]
static ALLOCATOR: Allocator<System> = Allocator::system();

const PHASES: [&str; 7] = [
    "fixture",
    "producer",
    "source_and_requirements",
    "operand_settlement",
    "typed_graph_assembly",
    "final_encoding",
    "retained_output",
];

type LiveBytes = [usize; PHASES.len()];

#[derive(Default)]
struct Ledger {
    phase: usize,
    live: LiveBytes,
    total: usize,
    peak_total: LiveBytes,
    at_peak: [LiveBytes; PHASES.len()],
    at_end: [LiveBytes; PHASES.len()],
}

impl Ledger {
    fn capture_peak(&mut self) {
        if self.total >= self.peak_total[self.phase] {
            self.peak_total[self.phase] = self.total;
            self.at_peak[self.phase] = self.live;
        }
    }

    fn advance(&mut self) {
        self.at_end[self.phase] = self.live;
        self.phase += 1;
        self.capture_peak();
    }
}

struct Tracker {
    ids: [AllocationGroupId; PHASES.len()],
    ledger: Arc<Mutex<Ledger>>,
}

impl AllocationTracker for Tracker {
    fn allocated(&self, _: usize, size: usize, _: usize, id: AllocationGroupId) {
        if let Some(index) = self.ids.iter().position(|group| *group == id) {
            let mut ledger = self.ledger.lock().expect("profile ledger");
            ledger.live[index] += size;
            ledger.total += size;
            ledger.capture_peak();
        }
    }

    fn deallocated(
        &self,
        _: usize,
        size: usize,
        _: usize,
        origin: AllocationGroupId,
        _: AllocationGroupId,
    ) {
        if let Some(index) = self.ids.iter().position(|group| *group == origin) {
            let mut ledger = self.ledger.lock().expect("profile ledger");
            ledger.live[index] -= size;
            ledger.total -= size;
        }
    }
}

struct Probe<'a> {
    tokens: std::slice::IterMut<'a, AllocationGroupToken>,
    guard: Option<AllocationGuard<'a>>,
    ledger: &'a Mutex<Ledger>,
    operand_buffer_max: usize,
    operand_nodes: usize,
    retained: Option<S4RetainedCounts>,
}

impl Probe<'_> {
    fn advance(&mut self) {
        drop(self.guard.take());
        self.ledger.lock().expect("profile ledger").advance();
        self.guard = Some(self.tokens.next().expect("one token per phase").enter());
    }
}

impl EmitProbe for Probe<'_> {
    fn event(&mut self, event: EmitProbeEvent<'_>) {
        match event {
            EmitProbeEvent::PhaseStarted(S4Phase::SourceRequirementOperand)
            | EmitProbeEvent::PhaseFinished(S4Phase::SourceRequirementOperand)
            | EmitProbeEvent::PhaseStarted(S4Phase::FinalEncode)
            | EmitProbeEvent::PhaseFinished(S4Phase::FinalEncode) => self.advance(),
            EmitProbeEvent::OperandNodeBuffer(bytes) => {
                if self.operand_nodes == 0 {
                    self.advance();
                }
                self.operand_nodes += 1;
                self.operand_buffer_max = self.operand_buffer_max.max(bytes);
            }
            EmitProbeEvent::RetainedCounts(counts) => self.retained = Some(counts),
            _ => {}
        }
    }
}

#[ix_trace_rs::string_edge]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut arguments = std::env::args().skip(1);
    let first = arguments
        .next()
        .ok_or_else(|| io::Error::other("writer-owner-profile requires a TC-3321 model count"))?;
    let candidate = first == "package";
    let axis = if candidate {
        if arguments.next().as_deref() != Some("overlap") {
            return Err(io::Error::other("expected package overlap").into());
        }
        arguments
            .next()
            .ok_or_else(|| io::Error::other("expected an overlap phase"))?
    } else {
        "emit".to_owned()
    };
    let count = if candidate {
        arguments
            .next()
            .ok_or_else(|| io::Error::other("expected a model count"))?
            .parse::<usize>()?
    } else {
        first.parse::<usize>()?
    };
    let (_, additions, bindings) = OVERLAP_WORKLOADS
        .into_iter()
        .find(|(models, _, _)| *models == count)
        .ok_or_else(|| io::Error::other("expected 10 or 500 models"))?;
    if candidate
        && (arguments.next().as_deref() != Some(&additions.to_string())
            || arguments.next().as_deref() != Some(&bindings.to_string())
            || arguments.next().is_some())
    {
        return Err(io::Error::other("expected one exact TC-3321 workload tuple").into());
    }
    let mut groups = PHASES.map(|_| AllocationGroupToken::register().expect("profile group"));
    let ids = groups.each_ref().map(AllocationGroupToken::id);
    let ledger = Arc::new(Mutex::new(Ledger::default()));
    AllocationRegistry::set_global_tracker(Tracker {
        ids,
        ledger: Arc::clone(&ledger),
    })
    .map_err(|error| io::Error::other(error.to_string()))?;
    let mut tokens = groups.iter_mut();
    let mut probe = Probe {
        guard: Some(tokens.next().expect("fixture phase").enter()),
        tokens,
        ledger: &ledger,
        operand_buffer_max: 0,
        operand_nodes: 0,
        retained: None,
    };
    AllocationRegistry::enable_tracking();
    if axis == "read" {
        return read_profile(probe, count, additions, bindings);
    }
    if axis == "replay" {
        return replay_profile(probe, count, additions, bindings);
    }
    if axis != "emit" {
        return Err(io::Error::other("expected emit, read or replay").into());
    }
    let fixture = fixture_with_workload(count, additions, bindings).map_err(io::Error::other)?;
    probe.advance();
    let started = Instant::now();
    let probe = RefCell::new(probe);
    let package = fixture.checked.package();
    let cancel = filament_exact::Cancel::new();
    let limits = fixture.emission_limits;
    let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
    let emission = fsl_package::source_emission_operation(package, &mut owner)?.emit(
        &fsl_package::EmitRequest::new(limits)
            .selections(&fixture.temporal_selections)
            .regions(&|location| package.checker_record().region(location))
            .probe(&probe),
    )?;
    AllocationRegistry::disable_tracking();
    let sample = Sample::new(started);
    let probe = probe.into_inner();
    let retained = probe
        .retained
        .ok_or_else(|| io::Error::other("missing retained graph counts"))?;
    let canonical = emission.package().bytes();
    if canonical != fixture.emission.package().bytes() {
        return Err(io::Error::other("emission changed canonical bytes").into());
    }
    let phase = ledger.lock().expect("profile ledger").phase;
    if phase + 1 != PHASES.len() {
        return Err(io::Error::other("missing emission phase events").into());
    }
    if candidate {
        phase_output(
            "emit",
            (count, additions, bindings),
            &fixture,
            sample,
            &probe,
            1..PHASES.len(),
        );
    }
    let mut ledger = ledger.lock().expect("profile ledger");
    ledger.at_end[phase] = ledger.live;
    println!("models={count} additions={additions} bindings={bindings} canonical_bytes={} operand_nodes={} operand_buffer_max={} retained={retained:?}", canonical.len(), probe.operand_nodes, probe.operand_buffer_max);
    println!("owner_order={PHASES:?}");
    for (index, phase) in PHASES.iter().enumerate() {
        println!(
            "{phase} peak={} live_at_peak={:?} live_at_end={:?}",
            ledger.peak_total[index], ledger.at_peak[index], ledger.at_end[index]
        );
    }
    Ok(())
}

struct Sample {
    wall: Duration,
    rss_kib: u64,
}

impl Sample {
    fn new(started: Instant) -> Self {
        let wall = started.elapsed();
        let rss_kib = fsl_bench::rss::peak_rss_kib().expect("numeric process peak RSS");
        Self { wall, rss_kib }
    }

    fn print(&self, label: &str, probe: &Probe<'_>, phases: std::ops::Range<usize>) {
        let ledger = probe.ledger.lock().expect("profile ledger");
        let index = phases
            .clone()
            .max_by_key(|&index| ledger.peak_total[index])
            .expect("measured phases");
        let end_index = phases.end - 1;
        let live = if end_index == ledger.phase {
            ledger.total
        } else {
            ledger.at_end[end_index].iter().sum()
        };
        println!("{label} wall_ms={:.6} peak_rss_kib={} phase_live_bytes={live} phase_peak_bytes={} succeeded=true", self.wall.as_secs_f64() * 1e3, self.rss_kib, ledger.peak_total[index]);
        println!(
            "owner-at-peak {label} live_at_peak={:?}",
            &ledger.at_peak[index][..=ledger.phase]
        );
    }
}

#[ix_trace_rs::string_edge]
fn phase_output(
    axis: &str,
    workload: (usize, usize, usize),
    fixture: &package::Fixture,
    sample: Sample,
    probe: &Probe<'_>,
    phases: std::ops::Range<usize>,
) {
    let (count, additions, bindings) = workload;
    let source_bytes = fixture.checked.source().text().len();
    let fixture_name = if axis == "replay" {
        "ObservedTemporal-control"
    } else {
        "TC-3321"
    };
    sample.print(&format!("axis=package/overlap/{axis} M={count} sum_additions={additions} let_bindings={bindings} fixture={fixture_name} source_bytes={source_bytes} package_bytes={} source_token_limit={} source_node_limit={} use_location_steps={} use_location_storage={} read_limits={:?} replay_input_bytes=1073741824", fixture.emission.package().bytes().len(), package::source_token_limit(source_bytes), package::source_node_limit(source_bytes), fixture.emission_limits.use_location_steps, fixture.emission_limits.use_location_storage, package::read_limits()), probe, phases);
}

#[implements("NFR-160-AC-4")]
fn read_profile(
    mut probe: Probe<'_>,
    count: usize,
    additions: usize,
    bindings: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    let fixture = fixture_with_workload(count, additions, bindings).map_err(io::Error::other)?;
    probe.advance();
    let started = Instant::now();
    let read = package::strict_read(&fixture).map_err(io::Error::other)?;
    let read_sample = Sample::new(started);
    if read.canonical_bytes() != fixture.emission.package().bytes() {
        return Err(io::Error::other("strict read changed canonical bytes").into());
    }
    probe.advance();
    let bounds = fsl_bench::route::bounds(fsl_bench::world::AMPLE);
    let storage = fsl_bench::route::builder();
    let started = Instant::now();
    let view = read
        .evaluation_view(&bounds, &storage)
        .map_err(|err| io::Error::other(format!("evaluation view: {err:?}")))?;
    let view_sample = Sample::new(started);
    probe.advance();
    drop(view);
    let counts = exercise_clause_cache(&read, &fixture, &bounds)?;
    drop(read);
    let unit = package::source_with_workload(count, additions, bindings);
    let request = package::timed_replay_request(&fixture, &unit, &package::invocation_reference())
        .map_err(io::Error::other)?;
    let dir = tempfile::tempdir()?;
    probe.advance();
    let started = Instant::now();
    let (rebuilt, bytes) =
        package::worker_transport_round_trip(&dir.path().join("request.json"), &request)
            .map_err(io::Error::other)?;
    AllocationRegistry::disable_tracking();
    let transport_sample = Sample::new(started);
    println!("owner_order=[fixture,strict-read,evaluation-view,cache-and-transport-input,private-transport]");
    phase_output(
        "read",
        (count, additions, bindings),
        &fixture,
        read_sample,
        &probe,
        1..2,
    );
    view_sample.print(
        &format!("candidate-stage-owner phase=evaluation-view M={count} fixture=TC-3321"),
        &probe,
        2..3,
    );
    transport_sample.print(&format!("candidate-stage-owner phase=private-transport M={count} fixture=TC-3321/function-replay"), &probe, 4..5);
    println!(
        "clause-root-reuse M={count} cold_graph_builds={} warm_graph_builds={} hits=1",
        counts.0, counts.1
    );
    println!("worker-transport-size M={count} fixture=TC-3321/function-replay package_bytes={} worker_envelope_bytes={bytes}", rebuilt.package.bytes().len());
    Ok(())
}

#[implements("NFR-160-AC-3")]
fn exercise_clause_cache(
    read: &fsl_package::AdmittedPackageRead<'_>,
    fixture: &package::Fixture,
    bounds: &filament_exact::Bounds,
) -> Result<(usize, usize), Box<dyn std::error::Error>> {
    use fsl_package::test_support::wire_graph_build_count;
    let clause = fixture
        .checked
        .package()
        .checked()
        .temporal_clauses()
        .first()
        .ok_or_else(|| io::Error::other("fixture has no temporal clause"))?;
    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
        clause.identity().clone(),
        clause.claim().clone(),
    );
    let lookup = || {
        read.root_lookup()
            .clause_root(&occurrence, bounds)
            .map_err(|err| io::Error::other(format!("clause root stopped: {err:?}")))?
            .map_err(|err| io::Error::other(err.to_string()))
    };
    let before = wire_graph_build_count();
    let cold = lookup()?;
    let after_cold = wire_graph_build_count();
    let warm = lookup()?;
    let after_warm = wire_graph_build_count();
    if cold != warm || after_cold == before || after_warm != after_cold {
        return Err(io::Error::other(
            "clause-root reuse did not preserve the witness and skip graph rebuilding",
        )
        .into());
    }
    Ok((after_cold - before, after_warm - after_cold))
}

#[implements("NFR-160-AC-4")]
fn replay_profile(
    mut probe: Probe<'_>,
    count: usize,
    additions: usize,
    bindings: usize,
) -> Result<(), Box<dyn std::error::Error>> {
    let (fixture, unit) = package::observed_temporal_control_fixture(count, additions, bindings)
        .map_err(io::Error::other)?;
    let (request, selections) =
        package::observed_temporal_replay_request(&fixture, &unit).map_err(io::Error::other)?;
    let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
    probe.advance();
    let started = Instant::now();
    if fsl_bench::temporal_trace::overlap_timestamped_clause_phase()
        .disposition
        .exit_code()
        != 0
    {
        return Err(io::Error::other("timestamped ClauseRun failed").into());
    }
    let temporal_sample = Sample::new(started);
    probe.advance();
    let replay_started = Instant::now();
    let decoded = fsl_replay::decode_replay_request(request, limits)?;
    let decode_sample = Sample::new(replay_started);
    probe.advance();
    let started = Instant::now();
    let result = package::execute_observed_replay(decoded, &fixture, limits, &selections)?;
    AllocationRegistry::disable_tracking();
    let execution_sample = Sample::new(started);
    let replay_sample = Sample::new(replay_started);
    if !package::observed_temporal_replay_completed(&result) {
        return Err(
            io::Error::other(format!("observed replay did not complete: {result:?}")).into(),
        );
    }
    println!("owner_order=[fixture,timestamped-clause-run,request-decode,replay-execution]");
    phase_output(
        "replay",
        (count, additions, bindings),
        &fixture,
        replay_sample,
        &probe,
        2..4,
    );
    decode_sample.print(
        &format!(
            "candidate-stage-owner phase=request-decode M={count} fixture=ObservedTemporal-control"
        ),
        &probe,
        2..3,
    );
    execution_sample.print(&format!("candidate-stage-owner phase=replay-execution M={count} fixture=ObservedTemporal-control"), &probe, 3..4);
    let ledger = probe.ledger.lock().expect("profile ledger");
    let label = format!("temporal-clause-phase route=ClauseRunRequest::SampledTemporal trace=Timestamped fixture=temporal_trace/Window M={count}");
    println!("{label} wall_ms={:.6} peak_rss_kib={} temporal_phase_live_bytes={} temporal_phase_peak_bytes={} succeeded=true", temporal_sample.wall.as_secs_f64() * 1e3, temporal_sample.rss_kib, ledger.at_end[1].iter().sum::<usize>(), ledger.peak_total[1]);
    println!(
        "owner-at-peak {label} live_at_peak={:?}",
        &ledger.at_peak[1][..=ledger.phase]
    );
    Ok(())
}
