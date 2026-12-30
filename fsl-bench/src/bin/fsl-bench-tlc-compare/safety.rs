// SPDX-License-Identifier: AGPL-3.0-or-later

//! Reachable-invariant cases. Closure and invariant evidence use separate entry points.

use super::tlc_runtime::run_tlc_with_trace;
use super::{
    action_count, download_tlc_jar, measure_tlc_output, parse_tlc_measurement, run_tlc_config,
    tlc_jvm_version, tlc_options, usage, Family, TlcTier, Variant,
};
#[path = "tlc_witness.rs"]
mod tlc_witness;
use filament_exact::{Bounds, Cancel, CancelCause};
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_bench::field_fixture::fixture_with_property;
use fsl_bench::{
    route,
    rss::peak_rss_kib,
    world::{World, AMPLE},
};
use fsl_cst::ParserContext;
use fsl_eval::simulation::{
    model::{ModelFinding, ModelSystem},
    ConstraintValue, TransitionSystem,
};
use fsl_replay::{
    CounterexampleKind, InvariantClause, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome,
    TemporalCounterexample,
};
use serde_json::{json, Value};
use std::{
    os::unix::process::ExitStatusExt,
    path::Path,
    process::{Command, ExitCode, ExitStatus},
    sync::mpsc,
    time::{Duration, Instant},
};

const WALL_SECONDS: u64 = 600;
const CHILD_WALL_SECONDS: u64 = WALL_SECONDS + 5;
const PARENT_WALL_SCOPE: &str =
    "parent invocation through receipt of raw child output and requested trace bytes; excludes decoding and replay";

#[derive(Clone, Copy)]
enum Case {
    Baseline,
    ThreeFields,
    TerminalStutter { committed: bool },
    Planted,
}

impl Case {
    fn label(self) -> &'static str {
        match self {
            Self::Baseline => "type-and-safety",
            Self::ThreeFields => "three-fields",
            Self::TerminalStutter { committed: true } => "commit-terminal-and-stutter",
            Self::TerminalStutter { committed: false } => "abort-terminal-and-stutter",
            Self::Planted => "planted-false",
        }
    }

    fn predicate(self, family: Family, size: usize) -> (&'static str, String) {
        match (self, family) {
            (Self::Baseline, Family::TwoPhaseCommit) => ("TypeSafety", String::new()),
            (Self::Baseline, Family::Mutex) => (
                "SafetyProbe",
                (0..size)
                    .map(|i| format!("(self.participant{i} != 2 or self.owner = {})", i + 1))
                    .chain(std::iter::once(
                        (0..size)
                            .flat_map(|i| (i + 1..size).map(move |j| (i, j)))
                            .map(|(i, j)| {
                                format!("(self.participant{i} != 2 or self.participant{j} != 2)")
                            })
                            .collect::<Vec<_>>()
                            .join(" and "),
                    ))
                    .collect::<Vec<_>>()
                    .join(" and "),
            ),
            (Self::ThreeFields, Family::TwoPhaseCommit) => (
                "SafetyProbe",
                "self.participant0 != 2 or self.participant1 != 2 or self.coordinator = 2".into(),
            ),
            (Self::ThreeFields, Family::Mutex) => (
                "SafetyProbe",
                "self.participant0 != 2 or (self.owner = 1 and self.participant1 != 2)".into(),
            ),
            (Self::TerminalStutter { committed }, Family::TwoPhaseCommit) => (
                "SafetyProbe",
                format!(
                    "not ({})",
                    terminal_expression(size, if committed { 2 } else { 3 })
                ),
            ),
            (Self::Planted, Family::Mutex) => ("SafetyProbe", "self.owner != 1".into()),
            _ => unreachable!("unsupported safety control"),
        }
    }

    fn tlc_invariants(self, family: Family, size: usize) -> String {
        match self {
            Self::Baseline => format!(
                "INVARIANT TypeOK\nINVARIANT {}\n{}",
                family.invariant_name(),
                if family == Family::Mutex {
                    "INVARIANT OwnerAgreement\n"
                } else if size == 3 {
                    "INVARIANT TerminalIsClosed\n"
                } else {
                    ""
                },
            ),
            Self::ThreeFields => "INVARIANT ThreeFieldSafety\n".into(),
            Self::TerminalStutter { committed: true } => {
                "INVARIANT NeverCommittedTerminal\n".into()
            }
            Self::TerminalStutter { committed: false } => "INVARIANT NeverAbortedTerminal\n".into(),
            Self::Planted => "INVARIANT NeverOwnerOne\n".into(),
        }
    }

    fn violation(self, size: usize) -> Option<(&'static str, usize)> {
        match self {
            Self::TerminalStutter { committed: true } => {
                Some(("NeverCommittedTerminal", 2 * size + 2))
            }
            Self::TerminalStutter { committed: false } => Some(("NeverAbortedTerminal", size + 2)),
            Self::Planted => Some(("NeverOwnerOne", 2)),
            Self::Baseline | Self::ThreeFields => None,
        }
    }
}

fn terminal_expression(size: usize, phase: u8) -> String {
    std::iter::once(format!("self.coordinator = {phase}"))
        .chain((0..size).map(|i| format!("self.participant{i} = {phase}")))
        .collect::<Vec<_>>()
        .join(" and ")
}

fn replay_prefix(
    world: &World,
    clause: &str,
    payload: &TemporalCounterexample,
    limits: ModelCheckLimits,
    terminal_no_op: Option<(&str, &str)>,
) -> Result<Value, String> {
    if payload.lasso.is_some() || !matches!(payload.kind, CounterexampleKind::Formula) {
        return Err("expected a finite invariant witness".into());
    }
    let bounds = route::bounds(AMPLE);
    let mut context = route::root(&bounds);
    let system = ModelSystem::new(world.subject().simulation, &mut context)
        .map_err(|error| format!("QSL replay setup: {error:?}"))?;
    let mut state = system
        .try_initial(&mut context)
        .map_err(|error| format!("QSL replay initial: {error:?}"))?
        .into_iter()
        .nth(usize::try_from(payload.initial_state).map_err(|error| error.to_string())?)
        .ok_or("QSL witness names a missing initial state")?;
    let mut prefix = Vec::new();
    for (position, step) in payload.prefix.iter().enumerate() {
        let truth = system
            .constraint_value(&state, clause, &mut context)
            .map_err(|error| format!("QSL replay invariant: {error:?}"))?;
        if !matches!(truth, ConstraintValue::Holds) || step.delay.is_some() {
            return Err(format!(
                "QSL witness does not give the first untimed violation at position {position}"
            ));
        }
        let mut found = None;
        for (transition, next) in system
            .successors(&state, &mut context)
            .map_err(|error| format!("QSL replay expansion: {error:?}"))?
            .successors
        {
            if transition != step.transition {
                continue;
            }
            let (bytes, key) = system
                .state_key(&next, limits.identity, &context)
                .map_err(|error| format!("QSL replay key: {error:?}"))?;
            if key == step.post_state {
                prefix.push(json!({
                    "transition": format!("{transition:?}"),
                    "post_state_canonical": String::from_utf8(bytes).map_err(|error| error.to_string())?,
                }));
                found = Some(next);
                break;
            }
        }
        state = found
            .ok_or("no replayed successor matched the witness transition and post-state key")?;
    }
    let truth = system
        .constraint_value(&state, clause, &mut context)
        .map_err(|error| format!("QSL replay invariant: {error:?}"))?;
    if !matches!(truth, ConstraintValue::Boundary) {
        return Err("replayed final state does not violate the selected invariant".into());
    }
    let mut stutters = None;
    if let Some((expected_package, expected_node)) = terminal_no_op {
        let (_, terminal_key) = system
            .state_key(&state, limits.identity, &context)
            .map_err(|error| format!("QSL terminal key: {error:?}"))?;
        let expansion = system
            .successors(&state, &mut context)
            .map_err(|error| format!("QSL terminal expansion: {error:?}"))?;
        let [(transition, next)] = expansion.successors.as_slice() else {
            return Err(format!(
                "expected one explicit terminal no-op, got {}",
                expansion.successors.len()
            ));
        };
        let operation: Value = serde_json::from_str(transition.operation())
            .map_err(|error| format!("decode QSL terminal operation identity: {error}"))?;
        if operation["package"].as_str() != Some(expected_package)
            || operation["node"].as_str() != Some(expected_node)
        {
            return Err(format!(
                "terminal successor does not use authored no-op {expected_node}: {operation}"
            ));
        }
        let (_, key) = system
            .state_key(next, limits.identity, &context)
            .map_err(|error| format!("QSL terminal successor key: {error:?}"))?;
        if key != terminal_key {
            return Err("intended terminal has a non-stutter successor".into());
        }
        // Expansion reads the invariant on its input state before running
        // operations. Only the planted finding at that anchor is expected.
        if !matches!(
            expansion.findings.as_slice(),
            [ModelFinding::InvariantViolated { clause: found, self_object, anchor }]
                if found == clause && self_object.object().as_str() == "system"
                    && state.anchor() == Some(anchor)
        ) {
            return Err(format!(
                "terminal no-op did not produce exactly its planted finding: {:?}",
                expansion.findings
            ));
        }
        stutters = Some(1);
    }
    Ok(json!({
        "depth": payload.prefix.len(), "initial_state": payload.initial_state,
        "prefix": prefix, "native_replay": "first_false_reproduced",
        "terminal_stutter_edges": stutters,
        "terminal_no_op_node": terminal_no_op.map(|(_, node)| node),
    }))
}

fn qsl(family: Family, size: usize, case: Case) -> Result<Value, String> {
    let (sender, receiver) = mpsc::channel::<()>();
    let cancel = Cancel::new();
    let timer_cancel = cancel.clone();
    let started = Instant::now();
    std::thread::scope(|scope| {
        let timer = scope.spawn(move || {
            if matches!(
                receiver.recv_timeout(Duration::from_secs(WALL_SECONDS)),
                Err(mpsc::RecvTimeoutError::Timeout)
            ) {
                timer_cancel.cancel(CancelCause::Deadline);
            }
        });
        let result = qsl_inner(family, size, case, cancel, started);
        drop(sender);
        timer
            .join()
            .map_err(|_| "QSL safety deadline thread failed")?;
        result
    })
}

#[derive(Debug, Default)]
struct RouteProbe {
    preparation: std::sync::Mutex<Preparation>,
    parents: std::sync::atomic::AtomicU64,
    candidates: std::sync::atomic::AtomicU64,
    materialized: std::sync::atomic::AtomicU64,
    packed_parents: std::sync::atomic::AtomicU64,
    packed_edges: std::sync::atomic::AtomicU64,
    packed_observations: std::sync::atomic::AtomicU64,
    actions: std::sync::atomic::AtomicU64,
    key_bits: std::sync::atomic::AtomicU32,
    probes: std::sync::atomic::AtomicU64,
    attempted: std::sync::atomic::AtomicU64,
    serializations: std::sync::atomic::AtomicU64,
    unpacks: std::sync::atomic::AtomicU64,
    prepared_serializations: std::sync::atomic::AtomicU64,
    prepared_unpacks: std::sync::atomic::AtomicU64,
}

#[derive(Debug, Default)]
struct Preparation {
    start: Option<Instant>,
    elapsed: Duration,
    routes: Vec<String>,
    visits: u64,
    bytes: u64,
}

impl fsl_eval::simulation::model::NativeExecutionProbe for RouteProbe {
    fn preparing(&self) {
        self.preparation.lock().unwrap().start = Some(Instant::now());
    }

    fn prepared(&self, route: &str, visits: u64, bytes: u64) {
        let mut prep = self.preparation.lock().unwrap();
        let elapsed = prep.start.take().unwrap().elapsed();
        prep.elapsed += elapsed;
        prep.routes.push(route.to_owned());
        prep.visits += visits;
        prep.bytes += bytes;
    }

    fn expanded(&self, steps: u64, successors: usize) {
        use std::sync::atomic::Ordering::Relaxed;
        self.parents.fetch_add(1, Relaxed);
        self.candidates.fetch_add(steps, Relaxed);
        self.materialized.fetch_add(successors as u64, Relaxed);
    }

    fn scalar_expanded(&self, successors: u64) {
        use std::sync::atomic::Ordering::Relaxed;
        self.packed_parents.fetch_add(1, Relaxed);
        self.packed_edges.fetch_add(successors, Relaxed);
    }

    fn scalar_observed(&self) {
        self.packed_observations
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    fn scalar_ready(&self, actions: u32, key_bits: u32) {
        use std::sync::atomic::Ordering::Relaxed;
        self.key_bits.store(key_bits, Relaxed);
        self.actions.store(actions.into(), Relaxed);
        self.prepared_serializations
            .store(self.serializations.load(Relaxed), Relaxed);
        self.prepared_unpacks
            .store(self.unpacks.load(Relaxed), Relaxed);
    }

    fn scalar_attempts(&self, positions: u32) {
        self.attempted
            .fetch_add(positions.into(), std::sync::atomic::Ordering::Relaxed);
    }

    fn scalar_probes(&self, count: u64) {
        self.probes
            .fetch_add(count, std::sync::atomic::Ordering::Relaxed);
    }

    fn transition_serialized(&self) {
        self.serializations
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    fn row_unpacked(&self) {
        self.unpacks
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
}

fn qsl_inner(
    family: Family,
    size: usize,
    case: Case,
    cancel: Cancel,
    started: Instant,
) -> Result<Value, String> {
    let variant = match std::env::var("QSL_SAFETY_ENCODING").as_deref() {
        Ok("split") | Err(std::env::VarError::NotPresent) => Variant::Split,
        Ok("full-frame") if matches!(case, Case::Baseline) => Variant::FullFrame,
        _ => return Err("expected split or full-frame (baseline only)".into()),
    };
    let (name, predicate) = case.predicate(family, size);
    let model = if !predicate.is_empty() {
        let predicate = if matches!(case, Case::Baseline) {
            // Native intake enforces the declared integer field types. Make the
            // matching TypeOK read explicit in this invariant as well.
            let types = format!("self.owner >= 0 and self.owner <= {size}");
            let fields = (0..size)
                .map(|i| format!("self.participant{i} >= 0 and self.participant{i} <= 2"))
                .collect::<Vec<_>>()
                .join(" and ");
            format!("{types} and {fields} and ({predicate})")
        } else {
            predicate
        };
        fixture_with_property(family, size, variant, Some((name, &predicate)))
    } else {
        fixture_with_property(family, size, variant, None)
    };
    let world = World::build_with_context(&model, &ParserContext::new())
        .map_err(|error| format!("QSL safety fixture: {error}"))?;
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == name)
        .ok_or_else(|| format!("QSL fixture lacks invariant {name}"))?;
    // This is a named invariant. Only a possible item uses phase-zero
    // witness sampling, so pass the ordinary product defaults unchanged.
    let limits = ModelCheckLimits::default();
    let bounds = Bounds::new(AMPLE, cancel);
    let mut context = route::root(&bounds);
    let native = match std::env::var("QSL_SAFETY_ROUTE").as_deref() {
        Ok("reference") => false,
        Ok("native") | Err(std::env::VarError::NotPresent) => true,
        _ => return Err("QSL_SAFETY_ROUTE must be native or reference".into()),
    };
    let probe = std::sync::Arc::new(RouteProbe::default());
    let mut subject = world.subject();
    subject.simulation.input = subject.simulation.input.with_native_probe(probe.clone());
    let workers = match std::env::var("QSL_SAFETY_WORKERS") {
        Ok(value) => value
            .parse::<std::num::NonZeroUsize>()
            .map_err(|_| "QSL_SAFETY_WORKERS must be positive")?
            .get(),
        Err(std::env::VarError::NotPresent) => 1,
        Err(_) => return Err("invalid QSL_SAFETY_WORKERS".into()),
    };
    if !native && workers != 1 {
        return Err("the paired reference measurement uses one worker".into());
    }
    let mut request = ModelCheckRequest {
        workers,
        temporal_clock_selections: &[],
        subject,
        item: ModelCheckItem::Invariant {
            clause: InvariantClause::of(invariant),
        },
        max_depth: None,
        limits,
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        reductions: Default::default(),
        smt_encoding: Default::default(),
        smt_run: Default::default(),
    };
    let certificate_request = if std::env::var("QSL_SAFETY_CHECK_CLOSURE").as_deref() == Ok("1") {
        Some(
            request
                .certificate_request(None, |subject| {
                    fsl_replay::checked_subject(&subject.simulation, Vec::new())
                })
                .ok_or("safety request lacks its checked subject")?,
        )
    } else {
        None
    };
    if native {
        fsl_command::linked_engines()
            .map_err(|error| format!("linked EN-1 registration: {error:?}"))?
            .bind_model_request(&mut request);
        if request
            .subject
            .simulation
            .input
            .native_kernel_compiler()
            .is_none()
        {
            return Err("linked EN-1 lacks its native compiler".into());
        }
    }
    let checking = Instant::now();
    #[cfg(feature = "capacity-measure")]
    fsl_replay_base::measurement_support::reset_spill_collection_capacities();
    #[cfg(feature = "heap-probe")]
    let (outcome, heap) = {
        let mut outcome = None;
        let heap = allocation_counter::measure(|| {
            outcome = Some(check_model(request, &mut context));
        });
        (outcome.expect("measured check ran"), heap)
    };
    #[cfg(not(feature = "heap-probe"))]
    let outcome = check_model(request, &mut context);
    #[cfg(feature = "capacity-measure")]
    let capacities = fsl_replay_base::measurement_support::take_spill_collection_capacities();
    let outcome = outcome.map_err(|error| format!("QSL safety check: {error:?}"))?;
    let elapsed = started.elapsed().as_secs_f64();
    let check_elapsed = checking.elapsed();
    let prep = probe.preparation.lock().unwrap();
    use std::sync::atomic::Ordering::Relaxed;
    let parents = probe.parents.load(Relaxed);
    let candidates = probe.candidates.load(Relaxed);
    let packed_parents = probe.packed_parents.load(Relaxed);
    let packed_edges = probe.packed_edges.load(Relaxed);
    let packed_observations = probe.packed_observations.load(Relaxed);
    let actions = probe.actions.load(Relaxed);
    let attempted = probe.attempted.load(Relaxed);
    let probes = probe.probes.load(Relaxed);
    let serializations = probe.serializations.load(Relaxed);
    let unpacks = probe.unpacks.load(Relaxed);
    let after_prepare_serializations = serializations - probe.prepared_serializations.load(Relaxed);
    let after_prepare_unpacks = unpacks - probe.prepared_unpacks.load(Relaxed);
    let packed_complete = matches!(&outcome, ModelCheckOutcome::HoldsReduced { reductions, .. }
        if reductions.is_empty() && packed_parents != 0 && parents == 0);
    let complete = packed_complete || matches!(outcome, ModelCheckOutcome::Holds { .. });
    let peak_rss_kib = peak_rss_kib();
    if native
        && (prep.routes.iter().any(|route| route != "native")
            || (complete && packed_parents == 0 && (parents == 0 || candidates == 0)))
    {
        return Err(format!(
            "native work not established: {prep:?}, parents={parents}, candidates={candidates}"
        ));
    }
    let stats = outcome.stats();
    if std::env::var("QSL_SAFETY_REQUIRE_PACKED").as_deref() == Ok("1")
        && (prep.routes.is_empty()
            || packed_observations == 0
            || parents != 0
            || after_prepare_serializations != 0
            || (complete
                && (packed_parents != stats.product_states
                    // Each safety fixture has one concrete initial row.
                    || packed_edges.checked_add(1) != Some(probes)
                    || after_prepare_unpacks != 0
                    || actions.checked_mul(packed_parents) != Some(attempted)
                    || packed_observations != stats.product_states
                    || packed_edges != stats.product_edges)))
    {
        return Err(format!("packed execution mismatch: parents={packed_parents}, edges={packed_edges}, observations={packed_observations}, probes={probes}, generic parents={parents}, attempts={attempted}, serializations after preparation={after_prepare_serializations}, unpacks after preparation={after_prepare_unpacks}, stats={stats:?}"));
    }
    let mut record = json!({
        "format": "qsl1907-safety/1", "tool": "qsl", "family": family.label(),
        "size": size, "case": case.label(), "workers": 1, "wall_s": elapsed,
        "requested_workers": workers, "encoding": variant.label(),
        "peak_rss_kib": peak_rss_kib, "wall_cap_s": WALL_SECONDS,
        "states": stats.product_states, "edges_including_explicit_noops": stats.product_edges,
        "depth": stats.depth, "limits": {
            "explore.states": limits.limits.max_states,
            "explore.transitions": limits.limits.max_transitions,
        },
        "requested_route": if native { "native" } else { "reference" },
        "preparation_routes": prep.routes, "prepare_s": prep.elapsed.as_secs_f64(),
        "prepare_visits": prep.visits, "code_and_table_bytes": prep.bytes,
        "check_excluding_prepare_s": check_elapsed.saturating_sub(prep.elapsed).as_secs_f64(),
        "native_parents": parents, "native_candidates": candidates,
        "native_materializations": probe.materialized.load(Relaxed),
        "packed_parents": packed_parents, "packed_edges": packed_edges,
        "packed_invariant_reads": packed_observations,
        "timing_scope": "fixture and check through outcome, excludes replay and report",
    });
    #[cfg(feature = "capacity-measure")]
    {
        record["frontier_capacity_bytes"] = json!(capacities.frontier_bytes);
        record["seen_set_capacity_bytes"] = json!(capacities.seen_set_bytes);
        record["unattributed_peak_rss_after_owner_capacities_bytes"] =
            json!(peak_rss_kib.map(|kib| {
                kib.saturating_mul(1024)
                    .saturating_sub(capacities.frontier_bytes)
                    .saturating_sub(capacities.seen_set_bytes)
            }));
        record["unattributed_peak_rss_scope"] = json!(
            "process peak RSS minus end-of-owner Vec capacities; residual includes payload and allocator overhead and the samples may be from different instants"
        );
    }
    record["work"] = json!({
        "prepared_actions": actions, "attempted_operations": attempted,
        "dense_key_bits": probe.key_bits.load(Relaxed),
        "membership_probes": probes,
        "transition_serializations": serializations, "row_unpacks": unpacks,
        "after_prepare_transition_serializations": after_prepare_serializations,
        "after_prepare_row_unpacks_including_witness": after_prepare_unpacks,
    });
    #[cfg(feature = "heap-probe")]
    {
        record["check_thread_heap"] = json!({
            "allocations": heap.count_total, "allocated_bytes": heap.bytes_total,
            "peak_live_bytes": heap.bytes_max,
            "scope": "check_model caller thread including preparation and result construction"
        });
    }
    if complete {
        if stats.product_states != family.expected_states(size) {
            return Err(format!(
                "unexpected reachable state count: {}",
                stats.product_states
            ));
        }
        record["action_edges"] = json!(stats
            .product_edges
            .checked_sub(stats.product_states)
            .ok_or("completed QSL safety counts lack the explicit no-op edges")?);
        record["states_per_second"] = json!(stats.product_states as f64 / elapsed);
    }
    match outcome {
        ModelCheckOutcome::HoldsReduced { .. } if packed_complete => {
            if certificate_request.is_some() {
                return Err("packed result does not carry the requested closure".into());
            }
            record["status"] = json!("holds");
            record["proof_strength"] = json!("reachable_invariant_no_evidence");
        }
        ModelCheckOutcome::Holds {
            certificate: fsl_replay::ProofCertificate::Closure(closure),
            ..
        } => {
            record["status"] = json!("holds");
            record["proof_strength"] = if closure.states.is_empty() {
                json!("reachable_invariant_no_evidence")
            } else {
                json!("reachable_invariant_closure_produced_unchecked")
            };
            if let Some(certificate_request) = certificate_request {
                let checking = Instant::now();
                let verdict = fsl_replay::check_closure(
                    &certificate_request,
                    &closure,
                    &limits,
                    &mut context,
                )
                .map_err(|error| format!("independent closure check refused: {error:?}"))?;
                if !matches!(verdict, fsl_replay::TemporalCertificateCheck::Accepted) {
                    return Err(format!("independent closure check failed: {verdict:?}"));
                }
                record["independent_check_s"] = json!(checking.elapsed().as_secs_f64());
                record["through_evidence_s"] = json!(started.elapsed().as_secs_f64());
                record["through_evidence_peak_rss_kib"] = json!(peak_rss_kib());
                record["proof_strength"] =
                    json!("exact_reachable_invariant_with_core_checked_certificate");
            }
        }
        ModelCheckOutcome::Stopped { stop, .. } => {
            record["status"] = json!("stopped");
            record["proof_strength"] = json!("none");
            record["stop"] = serde_json::to_value(stop.wire::<(), _>(|_| ()))
                .map_err(|error| error.to_string())?;
        }
        ModelCheckOutcome::Violated { counterexample, .. } => {
            record["status"] = json!("violated");
            record["proof_strength"] = json!("concrete_replayed_counterexample");
            let no_op_node = model.ident(&format!(
                "{}/step{}",
                model.object,
                action_count(family, size)
            ));
            let terminal_no_op = matches!(case, Case::TerminalStutter { .. })
                .then_some((model.package.as_str(), no_op_node.as_str()));
            record["witness"] =
                replay_prefix(&world, name, &counterexample, limits, terminal_no_op)?;
        }
        other => {
            record["status"] = json!("unmatched");
            record["proof_strength"] = json!("none");
            record["diagnostic"] = json!(format!("{other:?}"));
        }
    }
    Ok(record)
}

fn tlc(
    family: Family,
    size: usize,
    case: Case,
    jar: &Path,
    tier: TlcTier,
) -> Result<Value, String> {
    let config = format!(
        "SPECIFICATION Spec\nCONSTANT N = {size}\n{}",
        case.tlc_invariants(family, size)
    );
    let mut record = json!({
        "format": "qsl1907-safety/1", "tool": "tlc", "family": family.label(),
        "size": size, "case": case.label(), "workers": 1, "wall_cap_s": WALL_SECONDS,
        "jvm": tlc_jvm_version()?, "options": tlc_options(tier),
        "timing_scope": "external JVM process wall through TLC result",
    });
    let invocation = Instant::now();
    let (output, trace) = if case.violation(size).is_some() {
        record["trace_option"] = json!("-dumpTrace json witness.json");
        run_tlc_with_trace(
            family.module_name(),
            family.module_source(),
            &config,
            jar,
            tier,
        )?
    } else {
        (
            run_tlc_config(
                family.module_name(),
                family.module_source(),
                &config,
                jar,
                tier,
            )?,
            None,
        )
    };
    record["parent_arm_wall_s"] = json!(invocation.elapsed().as_secs_f64());
    record["parent_arm_wall_scope"] = json!(PARENT_WALL_SCOPE);
    if output.status.success() {
        let measured = measure_tlc_output(output)?;
        record["status"] = json!("holds");
        record["proof_strength"] = json!("tlc_reachable_invariant_under_tool_fingerprints");
        record["states"] = json!(measured.states);
        record["action_edges"] = json!(measured.edges);
        record["wall_s"] = json!(measured.elapsed_secs);
        record["states_per_second"] = json!(measured.states_per_second());
        record["peak_rss_kib"] = json!(measured.peak_rss_kib);
        record["tlc_version"] = json!(measured.version);
    } else {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        record["exit_code"] = json!(output.status.code());
        if let Some(stop) = child_interruption(output.status, WALL_SECONDS) {
            record["status"] = json!("stopped");
            record["proof_strength"] = json!("none");
            record["stop"] = stop;
        } else if let Some((name, _)) = case.violation(size) {
            let marker = format!("Invariant {name} is violated");
            let last = stdout
                .lines()
                .filter_map(|line| line.strip_prefix("State "))
                .filter_map(|line| line.split_once(':'))
                .filter_map(|(number, _)| number.parse::<usize>().ok())
                .next_back();
            if output.status.code() != Some(12) || !stdout.contains(&marker) || last.is_none() {
                return Err(format!(
                    "TLC did not report the planted invariant violation: {stdout}\n{stderr}"
                ));
            }
            if let Ok(measured) = parse_tlc_measurement(&output.stdout, &output.stderr) {
                record["states_before_violation"] = json!(measured.states);
                record["action_edges_before_violation"] = json!(measured.edges);
                record["wall_s"] = json!(measured.elapsed_secs);
                record["peak_rss_kib"] = json!(measured.peak_rss_kib);
                record["tlc_version"] = json!(measured.version);
            }
            record["status"] = json!("violated");
            record["proof_strength"] = json!("tlc_concrete_trace");
            let trace = trace
                .as_deref()
                .ok_or("TLC did not retain the structured witness")?;
            let trace = serde_json::from_slice(trace)
                .map_err(|error| format!("decode TLC structured invariant witness: {error}"))?;
            let replayed = tlc_witness::replay(&trace, family, size, case)?;
            if last
                .and_then(|state_number| state_number.checked_sub(1))
                .map(|d| d as u64)
                != replayed["depth"].as_u64()
            {
                return Err("TLC stdout and structured witness depths differ".into());
            }
            record["witness"] = replayed;
        } else {
            return Err(format!(
                "TLC safety failed with {}: {stdout}\n{stderr}",
                output.status
            ));
        }
    }
    Ok(record)
}

fn parse_family_and_size(arguments: &mut impl Iterator<Item = String>) -> Option<(Family, usize)> {
    let family = Family::parse(&arguments.next()?)?;
    let size = arguments.next()?.parse().ok()?;
    if !matches!(
        (family, size),
        (Family::TwoPhaseCommit, 3 | 5 | 7 | 12 | 14) | (Family::Mutex, 3 | 5 | 7)
    ) {
        return None;
    }
    Some((family, size))
}

fn run(f: impl FnOnce() -> Result<(), String>) -> ExitCode {
    match f() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn qsl_arguments(arguments: &mut impl Iterator<Item = String>) -> Option<(Family, usize, Case)> {
    let Some((family, size)) = parse_family_and_size(arguments) else {
        return None;
    };
    let case = match (arguments.next().as_deref(), family, size) {
        (None | Some("type-and-safety"), _, _) => Case::Baseline,
        (Some("three-fields"), _, 3) => Case::ThreeFields,
        (Some("abort-terminal-and-stutter"), Family::TwoPhaseCommit, 3) => {
            Case::TerminalStutter { committed: false }
        }
        (Some("commit-terminal-and-stutter"), Family::TwoPhaseCommit, 3) => {
            Case::TerminalStutter { committed: true }
        }
        (Some("planted-false"), Family::Mutex, 3) => Case::Planted,
        _ => return None,
    };
    if arguments.next().is_some() {
        return None;
    }
    Some((family, size, case))
}

pub(super) fn qsl_only(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some((family, size, case)) = qsl_arguments(arguments) else {
        return usage();
    };
    run(|| {
        println!("{}", qsl_child(family, size, case)?);
        Ok(())
    })
}

pub(super) fn qsl_child_entry(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some((family, size, case)) = qsl_arguments(arguments) else {
        return usage();
    };
    run(|| {
        println!("{}", qsl(family, size, case)?);
        Ok(())
    })
}

pub(super) fn tlc_only(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some((family, size)) = parse_family_and_size(arguments) else {
        return usage();
    };
    if arguments.next().is_some() {
        return usage();
    }
    run(|| {
        let (_directory, jar) = download_tlc_jar()?;
        for tier in [TlcTier::Ordinary, TlcTier::C1] {
            println!("{}", tlc(family, size, Case::Baseline, &jar, tier)?);
        }
        Ok(())
    })
}

fn qsl_child(family: Family, size: usize, case: Case) -> Result<Value, String> {
    qsl_arm(family, size, case, false)
}

fn qsl_arm(family: Family, size: usize, case: Case, reference: bool) -> Result<Value, String> {
    // Keep per-arm QSL RSS and give the typed deadline time to settle, even
    // if fixture construction or an inner operation fails to poll it promptly.
    let executable = std::env::current_exe().map_err(|err| err.to_string())?;
    let started = Instant::now();
    let mut command = Command::new("timeout");
    if reference {
        command
            .env("QSL_SAFETY_ROUTE", "reference")
            .env("QSL_SAFETY_WORKERS", "1")
            .env_remove("QSL_SAFETY_REQUIRE_PACKED");
    }
    let output = command
        .args(["--kill-after=5s", &format!("{CHILD_WALL_SECONDS}s")])
        .arg(executable)
        .args([
            "--qsl-safety-child",
            family.label(),
            &size.to_string(),
            case.label(),
        ])
        .output()
        .map_err(|err| format!("start QSL safety child: {err}"))?;
    let elapsed = started.elapsed().as_secs_f64();
    if let Some(stop) = child_interruption(output.status, CHILD_WALL_SECONDS) {
        return Ok(json!({
            "format": "qsl1907-safety/1", "tool": "qsl", "family": family.label(),
            "size": size, "case": case.label(), "workers": 1, "status": "stopped",
            "proof_strength": "none", "parent_arm_wall_s": elapsed,
            "parent_arm_wall_scope": PARENT_WALL_SCOPE,
            "exit_code": output.status.code(),
            "stop": stop,
        }));
    }
    if !output.status.success() {
        return Err(format!(
            "QSL safety child failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let mut record: Value = serde_json::from_slice(&output.stdout)
        .map_err(|err| format!("QSL safety child result: {err}"))?;
    record["parent_arm_wall_s"] = json!(elapsed);
    record["parent_arm_wall_scope"] = json!(PARENT_WALL_SCOPE);
    Ok(record)
}

fn child_interruption(status: ExitStatus, configured_wall_s: u64) -> Option<Value> {
    match (status.code(), status.signal()) {
        (Some(124), _) => Some(json!({
            "category": "external_deadline", "setting": "child_wall_cap_s",
            "bound": configured_wall_s, "kill_grace_s": 5,
        })),
        (Some(137), _) | (_, Some(_)) => Some(json!({
            "category": "external_termination_unattributed",
            "exit_code": status.code(), "signal": status.signal(),
            "configured_wall_cap_s": configured_wall_s,
        })),
        _ => None,
    }
}

pub(super) fn paired(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some((family, size)) = parse_family_and_size(arguments) else {
        return usage();
    };
    if arguments.next().is_some() {
        return usage();
    }
    run(|| {
        let (_directory, jar) = download_tlc_jar()?;
        let qsl = qsl_child(family, size, Case::Baseline)?;
        println!("{qsl}");
        for (tier, mode) in [(TlcTier::Ordinary, "ordinary"), (TlcTier::C1, "c1")] {
            let reference = tlc(family, size, Case::Baseline, &jar, tier)?;
            println!("{reference}");
            let complete = qsl["status"] == "holds" && reference["status"] == "holds";
            let parity = complete && matching_graph(&qsl, &reference);
            println!(
                "{}",
                json!({
                    "format": "qsl1907-safety-pair/1", "family": family.label(), "size": size, "tlc_mode": mode,
                    "both_complete": complete, "matching_counts": parity,
                })
            );
            if complete && !parity {
                return Err(format!(
                    "completed QSL/TLC invariant counts disagree at {size}"
                ));
            }
        }
        Ok(())
    })
}

fn matching_graph(qsl: &Value, reference: &Value) -> bool {
    qsl["states"] == reference["states"] && qsl["action_edges"] == reference["action_edges"]
}

pub(super) fn controls(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    if arguments.next().is_some() {
        return usage();
    }
    run(|| {
        let (_directory, jar) = download_tlc_jar()?;
        let size = 3;
        for (family, case) in [
            (Family::TwoPhaseCommit, Case::Baseline),
            (Family::Mutex, Case::Baseline),
            (Family::TwoPhaseCommit, Case::ThreeFields),
            (Family::Mutex, Case::ThreeFields),
            (
                Family::TwoPhaseCommit,
                Case::TerminalStutter { committed: false },
            ),
            (
                Family::TwoPhaseCommit,
                Case::TerminalStutter { committed: true },
            ),
            (Family::Mutex, Case::Planted),
        ] {
            let qsl = qsl_child(family, size, case)?;
            // TLC can choose a different shortest trace. Use the ordinary
            // QSL reference explorer to check every ordered label and post-key.
            if case.violation(size).is_some() {
                let ordinary = qsl_arm(family, size, case, true)?;
                if ordinary["status"] != "violated" || ordinary["witness"] != qsl["witness"] {
                    return Err(format!(
                        "ordered witness mismatch on {} {}: {ordinary} versus {qsl}",
                        family.label(),
                        case.label()
                    ));
                }
                println!("{ordinary}");
            }
            let reference = tlc(family, size, case, &jar, TlcTier::Ordinary)?;
            println!("{qsl}");
            println!("{reference}");
            let matched = match case.violation(size) {
                Some((_, depth)) => {
                    qsl["status"] == "violated"
                        && reference["status"] == "violated"
                        && qsl["witness"]["depth"] == depth
                        && reference["witness"]["depth"] == depth
                }
                None => {
                    qsl["status"] == "holds"
                        && reference["status"] == "holds"
                        && matching_graph(&qsl, &reference)
                }
            };
            if !matched {
                return Err(format!(
                    "safety control did not match: {} {}",
                    family.label(),
                    case.label()
                ));
            }
        }
        Ok(())
    })
}
