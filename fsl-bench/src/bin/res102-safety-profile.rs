// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paired CPU profile for RES-102's finite invariant route. Both items live in
//! one checked world and use the same request and subject; only the selected
//! invariant differs.

use std::time::{Duration, Instant};

use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_bench::{mc, route, world};
use fsl_cst::ParserContext;
use fsl_replay::{InvariantClause, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};

const PAIRS: usize = 5;
const OBJECTS: usize = 4;
const VALUES: usize = 8;
const TOP: usize = VALUES - 1;
const DECLARATIONS: &str = "\
invariant Measured using v on M::Cell at current { self.v <= 7 }\n\
invariant AlwaysTrue using v on M::Cell at current { true }\n";

#[derive(Clone, Copy)]
struct Sample {
    measured: Duration,
    control: Duration,
    setup: Duration,
    measured_states: u64,
    measured_edges: u64,
    control_states: u64,
    control_edges: u64,
}

fn run_item(world: &world::World, clause_name: &str) -> Result<(Duration, u64, u64), String> {
    let clause = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)
        .ok_or_else(|| format!("checked invariant {clause_name} was not found"))?;
    let bounds = route::bounds(world::AMPLE);
    let mut context = route::root(&bounds);
    let started = Instant::now();
    let outcome = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(),
            item: ModelCheckItem::Invariant {
                clause: InvariantClause::of(clause),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut context,
    )
    .map_err(|refusal| format!("check_model refused {clause_name}: {refusal:?}"))?;
    let elapsed = started.elapsed();
    match outcome {
        ModelCheckOutcome::Holds { stats, .. } => {
            Ok((elapsed, stats.product_states, stats.product_edges))
        }
        other => Err(format!("invariant {clause_name} did not hold: {other:?}")),
    }
}

fn sample(pair: usize) -> Result<Sample, String> {
    let setup_started = Instant::now();
    let model = mc::ring(OBJECTS, VALUES, false, DECLARATIONS);
    let checked = world::World::build_with_context(&model, &ParserContext::default())
        .map_err(|error| format!("failed to build checked ring: {error}"))?;
    let setup = setup_started.elapsed();

    let measured_first = pair % 2 == 0;
    let (measured, measured_states, measured_edges, control, control_states, control_edges) =
        if measured_first {
            let measured = run_item(&checked, "Measured")?;
            let control = run_item(&checked, "AlwaysTrue")?;
            (
                measured.0, measured.1, measured.2, control.0, control.1, control.2,
            )
        } else {
            let control = run_item(&checked, "AlwaysTrue")?;
            let measured = run_item(&checked, "Measured")?;
            (
                measured.0, measured.1, measured.2, control.0, control.1, control.2,
            )
        };
    if (measured_states, measured_edges) != (control_states, control_edges) {
        return Err(format!(
            "pair {} traversed different graphs: measured={measured_states}/{measured_edges}, control={control_states}/{control_edges}",
            pair + 1
        ));
    }
    Ok(Sample {
        measured,
        control,
        setup,
        measured_states,
        measured_edges,
        control_states,
        control_edges,
    })
}

fn mean(values: &[f64]) -> f64 {
    values.iter().sum::<f64>() / values.len() as f64
}

fn sample_stddev(values: &[f64], average: f64) -> f64 {
    let sum = values
        .iter()
        .map(|value| (value - average).powi(2))
        .sum::<f64>();
    (sum / (values.len() - 1) as f64).sqrt()
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let command_started = Instant::now();
    println!(
        "RES102_PROFILE objects={OBJECTS} values={VALUES} pairs={PAIRS} top={TOP} route=check_model workers=1 reductions=none"
    );
    println!(
        "controls: same checked World and subject; only selected invariant differs; pair order alternates"
    );

    let mut samples = Vec::with_capacity(PAIRS);
    for pair in 0..PAIRS {
        let current = sample(pair)?;
        println!(
            "pair={} order={} setup_ms={:.3} measured_ms={:.3} always_true_ms={:.3} measured_e2e_ms={:.3} gate_margin_ms={:.3} states={}/{} edges={}/{}",
            pair + 1,
            if pair % 2 == 0 { "measured-first" } else { "control-first" },
            current.setup.as_secs_f64() * 1000.0,
            current.measured.as_secs_f64() * 1000.0,
            current.control.as_secs_f64() * 1000.0,
            (current.setup + current.measured).as_secs_f64() * 1000.0,
            (current.measured.as_secs_f64()
                - current.control.as_secs_f64()
                - (current.setup + current.measured).as_secs_f64() / 3.0)
                * 1000.0,
            current.measured_states,
            current.control_states,
            current.measured_edges,
            current.control_edges,
        );
        samples.push(current);
    }

    let deltas: Vec<f64> = samples
        .iter()
        .map(|sample| sample.measured.as_secs_f64() - sample.control.as_secs_f64())
        .collect();
    let e2e: Vec<f64> = samples
        .iter()
        .map(|sample| (sample.setup + sample.measured).as_secs_f64())
        .collect();
    let gate_margins: Vec<f64> = deltas
        .iter()
        .zip(&e2e)
        .map(|(delta, total)| delta - total / 3.0)
        .collect();
    let mean_delta = mean(&deltas);
    let delta_noise = sample_stddev(&deltas, mean_delta);
    // One-sided 95% Student-t multiplier for four degrees of freedom.
    let delta_lower = mean_delta - 2.132 * delta_noise / (PAIRS as f64).sqrt();
    // A 1.5x Amdahl ceiling requires an accelerable share of at least 1/3.
    // Test that threshold directly with paired delta - measured_e2e / 3 values.
    let mean_gate_margin = mean(&gate_margins);
    let gate_margin_noise = sample_stddev(&gate_margins, mean_gate_margin);
    let gate_margin_upper = mean_gate_margin + 2.132 * gate_margin_noise / (PAIRS as f64).sqrt();
    let measured_e2e = mean(&e2e);
    let predicate_share_point = (mean_delta / measured_e2e).clamp(0.0, 1.0);
    let amdahl_point = 1.0 / (1.0 - predicate_share_point);
    let command_elapsed = command_started.elapsed();
    println!(
        "summary mean_delta_ms={:.3} paired_delta_sd_ms={:.3} delta_lower_95_ms={:.3} mean_measured_e2e_ms={:.3} predicate_share_point={:.6} amdahl_point={:.6} gate_margin_mean_ms={:.3} gate_margin_upper_95_ms={:.3} command_elapsed_ms={:.3}",
        mean_delta * 1000.0,
        delta_noise * 1000.0,
        delta_lower * 1000.0,
        measured_e2e * 1000.0,
        predicate_share_point,
        amdahl_point,
        mean_gate_margin * 1000.0,
        gate_margin_upper * 1000.0,
        command_elapsed.as_secs_f64() * 1000.0,
    );
    Ok(())
}
