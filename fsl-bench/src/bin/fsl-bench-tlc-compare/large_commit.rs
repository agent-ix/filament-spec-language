// SPDX-License-Identifier: AGPL-3.0-or-later
//! Large two-phase commit graph controls. The analytic profile never supplies
//! an observed state count. The byte BFS and TLC both enumerate the graph.

use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::Instant;

use serde_json::{json, Value};

use super::{
    download_tlc_jar, level_profile, run_oracle_child_process, run_qsl_graph_child,
    run_stateright_child_process, run_tlc, tlc_jvm_version, tlc_options, usage, Family,
    Measurement, TlcTier, Variant, GRAPH_WALL_LIMIT_SECS,
};

fn expected_levels(n: u32) -> BTreeMap<u64, u64> {
    // Coefficients of 1 + x(1+x)^n + x²(1+2x)^n + x^(n+2)(1+x)^n.
    let mut coefficients = BTreeMap::from([(0, 1)]);
    let mut choose = 1;
    for k in 0..=n {
        *coefficients.entry(u64::from(k + 1)).or_default() += choose;
        *coefficients.entry(u64::from(k + 2)).or_default() += choose * 2u64.pow(k);
        *coefficients.entry(u64::from(n + k + 2)).or_default() += choose;
        choose = choose * u64::from(n - k) / u64::from(k + 1);
    }
    coefficients
}

fn expected_action_edges(n: u32) -> u64 {
    // One prepare and one commit, one abort per prepared state, and n choices
    // of participant. For each participant, ready and committed each visit a
    // binary product; an abort accepts either of two inputs in a ternary product.
    2 + (u64::from(n) + 1) * 2u64.pow(n) + 2 * u64::from(n) * 3u64.pow(n - 1)
}

fn ticket_expected_states(n: u32) -> Option<u64> {
    match n {
        11 => Some(181_244),
        13 => Some(1_610_708),
        _ => None,
    }
}

fn measurement(value: &Measurement, parent_wall_secs: f64) -> Value {
    json!({
        "status": "complete",
        "states": value.states,
        "action_edges": value.edges - value.no_op_edges,
        "reported_depth": value.depth,
        "scope_wall_s": value.elapsed_secs,
        "parent_wall_s": parent_wall_secs,
        "states_per_parent_wall_s": value.states as f64 / parent_wall_secs,
        "states_per_scope_wall_s": value.states_per_second(),
        "peak_rss_kib": value.peak_rss_kib,
        "workers": value.workers,
        "version": value.version,
    })
}

fn ticket_disposition(
    n: u32,
    count_matches: bool,
    independent_graph_agreement: bool,
    qsl_matches: Option<bool>,
    qsl_bounded_stop: bool,
) -> (&'static str, bool) {
    if !independent_graph_agreement {
        ("independent_graph_disagreement", false)
    } else if qsl_matches == Some(false) {
        ("qsl_graph_disagreement", false)
    } else if n == 11 && count_matches && qsl_bounded_stop {
        ("accepted_documented_bounded_stop", true)
    } else if !count_matches {
        ("unmet_ticket_state_count", false)
    } else if qsl_bounded_stop {
        ("unmet_qsl_completion", false)
    } else if qsl_matches == Some(true) {
        ("accepted_matching_graph", true)
    } else {
        ("unproven_qsl_result", false)
    }
}

pub(super) fn run(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let size = match arguments.next().as_deref() {
        Some("11") => 11,
        Some("13") => 13,
        _ => return usage(),
    };
    if arguments.next().is_some() {
        return usage();
    }
    match measure(size) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn measure(size: usize) -> Result<bool, String> {
    let family = Family::TwoPhaseCommit;
    let n = u32::try_from(size).map_err(|error| error.to_string())?;
    let levels = expected_levels(n);
    let expected_states: u64 = levels.values().sum();
    let expected_edges = expected_action_edges(n);
    let expected_depth = u64::from(2 * n + 2);
    let acceptance_count = ticket_expected_states(n)
        .ok_or_else(|| format!("unsupported large-commit acceptance size {n}"))?;
    let (_jar_dir, jar) = download_tlc_jar()?;
    let oracle_started = Instant::now();
    let oracle = run_oracle_child_process(family, size)?;
    let oracle_parent_wall = oracle_started.elapsed().as_secs_f64();
    let oracle_action_edges = oracle
        .edges
        .checked_sub(oracle.states)
        .ok_or_else(|| "oracle retained fewer edges than the explicit no-op count".to_owned())?;
    let oracle_matches = oracle.states == expected_states
        && oracle_action_edges == expected_edges
        && oracle.depth == expected_depth
        && oracle.level_profile == level_profile(&levels);
    let stateright_started = Instant::now();
    let stateright = run_stateright_child_process(family, size)?;
    let stateright_parent_wall = stateright_started.elapsed().as_secs_f64();
    let stateright_matches = stateright.states == oracle.states
        && stateright.generated.checked_sub(1) == Some(oracle.edges)
        && stateright.depth == oracle.depth;
    let tlc_start = Instant::now();
    let tlc = run_tlc(family, size, &jar, TlcTier::Ordinary)?;
    let tlc_wall = tlc_start.elapsed().as_secs_f64();
    let c1_start = Instant::now();
    let c1 = run_tlc(family, size, &jar, TlcTier::C1)?;
    let c1_wall = c1_start.elapsed().as_secs_f64();
    let tlc_matches = [&tlc, &c1].iter().all(|result| {
        result.states == oracle.states
            && result.edges == oracle_action_edges
            && result.depth == Some(oracle.depth + 1)
    });
    let qsl_start = Instant::now();
    let qsl_result = run_qsl_graph_child(family, size, Variant::Split);
    let qsl_wall = qsl_start.elapsed().as_secs_f64();
    let (qsl, qsl_matches, qsl_bounded_stop) = match qsl_result {
        Ok(value) => {
            let exact = value.states == oracle.states
                && value.edges == oracle.edges
                && value.no_op_edges == oracle.states
                && value.depth == Some(oracle.depth)
                && value.levels == oracle.level_profile
                && value.projection == oracle.projection_profile;
            (measurement(&value, qsl_wall), Some(exact), false)
        }
        Err(reason) => {
            let stop = reason.starts_with("wall-time stop:")
                || reason.starts_with("typed QSL resource stop:");
            let status = if stop {
                "bounded_stop"
            } else {
                "failure_or_unproven_process_termination"
            };
            (
                json!({"status": status, "reason": reason, "parent_wall_s": qsl_wall,
                    "wall_limit_s": GRAPH_WALL_LIMIT_SECS, "workers": 1}),
                None,
                stop,
            )
        }
    };
    let independent_graph_agreement = oracle_matches && stateright_matches && tlc_matches;
    let (disposition, accepted) = ticket_disposition(
        n,
        acceptance_count == expected_states,
        independent_graph_agreement,
        qsl_matches,
        qsl_bounded_stop,
    );
    println!(
        "{}",
        json!({
            "kind": "qsl-1907-large-commit-graph",
            "n": n,
            "ticket_expected_states": acceptance_count,
            "polynomial_states": expected_states,
            "ticket_count_matches_polynomial": acceptance_count == expected_states,
            "independent_graph_agreement": independent_graph_agreement,
            "ticket_acceptance_satisfied": accepted,
            "ticket_disposition": disposition,
            "expected_action_edges": expected_edges,
            "expected_depth": expected_depth,
            "depth_convention": "TLC reports initial depth 1; QSL and both byte-vector controls report initial depth 0",
            "expected_levels": levels,
            "parent_wall_scope": "Rust monotonic clock from arm invocation through parsed result, excluding shared jar acquisition",
            "qsl": qsl,
            "qsl_matches_oracle": qsl_matches,
            "oracle": {"states": oracle.states, "action_edges": oracle_action_edges,
                "no_op_edges": oracle.states, "depth": oracle.depth, "level_profile": oracle.level_profile,
                "projection_profile": oracle.projection_profile, "wall_s": oracle.elapsed_secs,
                "parent_wall_s": oracle_parent_wall,
                "states_per_parent_wall_s": oracle.states as f64 / oracle_parent_wall,
                "states_per_s": oracle.states as f64 / oracle.elapsed_secs,
                "peak_rss_kib": oracle.peak_rss_kib, "workers": 1, "matches_analytic": oracle_matches},
            "stateright": {"states": stateright.states,
                "generated_including_initial_and_no_ops": stateright.generated, "depth": stateright.depth,
                "wall_s": stateright.elapsed_secs, "states_per_s": stateright.states as f64 / stateright.elapsed_secs,
                "parent_wall_s": stateright_parent_wall,
                "states_per_parent_wall_s": stateright.states as f64 / stateright_parent_wall,
                "peak_rss_kib": stateright.peak_rss_kib, "workers": 1, "matches_oracle": stateright_matches},
            "tlc_ordinary": measurement(&tlc, tlc_wall),
            "tlc_c1": measurement(&c1, c1_wall),
            "tlc_jvm_version": tlc_jvm_version()?,
            "tlc_ordinary_options": tlc_options(TlcTier::Ordinary),
            "tlc_c1_options": tlc_options(TlcTier::C1),
            "tlc_matches_oracle": tlc_matches,
        })
    );
    Ok(accepted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle_measurement;

    #[test]
    fn a_complete_wrong_count_does_not_pass_the_bounded_stop_alternative() {
        assert_eq!(
            ticket_disposition(11, false, true, Some(true), false),
            ("unmet_ticket_state_count", false)
        );
        assert_eq!(
            ticket_disposition(11, true, true, None, true),
            ("accepted_documented_bounded_stop", true)
        );
        assert!(!ticket_disposition(11, false, true, None, false).1);
        assert_eq!(
            ticket_disposition(13, true, true, None, true),
            ("unmet_qsl_completion", false),
            "n=13 is a required complete case; its bounded stop is never accepted"
        );
        assert_eq!(
            ticket_disposition(13, true, true, Some(true), false),
            ("accepted_matching_graph", true)
        );
        assert_eq!(expected_levels(11).values().sum::<u64>(), 181_244);
        assert_eq!(expected_levels(13).values().sum::<u64>(), 1_610_708);
        assert_eq!(ticket_expected_states(11), Some(181_244));
        assert_eq!(ticket_expected_states(13), Some(1_610_708));
    }

    #[test]
    fn commit_analytic_profile_matches_small_independent_traversals() {
        for size in [3, 5, 7] {
            let oracle = oracle_measurement(Family::TwoPhaseCommit, size);
            let n = size as u32;
            assert_eq!(oracle.level_profile, level_profile(&expected_levels(n)));
            assert_eq!(oracle.edges - oracle.states, expected_action_edges(n));
        }
        assert_eq!(expected_levels(11).values().sum::<u64>(), 181_244);
        assert_eq!(expected_levels(13).values().sum::<u64>(), 1_610_708);
        assert_eq!(expected_action_edges(13), 13_932_156);
        assert_eq!(
            expected_levels(13)
                .last_key_value()
                .map(|(depth, _)| *depth),
            Some(28)
        );
    }
}
