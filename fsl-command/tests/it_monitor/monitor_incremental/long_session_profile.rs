// SPDX-License-Identifier: AGPL-3.0-or-later
//! One independent process per scenario and length measures peak RSS.

use std::time::{Duration, Instant};

use super::*;

const EACH_TIMED: &str = r#"
temporal Each using t over (r: Reading) clock "plant" on each (x: Reading) {
    holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack)
}
"#;

#[test]
#[ignore = "release profile measurement; set FSL_MONITOR_SCENARIO, FSL_MONITOR_RECORDS, and FSL_MONITOR_PROFILE=1"]
#[trace("FR-643-AC-24")]
fn release_monitor_session_capacity_profile() {
    assert!(
        !cfg!(debug_assertions),
        "run the measurement in release mode"
    );
    let scenario = std::env::var("FSL_MONITOR_SCENARIO").unwrap();
    let length: u64 = std::env::var("FSL_MONITOR_RECORDS")
        .unwrap()
        .parse()
        .unwrap();
    let (expected, early_start, measured) = match length {
        4_000 => ([512, 2_048, length - 96], 1_000, 1_000),
        8_000 => ([1_024, 4_096, length - 96], 2_000, 2_000),
        16_000 => ([2_048, 8_192, length - 96], 4_000, 4_000),
        // A throughput probe crosses the default identity window without
        // committing the host to a full acceptance run.
        12_000 => ([4096, 6144, length - 4096], 4096, 2048),
        400_000 | 4_000_000 => ([8192, 65_536, length - 4096], 100_000, 100_000),
        _ => panic!("unsupported monitor measurement length {length}"),
    };
    let (source, names, kind, binding) = match scenario.as_str() {
        "finite" => (UNIT.to_owned(), &["Never"][..], MonitorTraceKind::Finite, None),
        "timed" => (
            format!("{}{EACH_TIMED}", timed::SOURCE),
            &["Ack", "Each"][..],
            MonitorTraceKind::Timed,
            None,
        ),
        "progressed" => (
            format!("{UNIT}\ntemporal LongEvent using e over (r: Reading) clock \"events\" on each (q: Reading) {{ holds(r.level < 2) }}"),
            &["LongEvent"][..],
            MonitorTraceKind::Progressed,
            Some(events_binding()),
        ),
        "timestamp-increasing-end" | "timestamp-increasing-128" => (
            format!("{UNIT}\ntemporal LongTime using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ holds(r.level < 2) }}"),
            &["LongTime"][..],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
        ),
        "timestamp-tied-end" | "timestamp-tied-128" => (
            format!("{UNIT}\ntemporal LongTime using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ holds(r.level < 2) }}"),
            &["LongTime"][..],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
        ),
        "progress-end" | "progress-128" => (
            format!("{UNIT}\ntemporal LongEvent using e over (r: Reading) clock \"events\" on each (q: Reading) {{ holds(r.level < 2) }}"),
            &["LongEvent"][..],
            MonitorTraceKind::Progressed,
            Some(events_binding()),
        ),
        _ => panic!("unknown monitor scenario {scenario}"),
    };
    let profile_enabled = std::env::var("FSL_MONITOR_PROFILE").as_deref() == Ok("1");
    assert!(
        profile_enabled,
        "set FSL_MONITOR_PROFILE=1 to run the capacity profile control"
    );
    if profile_enabled {
        fsl_replay_base::transactions::reset_capacity_profile();
        fsl_eval::temporal::test_support::reset_capacity_profile();
        fsl_analyze::monitor_session::reset_mark_prior_allocation_profile();
    } else {
        fsl_replay_base::transactions::disable_capacity_profile();
        fsl_eval::temporal::test_support::disable_capacity_profile();
        fsl_analyze::monitor_session::disable_mark_prior_allocation_profile();
    }
    let world = world_source(&source);
    let cancel = Cancel::new();
    let healthy = text(0);
    let violating = text(2);
    let timed_healthy = r#"{"req":{"boolean":false},"ack":{"boolean":false}}"#;
    let timed_request = r#"{"req":{"boolean":true},"ack":{"boolean":false}}"#;
    let mut actual: Vec<Vec<u64>> = (0..names.len()).map(|_| Vec::with_capacity(3)).collect();
    let mut session = world
        .open(names, kind, binding, DEFAULT_RETAINED_POSITIONS)
        .unwrap();
    let mut early = Duration::ZERO;
    let mut late = Duration::ZERO;
    let wall_start = Instant::now();
    let mut allocation_requests = 0_u64;
    let mut allocation_bytes = 0_u64;
    let mut transient_delta_peak_bytes = 0_u64;
    let mut net_residual_delta_peak_bytes = 0_u64;
    for position in 0..length {
        let violates = expected.contains(&position);
        let letters = if violates { &violating } else { &healthy };
        let observation = match kind {
            MonitorTraceKind::Timed => MonitorObservation {
                position: MonitorPosition::Sample(if violates {
                    timed_request
                } else {
                    timed_healthy
                }),
                stamp: Some(MonitorStamp::Exact(
                    fsl_package::number::ExactRational::new(
                        i64::try_from(position * 250).unwrap(),
                        1,
                    )
                    .unwrap(),
                )),
                order_key: None,
                missing: &[],
            },
            MonitorTraceKind::Timestamped if scenario.starts_with("timestamp-tied-") => {
                let mut tied = stamped(letters, position / 2);
                tied.order_key = Some(spine::TimestampedOrderKey {
                    authority: "measurement".into(),
                    key: i64::try_from(position).expect("bounded fixture position fits i64"),
                });
                tied
            }
            MonitorTraceKind::Timestamped => stamped(letters, position),
            _ => sample(letters),
        };
        let should_assert = match scenario.as_str() {
            "progressed" => true,
            "timestamp-increasing-128" | "timestamp-tied-128" => {
                (position + 1) % 128 == 0 || position + 1 == length
            }
            "progress-128" => (position + 1) % 128 == 0 || position + 1 == length,
            _ => false,
        };
        let progress_through = if scenario.starts_with("timestamp-tied-") {
            position / 2
        } else {
            position
        };
        let start = Instant::now();
        let operation = || {
            let first = session.step(observation, &cancel).unwrap();
            let asserted = should_assert.then(|| {
                session
                    .assert_progress(progress(progress_through), &cancel)
                    .unwrap()
            });
            for step in std::iter::once(first).chain(asserted) {
                for (name, status) in step.statuses {
                    let category = status.record().category.exit_code();
                    assert_ne!(category, 22, "{scenario} at {position}");
                    if category == 10 && step.changed.contains(&name) {
                        let clause = names.iter().position(|name_at| *name_at == name).unwrap();
                        actual[clause].push(
                            status
                                .settlement()
                                .unwrap()
                                .reading
                                .as_ref()
                                .unwrap()
                                .position
                                .unwrap(),
                        );
                    }
                }
            }
        };
        if profile_enabled {
            operation();
        } else {
            let allocation = allocation_counter::measure(operation);
            record_allocation_marks(
                allocation,
                &mut allocation_requests,
                &mut allocation_bytes,
                &mut transient_delta_peak_bytes,
                &mut net_residual_delta_peak_bytes,
            );
        }
        let elapsed = start.elapsed();
        if (early_start..early_start + measured).contains(&position) {
            early += elapsed;
        }
        if position >= length - measured {
            late += elapsed;
        }
    }
    if scenario == "progress-end"
        || scenario == "timestamp-increasing-end"
        || scenario == "timestamp-tied-end"
    {
        let started = Instant::now();
        let through = if scenario == "timestamp-tied-end" {
            (length - 1) / 2
        } else {
            length - 1
        };
        let mut operation = || {
            let step = session.assert_progress(progress(through), &cancel).unwrap();
            for (name, status) in step.statuses {
                let category = status.record().category.exit_code();
                assert_ne!(category, 22, "{scenario} at end");
                if category == 10 && step.changed.contains(&name) {
                    let clause = names.iter().position(|name_at| *name_at == name).unwrap();
                    actual[clause].push(
                        status
                            .settlement()
                            .unwrap()
                            .reading
                            .as_ref()
                            .unwrap()
                            .position
                            .unwrap(),
                    );
                }
            }
        };
        if profile_enabled {
            operation();
        } else {
            let allocation = allocation_counter::measure(operation);
            record_allocation_marks(
                allocation,
                &mut allocation_requests,
                &mut allocation_bytes,
                &mut transient_delta_peak_bytes,
                &mut net_residual_delta_peak_bytes,
            );
        }
        late += started.elapsed();
    }
    let mut outcome = None;
    let finish = || {
        outcome = Some(session.finish(&cancel).unwrap());
    };
    if profile_enabled {
        finish();
    } else {
        let allocation = allocation_counter::measure(finish);
        record_allocation_marks(
            allocation,
            &mut allocation_requests,
            &mut allocation_bytes,
            &mut transient_delta_peak_bytes,
            &mut net_residual_delta_peak_bytes,
        );
    }
    let outcome = outcome.expect("session finishes");
    let journal_profile = fsl_replay_base::transactions::capacity_profile();
    let tape_profile = fsl_eval::temporal::test_support::capacity_profile();
    let mark_profile = fsl_analyze::monitor_session::mark_prior_allocation_profile();
    if profile_enabled {
        assert_eq!(
            journal_profile.current_residual_mark_capacity_bytes, 0,
            "all owned vector journal capacity is released when each call commits"
        );
        assert_eq!(
            tape_profile.current_residual_mark_capacity_bytes, 0,
            "all owned tape journal capacity is released when each call commits"
        );
    }
    if profile_enabled && scenario.starts_with("timestamp-") {
        assert!(
            journal_profile.residual_mark_capacity_bytes > 0,
            "timestamped calls reserve owned vector journal capacity"
        );
        assert!(
            journal_profile.scratch_capacity_bytes > 0,
            "timestamped calls reserve vector journal sort or projection scratch"
        );
    }
    assert!(outcome
        .records
        .iter()
        .all(|record| record.category.exit_code() == 10));
    for positions in &actual {
        assert_eq!(positions.as_slice(), expected);
    }
    println!(
        "scenario={scenario} records={length} profile_enabled={profile_enabled} scope=MonitorSession wall_ns={} early_mean_ns={} late_mean_ns={} allocation_requests={allocation_requests} allocation_bytes={allocation_bytes} allocator_transient_delta_peak_bytes={transient_delta_peak_bytes} allocator_net_residual_delta_peak_bytes={net_residual_delta_peak_bytes} vector_journal_residual_capacity_peak_bytes={} vector_journal_profiled_scratch_peak_bytes={} reference_undo_outer_capacity_peak_bytes={} reference_undo_payload_capacity_peak_bytes={} canonical_identity_cache_outer_capacity_peak_bytes={} canonical_identity_cache_payload_capacity_peak_bytes={} tape_journal_residual_capacity_peak_bytes={} tape_journal_profiled_scratch_peak_bytes={} mark_prior_peak_net_construction_bytes={} mark_prior_peak_construction_scope_bytes={} peak_rss_kib={:?} breaches={actual:?} terminal={:?}",
        wall_start.elapsed().as_nanos(),
        early.as_nanos() / u128::from(measured),
        late.as_nanos() / u128::from(measured),
        journal_profile.residual_mark_capacity_bytes,
        journal_profile.scratch_capacity_bytes,
        journal_profile.reference_undo_outer_capacity_peak_bytes,
        journal_profile.reference_undo_payload_capacity_peak_bytes,
        journal_profile.canonical_identity_cache_outer_capacity_peak_bytes,
        journal_profile.canonical_identity_cache_payload_capacity_peak_bytes,
        tape_profile.residual_mark_capacity_bytes,
        tape_profile.scratch_capacity_bytes,
        mark_profile.peak_mark_prior_net_construction_bytes,
        mark_profile.peak_construction_scope_bytes,
        peak_rss_kib(),
        outcome.records.iter().map(|record| record.category).collect::<Vec<_>>(),
    );
}

/// Record allocator-counter deltas around one call. These are process
/// allocation marks, not separate journal scratch or residual profiles.
fn record_allocation_marks(
    info: allocation_counter::AllocationInfo,
    requests: &mut u64,
    bytes: &mut u64,
    transient_delta_peak_bytes: &mut u64,
    net_residual_delta_peak_bytes: &mut u64,
) {
    *requests = requests.saturating_add(info.count_total);
    *bytes = bytes.saturating_add(info.bytes_total);
    let residual = u64::try_from(info.bytes_current.max(0)).unwrap_or(u64::MAX);
    *net_residual_delta_peak_bytes = (*net_residual_delta_peak_bytes).max(residual);
    *transient_delta_peak_bytes =
        (*transient_delta_peak_bytes).max(info.bytes_max.saturating_sub(residual));
}

fn peak_rss_kib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status.lines().find_map(|line| {
        let value = line.strip_prefix("VmHWM:")?.split_whitespace().next()?;
        value.parse().ok()
    })
}
