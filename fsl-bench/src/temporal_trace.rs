// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded lasso and timestamped sample mutations through the real clause-run
//! route (FR-329, FR-327, FR-501). The fixed record model and formulas are
//! checked by `run_clause`; no mock evaluator supplies the fuzz oracle.

use fsl_eval::temporal::evidence::TraceBinding;
use std::collections::BTreeMap;

use filament_exact::ValueLimits;
use fsl_foundation::progress::{ProgressAssertion, ProgressClosure, ProgressCompleteness};
use fsl_package::ClockConfiguration;
use fsl_replay::spine::{
    self, ClauseDisposition, ClauseRunRequest, ClauseRunSource, RequestClocks,
    TimestampedObservation,
};
use fsl_replay::{DocumentRef, SourceIdentity};
use fsl_replay_clause::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::{ClauseRunSelection, TimestampedWindow, TraceInput};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

const MAX_POSITIONS: usize = 16;
const STAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";
const UNIT: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile i = "filament.temporal.infinite-trace/v1";
profile e = "filament.temporal.event-position.false-extension/v1";
profile w = "filament.temporal.timestamped-event.finite-window/v1";
record Reading { level: Int[0, 9]; }
temporal Reaches using i over (r: Reading) clock "steps" on origin { always eventually holds(r.level = 2) }
temporal Bounded using e over (r: Reading) clock "steps" on origin { eventually[0,2] holds(r.level = 2) }
temporal Window using w over (r: Reading) clock "plant-ms" on origin { eventually[0,5] holds(r.level > 0) }
temporal Monitor using w over (r: Reading) clock "plant-ms" on each (q: Reading) { always[0,2] holds(r.level > 0) }
"#;

fn sample(level: u8) -> DocumentRef {
    spine::sample_position(&format!("{{\"level\":{{\"integer\":\"{level}\"}}}}"))
}

// The current wire carries prefix/repeat, not an index. A split at or beyond
// the end leaves no repeating position and exercises its typed empty-loop refusal.
fn lasso(levels: &[u8], loop_start: usize) -> TraceInput {
    let split = loop_start.min(levels.len());
    TraceInput::Lasso {
        prefix: levels[..split].iter().copied().map(sample).collect(),
        repeat: levels[split..].iter().copied().map(sample).collect(),
    }
}

fn timestamped(stamped: &[(u64, u8)], closed: bool) -> TraceInput {
    TraceInput::Timestamped {
        observations: stamped
            .iter()
            .map(|(stamp, level)| TimestampedObservation {
                document: sample(*level),
                stamp: *stamp,
                order_key: None,
            })
            .collect(),
        progress: ProgressAssertion {
            watermark: 32,
            completeness: ProgressCompleteness::Complete { through: 32 },
            scope: if closed {
                ProgressClosure::Closed
            } else {
                ProgressClosure::Open
            },
            execution: ProgressClosure::Open,
        },
        window: Box::new(TimestampedWindow {
            binding: Some(TraceBinding {
                profile: STAMPED.into(),
                clock_name: "plant-ms".into(),
                parameters: ClockConfiguration::TimestampedEvent {
                    timestamp_unit: "ms".into(),
                },
            }),
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: Default::default(),
        }),
    }
}

fn evaluate(name: &str, trace: TraceInput, value_occurrences: u64) -> ClauseRunReport {
    let clocks = RequestClocks::new(BTreeMap::from([
        (
            "steps".to_owned(),
            ClockConfiguration::EventPosition {
                sequence_authority: "events".into(),
            },
        ),
        (
            "plant-ms".to_owned(),
            ClockConfiguration::TimestampedEvent {
                timestamp_unit: "ms".into(),
            },
        ),
    ]))
    .expect("fixed clock selections");
    let report = spine::run_clause(ClauseRunRequest {
        source: ClauseRunSource::Program {
            identity: SourceIdentity::new("agent-ix", "fsl-bench-temporal"),
            path: "temporal-trace.native".to_owned(),
            bytes: UNIT.as_bytes().to_vec(),
        },
        package_name: "temporal-trace".to_owned(),
        packages: Default::default(),
        dependencies: Default::default(),
        snapshots: Default::default(),
        invocations: Default::default(),
        selection: ClauseRunSelection::SampledTemporal {
            name: name.to_owned(),
            trace,
            ledger: None,
        },
        limits: Default::default(),
        observation_limits: Default::default(),
        accounting: ValueLimits {
            value_occurrences,
            ..crate::world::AMPLE
        },
        cancel: filament_exact::Cancel::new(),
        clocks,
    })
    .expect("the fixed nonempty source forms a request");
    assert_ne!(
        report.disposition.exit_code(),
        30,
        "{:?}",
        report.disposition
    );
    assert!(
        matches!(
            report.disposition,
            ClauseDisposition::Temporal(_)
                | ClauseDisposition::TemporalRefusal(_)
                | ClauseDisposition::TraceRefused(_)
                | ClauseDisposition::ProgressContradiction(_)
                | ClauseDisposition::Admit(AdmissionFailure::Refused(_))
        ),
        "the fixed model must reach temporal evaluation: {:?}",
        report.disposition
    );
    report
}

/// Run the public timestamped clause path used to qualify temporal ordering.
/// This phase is measured separately from end-to-end observed replay, whose
/// envelope currently retains document order but not timestamp stamps.
#[implements("NFR-160-AC-1")]
pub fn overlap_timestamped_clause_phase() -> ClauseRunReport {
    evaluate(
        "Window",
        timestamped(&[(5, 0), (0, 0), (2, 1)], true),
        2_500,
    )
}

/// Generate at most sixteen positions from at most 34 bytes, mutating valid
/// lasso and timestamped seeds. Covers empty loops, splits past the end,
/// bounded-profile lasso refusals, finite traces, repeated and unordered stamps,
/// open monitor scopes and reached value bounds.
///
/// # Panics
/// Panics if the real route returns internal failure, fails to reach temporal
/// evaluation, or changes its disposition when timestamp listings are sorted.
pub fn fuzz(data: &[u8]) {
    let byte = |index| data.get(index).copied().unwrap_or(0);
    let selector = byte(0);
    let count = data
        .get(1)
        .map_or(3, |count| usize::from(*count) % (MAX_POSITIONS + 1));
    let seed = [0, 1, 2];
    let levels: Vec<u8> = (0..count)
        .map(|index| {
            data.get(2 + index)
                .copied()
                .unwrap_or(seed[index % seed.len()])
                % 10
        })
        .collect();
    let budget = if selector & 16 == 0 {
        100_000
    } else {
        u64::from(byte(2))
    };
    match selector % 5 {
        0 | 1 => {
            let split = usize::from(byte(3)) % (MAX_POSITIONS + 2);
            let name = if selector % 5 == 0 {
                "Reaches"
            } else {
                "Bounded"
            };
            evaluate(name, lasso(&levels, split), budget);
        }
        2 => {
            evaluate(
                "Bounded",
                TraceInput::Finite(levels.iter().copied().map(sample).collect()),
                budget,
            );
        }
        3 | 4 => {
            let mut stamped: Vec<(u64, u8)> = levels
                .iter()
                .enumerate()
                .map(|(index, level)| {
                    (
                        data.get(18 + index)
                            .map_or([0, 2, 5][index % 3], |stamp| u64::from(*stamp % 33)),
                        *level,
                    )
                })
                .collect();
            let name = if selector % 5 == 3 {
                "Window"
            } else {
                "Monitor"
            };
            let closed = selector & 8 == 0;
            let listed = evaluate(name, timestamped(&stamped, closed), budget);
            stamped.sort_by_key(|(stamp, _)| *stamp);
            let sorted = evaluate(name, timestamped(&stamped, closed), budget);
            assert_eq!(
                listed.disposition.exit_code(),
                sorted.disposition.exit_code()
            );
            assert_eq!(
                format!("{:?}", listed.disposition),
                format!("{:?}", sorted.disposition)
            );
        }
        _ => unreachable!("selector modulo five"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::implements;

    #[test]
    #[implements("NFR-160-AC-1")]
    fn overlap_timestamped_clause_phase_runs_the_public_temporal_route() {
        let report = overlap_timestamped_clause_phase();
        assert_eq!(report.disposition.exit_code(), 0, "{report:?}");
    }
    use fsl_replay::spine::{ClauseRunStage, TemporalVerdict};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-329-AC-1")]
    fn a_valid_lasso_is_evaluated() {
        let report = evaluate("Reaches", lasso(&[0, 1, 2], 0), 100_000);
        assert!(
            matches!(
                report.disposition,
                ClauseDisposition::Temporal(TemporalVerdict::Holds)
            ),
            "{:?}",
            report.disposition
        );
        let report = evaluate("Reaches", lasso(&[0, 1], 0), 100_000);
        assert!(
            matches!(
                report.disposition,
                ClauseDisposition::Temporal(TemporalVerdict::Violated { at: 0 })
            ),
            "{:?}",
            report.disposition
        );
    }

    // The legacy ticket's loop_start is represented by a prefix/repeat split.
    #[test]
    #[trace("FR-329-AC-3", "FR-645-AC-5")]
    fn a_lasso_with_loop_start_past_the_end_is_refused_typed() {
        for split in [3, 4] {
            let report = evaluate("Reaches", lasso(&[0, 1, 2], split), 100_000);
            assert_eq!(report.disposition.exit_code(), 20);
            assert_eq!(report.disposition.truth(), None);
            let ClauseDisposition::TraceRefused(refusal) = &report.disposition else {
                panic!(
                    "expected typed empty-loop refusal: {:?}",
                    report.disposition
                );
            };
            assert_eq!(refusal.reason, "empty-lasso-loop");
            assert_eq!(refusal.stage, ClauseRunStage::Evaluate);
        }
    }

    #[test]
    #[trace("FR-501-AC-18")]
    fn unordered_timestamps_preserve_the_window_verdict() {
        for stamps in [[(0, 0), (2, 1), (5, 0)], [(5, 0), (0, 0), (2, 1)]] {
            let report = evaluate("Window", timestamped(&stamps, true), 100_000);
            assert!(
                matches!(
                    report.disposition,
                    ClauseDisposition::Temporal(TemporalVerdict::Holds)
                ),
                "{:?}",
                report.disposition
            );
        }
    }

    #[test]
    #[trace("FR-327-AC-1", "FR-329-AC-9", "FR-645-AC-3")]
    fn finite_and_bounded_lasso_routes_are_distinct() {
        let report = evaluate(
            "Bounded",
            TraceInput::Finite([0, 1, 2].into_iter().map(sample).collect()),
            100_000,
        );
        assert!(
            matches!(
                report.disposition,
                ClauseDisposition::Temporal(TemporalVerdict::Holds)
            ),
            "{:?}",
            report.disposition
        );
        let report = evaluate("Bounded", lasso(&[0, 1, 2], 0), 100_000);
        let ClauseDisposition::TraceRefused(refusal) = &report.disposition else {
            panic!("expected profile mismatch: {:?}", report.disposition);
        };
        assert_eq!(refusal.reason, "trace-kind-mismatch");
        assert_eq!(refusal.stage, ClauseRunStage::Admit);
    }
}
