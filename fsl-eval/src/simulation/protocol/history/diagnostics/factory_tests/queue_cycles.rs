// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual queue changes on both checked routes, with no delivery reads.

use super::driver::probe::{observe, Event};
use super::{complete, produce_with_candidate_limit, with_finite_systems, CALIBRATION_CEILING};
use ix_trace_rs::trace;

const SEND: &str = "send S1 via ch as (s1: Boolean) { not s1 };";

fn check(delivery: &str, extra: &str, steps: &str, finish: bool, verify: impl Fn(&[Event])) {
    // Tried gives the native history an endpoint. Its result is independent
    // of the following sends and every queue-only transition.
    let text = format!(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {{
  role Reader on M::ConfigVersion;
  channel ch from Reader to Reader carries Boolean ordering fifo by (m: Boolean)
    {{ true }} delivery {delivery} capacity 2 overflow block;
  {extra}
  run sequence Main {{
    attempt Tried by Reader on M::ConfigVersion::attemptUpdate contracts []
      as (attempted: Boolean) {{ true }};
    {steps}
  }}
  finish End as (finished: Boolean) {{ {finish} }};
}}
"#
    );
    with_finite_systems(&text, |source, bare| {
        for system in [source, bare] {
            let system = system.with_cycle_keys(Default::default());
            let ((result, _), events) = observe(|| {
                produce_with_candidate_limit(
                    system,
                    CALIBRATION_CEILING,
                    CALIBRATION_CEILING,
                    false,
                    super::CALIBRATION_CANDIDATE_LIMIT,
                )
            });
            complete(result);
            // Each OVER invocation has its own visit indices.
            assert!(events.contains(&Event::Visit { visit: 0 }));
            for run in events.split(|e| *e == Event::Visit { visit: 0 }).skip(1) {
                verify(run);
            }
        }
    });
}

#[trace("FR-226-AC-11")]
#[test]
fn duplicate_then_loss_closes_a_cycle_while_finish_is_enabled() {
    check("unknown", "", SEND, true, |events| {
        assert!(
            events.iter().any(|event| {
                let Event::Probe {
                    source,
                    target: Some(target),
                    cycle: true,
                    terminal: false,
                } = *event
                else {
                    return false;
                };
                source != target
                    && events.contains(&Event::Queue {
                        visit: target,
                        duplicate: true,
                    })
                    && events.contains(&Event::Queue {
                        visit: source,
                        duplicate: false,
                    })
                    && events.contains(&Event::Ordinary { visit: source })
                    && events.contains(&Event::Projected {
                        visit: target,
                        debt: None,
                    })
            }),
            "{events:?}"
        );
    });
}

#[trace("FR-226-AC-11")]
#[test]
fn losing_distinct_messages_in_either_order_joins_the_pending_empty_queue() {
    let steps = format!("{SEND} send S2 via ch as (s2: Boolean) {{ not s2 }};");
    check("at-most-once", "", &steps, true, |events| {
        assert!(!events
            .iter()
            .any(|e| matches!(e, Event::Probe { cycle: true, .. })));
        assert!(
            events.iter().enumerate().any(|(end, event)| {
                let Event::Probe {
                    source,
                    target: Some(target),
                    cycle: false,
                    terminal: false,
                } = *event
                else {
                    return false;
                };
                let Some(start) = events[..end]
                    .iter()
                    .position(|e| *e == Event::Pending { source })
                else {
                    return false;
                };
                events[start..end].contains(&Event::Visit { visit: target })
                    && events.contains(&Event::Ordinary { visit: target })
                    && !events.contains(&Event::Projected {
                        visit: target,
                        debt: None,
                    })
            }),
            "{events:?}"
        );
    });
}

#[trace("FR-226-AC-11", "FR-226-AC-16")]
#[test]
fn concrete_labels_prevent_a_fifo_hit_from_certifying_recurrence() {
    // The unused unordered channel makes global identity concrete. The
    // populated FIFO alone still compares by rank in the local queue table.
    let extra = "channel other from Reader to Reader carries Boolean ordering unordered
                 delivery unknown capacity 2 overflow block;";
    check("unknown", extra, SEND, false, |events| {
        assert!(!events.iter().any(|e| matches!(
            e,
            Event::Probe {
                target: Some(_),
                ..
            }
        )));
        assert!(
            events.iter().any(|event| {
                let Event::Probe {
                    source,
                    target: None,
                    cycle: false,
                    terminal: true,
                } = *event
                else {
                    return false;
                };
                events.contains(&Event::Projected {
                    visit: source,
                    debt: None,
                })
            }),
            "{events:?}"
        );
    });
}

#[trace("FR-226-AC-11", "FR-226-AC-16")]
#[test]
fn queue_probes_leave_the_rejected_sender_continuation_available() {
    let steps = format!(
        "send Empty via ch as (empty: Boolean) {{ false }}; {SEND}
                         receive Read via ch of Empty as (payload: Boolean) {{ true }};"
    );
    check("unknown", "", &steps, true, |events| {
        assert!(
            events.iter().any(|event| {
                let Event::Probe {
                    source,
                    cycle: true,
                    terminal: false,
                    ..
                } = *event
                else {
                    return false;
                };
                events.contains(&Event::Blocked { visit: source })
            }),
            "{events:?}"
        );
    });
}
