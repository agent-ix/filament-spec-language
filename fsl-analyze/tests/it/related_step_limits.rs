// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::analyze_cli_support::{label, Fr290, Run};
use filament_exact::{Cancel, CancelCause};
use fsl_command::command::{self, CommandLimits, RunLimits};
use fsl_engine_protocol::protocol_analysis::finite_replay::cancellation_probe::{
    observe,
    Event::{CandidateCancelled, Diagnosing, DiagnosticDenied, Enumerating, Matching},
};
use fsl_foundation::{AccountingSetting, SettingName};
use ix_trace_rs::trace;
use serde_json::json;

#[path = "../../../fsl-command/tests/support/related_fixture.rs"]
mod fixture;

#[test]
#[trace("FR-941-AC-16")]
fn diagnostic_charges_preserve_the_first_stop() {
    let (dir, _, guarded) = fixture::prepare(false, &Fr290);
    std::fs::write(dir.path().join("order.native"), guarded).unwrap();
    let (_handoff, package) = fixture::compile(dir.path());
    for path in [dir.path().join("positive.json"), package] {
        let run = |target, bound: Option<u64>| {
            let mut limits = CommandLimits::analyze();
            if let Some(bound) = bound {
                limits
                    .set(SettingName::Accounting(AccountingSetting::WorkUnits), bound)
                    .unwrap();
            }
            let cancel = Cancel::new();
            let (result, events) = observe(target, &cancel, CancelCause::Requested, || {
                command::analyze_with_limits(&path, RunLimits::default(), &limits, &Fr290, &cancel)
            });
            (Run::from_analyze_result(result), events, cancel.cause())
        };
        let (control, events, cause) = run(Diagnosing(u64::MAX), None);
        assert_eq!(cause, None);
        assert_eq!(control.exit, 20, "{}", control.document());
        assert_eq!(
            control.item(0)["record"]["diagnostic"]["detail"]["relationship"],
            "Owns"
        );
        // Arm cancellation only after the begin charge. The payload walk
        // itself must observe it before the observer can match a candidate.
        let index = events
            .iter()
            .position(|event| *event == Enumerating)
            .unwrap();
        let mut expected = events[..=index].to_vec();
        expected.push(CandidateCancelled);
        for (cause, source) in [
            (CancelCause::Deadline, "deadline"),
            (CancelCause::Requested, "requested"),
        ] {
            let cancel = Cancel::new();
            let (result, observed) = observe(Enumerating, &cancel, cause, || {
                command::analyze(&path, &Fr290, &cancel)
            });
            let result = Run::from_analyze_result(result);
            assert_eq!(observed, expected, "{}", result.document());
            assert_eq!(cancel.cause(), Some(cause));
            assert_eq!(result.exit, 22, "{}", result.document());
            let item = result.item(0);
            assert_eq!(label(&item), "incomplete", "{item}");
            assert_eq!(
                item["record"]["cause"],
                json!({"kind":"cancelled","source":source}),
                "{item}"
            );
        }
        let boundaries = events
            .iter()
            .filter_map(|event| match *event {
                Diagnosing(used) | Matching(used) => Some((*event, used)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(
            matches!(
                boundaries.as_slice(),
                [(Diagnosing(_), _), (Matching(_), _)]
            ),
            "{events:?}"
        );
        for (before, used) in boundaries {
            let index = events.iter().position(|event| *event == before).unwrap();
            // Leave the one-unit debit unfunded. Request cancellation only
            // after that debit has failed, before the next possible poll.
            let denied = DiagnosticDenied(used);
            let (late, observed, cause) = run(denied, Some(used));
            let mut prefix = events[..=index].to_vec();
            prefix.push(denied);
            assert_eq!(observed, prefix, "{}", late.document());
            assert_eq!(cause, Some(CancelCause::Requested));
            assert_eq!(late.exit, 22, "{}", late.document());
            let item = late.item(0);
            assert_eq!(label(&item), "incomplete", "{item}");
            assert_eq!(
                item["record"]["cause"],
                json!({
                    "kind":"limit-reached","limit":"work_units",
                    "setting":"accounting.work_units","value":used
                }),
                "{item}"
            );

            let (early, observed, cause) = run(before, None);
            assert_eq!(observed, &events[..=index], "{}", early.document());
            assert_eq!(cause, Some(CancelCause::Requested));
            assert_eq!(early.exit, 22, "{}", early.document());
            let item = early.item(0);
            assert_eq!(label(&item), "incomplete", "{item}");
            assert_eq!(
                item["record"]["cause"],
                json!({"kind":"cancelled","source":"requested"}),
                "{item}"
            );
        }
    }
}
