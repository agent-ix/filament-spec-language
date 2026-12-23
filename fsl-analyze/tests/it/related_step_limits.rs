// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::analyze_cli_support::{label, Fr290, Run};
use filament_exact::{Cancel, CancelCause};
use fsl_command::command;
use fsl_engine_protocol::protocol_analysis::finite_replay::cancellation_probe::{
    observe,
    Event::{self, CandidateCancelled, Diagnosing, Enumerating, Matching},
};
use ix_trace_rs::trace;
use serde_json::json;

#[path = "../../../fsl-command/tests/support/related_fixture.rs"]
mod fixture;

#[test]
#[trace("FR-941-AC-16")]
fn diagnostic_cancellation_preserves_first_stop_and_candidate_order() {
    let (dir, _, guarded) = fixture::prepare(false, &mut Fr290);
    std::fs::write(dir.path().join("order.native"), guarded).unwrap();
    let (_handoff, package) = fixture::compile(dir.path());
    for path in [dir.path().join("positive.json"), package] {
        let run = |target| {
            let cancel = Cancel::new();
            let (result, events) = observe(target, &cancel, CancelCause::Requested, || {
                command::analyze(&path, &mut Fr290, &cancel)
            });
            (Run::from_analyze_result(result), events, cancel.cause())
        };
        let (control, events, cause) = run(CandidateCancelled);
        assert_eq!(cause, None);
        assert_eq!(control.exit, 20, "{}", control.document());
        assert_eq!(
            control.item(0)["record"]["diagnostic"]["detail"]["relationship"],
            "Owns"
        );

        let enumerate_index = events
            .iter()
            .position(|event| *event == Enumerating)
            .unwrap();
        let mut expected = events[..=enumerate_index].to_vec();
        expected.push(Event::CandidateCancelled);
        let (cancelled, observed, cause) = run(Enumerating);
        assert_eq!(observed, expected, "{}", cancelled.document());
        assert_eq!(cause, Some(CancelCause::Requested));
        assert_eq!(cancelled.exit, 22, "{}", cancelled.document());
        let item = cancelled.item(0);
        assert_eq!(label(&item), "incomplete", "{item}");
        assert_eq!(
            item["record"]["cause"],
            json!({"kind":"cancelled","source":"requested"}),
            "{item}"
        );

        let boundaries = events
            .iter()
            .copied()
            .filter(|event| matches!(event, Diagnosing | Matching))
            .collect::<Vec<_>>();
        assert_eq!(boundaries, [Diagnosing, Matching], "{events:?}");
        for target in boundaries {
            let index = events.iter().position(|event| *event == target).unwrap();
            let (stopped, observed, cause) = run(target);
            assert_eq!(observed, events[..=index], "{}", stopped.document());
            assert_eq!(cause, Some(CancelCause::Requested));
            assert_eq!(stopped.exit, 22, "{}", stopped.document());
            let item = stopped.item(0);
            assert_eq!(label(&item), "incomplete", "{item}");
            assert_eq!(
                item["record"]["cause"],
                json!({"kind":"cancelled","source":"requested"}),
                "{item}"
            );
        }
    }
}
