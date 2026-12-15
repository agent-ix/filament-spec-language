// SPDX-License-Identifier: AGPL-3.0-or-later
//! Supplied trace member checks before replay (FSpec FR-433).

use ix_trace_rs::trace;
use serde_json::json;

use super::{label, order_steps, replay_item, trace_document, StepKind};

#[trace("FR-941-AC-10")]
#[test]
fn nested_wire_defects_precede_a_stale_step() {
    let mut steps = order_steps(&[StepKind::Send, StepKind::Receive]);
    // A receive from the empty initial queue cannot replay. The reader
    // must still report a defect in the following send at position one.
    steps.reverse();
    for (name, parent, member, value, cause) in [
        (
            "missing-path",
            "/transition/message",
            "path",
            None,
            "missing-member",
        ),
        (
            "extra-thread",
            "/transition/thread",
            "extra",
            Some(json!(1)),
            "unknown-member",
        ),
        (
            "wrong-ordinal",
            "/transition/message",
            "ordinal",
            Some(json!(0)),
            "wrong-value-kind",
        ),
        (
            "missing-channel",
            "/send_record",
            "channel",
            None,
            "missing-member",
        ),
        (
            "extra-count",
            "/send_record",
            "other",
            Some(json!(2)),
            "unknown-member",
        ),
        (
            "wrong-payload",
            "/send_record",
            "payload",
            Some(json!(false)),
            "wrong-value-kind",
        ),
    ] {
        let mut changed = steps.clone();
        let object = changed[1]
            .pointer_mut(parent)
            .and_then(|value| value.as_object_mut())
            .expect("an emitted object");
        match value {
            Some(value) => {
                object.insert(member.to_owned(), value);
            }
            None => {
                object.remove(member).expect("an emitted member");
            }
        }
        let item = replay_item(name, &trace_document(name, &changed)).item(0);
        assert_eq!(label(&item), "declined", "{item}");
        assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
        let diagnostic = &item["record"]["diagnostic"];
        assert_eq!(diagnostic["cause"], cause, "{item}");
        assert_eq!(diagnostic["detail"]["position"], 1, "{item}");
        assert_eq!(
            diagnostic["detail"]["path"],
            format!("/prefix/1{parent}/{member}"),
            "{item}"
        );
    }
}
