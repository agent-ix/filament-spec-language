// SPDX-License-Identifier: AGPL-3.0-or-later
use ix_trace_rs::trace;
use serde_json::json;

/// FR-621 "Item notes": an item holding notes from both sources writes
/// every one, ascending by `code` in byte order, then each
/// `witness-omitted` by `test` as a number.
#[trace("TC-3136", "FR-621-AC-15")]
#[test]
fn an_item_keeps_every_note_in_code_order() {
    let omitted = |test: &str| {
        json!({"code": "witness-omitted",
                "details": {"test": test, "trace": "3", "at": "/value"}})
    };
    let disagreement = json!({"code": "smt-cross-check-disagreement",
            "details": {"tool": "z3", "primary": "proved", "cross_check": "refuted"}});
    let written = json!({"request_index": 0, "category": "success",
            "result": "measured", "notes": [omitted("9"), omitted("10")]});

    let item = super::item_document(
        written,
        super::ItemMembers {
            recording_payload: None,
            accounting: fsl_replay::outcome::accounting::ItemAccounting::new(
                fsl_foundation::RequestIndex::new(0),
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            )
            .expect("safe request index"),
            claim_name: None,
            request: None,
            identity: None,
            target: None,
            detail: None,
            scoped: false,
            axes: fsl_replay::OutcomeAxes::of_record(&fsl_replay::TerminalValue::Failed, false),
            producer: None,
            disposed: false,
            smt_cross_check_disagreement: Some(disagreement.clone()),
            diagnostic_item_level: false,
        },
        None,
    )
    .expect("complete item");

    assert_eq!(
        item["notes"],
        json!([disagreement, omitted("9"), omitted("10")]),
        "{item}"
    );
    assert!(item["record"].get("notes").is_none(), "{item}");
}
