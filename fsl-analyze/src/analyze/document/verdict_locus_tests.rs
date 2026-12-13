// SPDX-License-Identifier: AGPL-3.0-or-later
use ix_trace_rs::trace;
use serde_json::json;

/// An undefined witness's `where` takes the claim locus, as the
/// rejection cause does; any other witness value is left as written.
#[trace("FSpec-TC-359", "FSpec-FR-408-AC-11")]
#[test]
fn an_undefined_witness_value_takes_the_claim_locus() {
    let locus = json!({"unit": "claim"});
    let at = json!({"test": 0, "trace_index": "3"});
    let mut verdict = json!({
        "decision": {"type": "rejected"},
        "witnesses": [
            {"value": {"type": "undefined-evaluation", "where": at}},
            {"value": {"type": "event", "value": false}},
        ],
    });

    super::name_rejection_locus(&mut verdict, &locus);

    assert_eq!(
        verdict["witnesses"],
        json!([
            {"value": {"type": "undefined-evaluation",
                "where": {"test": 0, "trace_index": "3", "locus": {"unit": "claim"}}}},
            {"value": {"type": "event", "value": false}},
        ])
    );
}
