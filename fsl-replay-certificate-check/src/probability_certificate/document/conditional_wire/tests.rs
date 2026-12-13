// SPDX-License-Identifier: AGPL-3.0-or-later
use super::ProbabilityConditional;
use ix_trace_rs::trace;

#[trace("FR-920-AC-12")]
#[test]
fn shared_conditional_payload_preserves_raw_parts_and_rejects_mixed_or_null_members() {
    let bytes = br#"{"mode":"ratio","numerator":{"value" : 1},"denominator":{"value":2}}"#;
    let ProbabilityConditional::Ratio {
        numerator,
        denominator,
    } = serde_json::from_slice::<ProbabilityConditional>(bytes).expect("typed raw parts")
    else {
        panic!("ratio role");
    };
    assert_eq!(numerator.get(), r#"{"value" : 1}"#);
    assert_eq!(denominator.get(), r#"{"value":2}"#);
    for bytes in [
        br#"{"mode":"vacuous","post":null}"#.as_slice(),
        br#"{"mode":"ratio","numerator":{},"denominator":{},"post":{}}"#,
        br#"{"mode":"ratio","numerator":{}}"#,
        br#"{"mode":"optimum","post":{},"reset":{},"extra":true}"#,
    ] {
        assert!(serde_json::from_slice::<ProbabilityConditional>(bytes).is_err());
    }
}
