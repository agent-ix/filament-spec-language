// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared neutral owner and product/probability adapter parity.
use super::*;
use ix_trace_rs::trace;

#[trace("FR-056-AC-13", "FR-056-AC-14", "FR-121-AC-41")]
#[test]
fn neutral_adapter_preserves_original_typed_number_admission_and_exact_values() {
    for (bytes, expected) in [
        (
            br#"{"b":9007199254740993,"a":[9007199254740993]}"#.as_slice(),
            "/b",
        ),
        (
            br#"{"a/b":[{"c~d":0.1000000000000000000001}]}"#.as_slice(),
            "/a~1b/0/c~0d",
        ),
        (br#"{"b":9007199254740993,"a":[1e400]}"#.as_slice(), "/a/0"),
    ] {
        let shared = fsl_semantics::model::intake::parse_neutral_document(bytes).unwrap_err();
        let adapter = parse_neutral_document(bytes).unwrap_err();
        assert_eq!(shared.code, adapter.code);
        assert_eq!(shared.cause, adapter.cause);
        assert_eq!(shared.detail, adapter.detail);
        assert!(
            matches!(adapter.cause, ModelRefusalCause::NoncanonicalNumber { document_pointer, .. }
            if document_pointer.as_str() == expected)
        );
    }
    let bytes =
        br#"{"package":{"identity":"unselected invalid identity"},"n":[9007199254740992,0.1,0.5]}"#;
    let shared = fsl_semantics::model::intake::parse_neutral_document(bytes).unwrap();
    let adapter = parse_neutral_document(bytes).unwrap();
    assert_eq!(shared.tree(), adapter.tree());
    assert_eq!(adapter.tree()["n"][0], 9007199254740992_u64);
    assert_eq!(adapter.tree()["n"][2], 0.5);
}
