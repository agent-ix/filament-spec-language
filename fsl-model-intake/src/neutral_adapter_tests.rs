// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared neutral owner and product/probability adapter parity.
use super::*;

#[test]
fn neutral_adapter_preserves_original_typed_number_admission_and_exact_values() {
    for bytes in [
        br#"{"b":9007199254740993,"a":[9007199254740993]}"#.as_slice(),
        br#"{"a/b":[{"c~d":0.1000000000000000000001}]}"#,
        br#"{"b":9007199254740993,"a":[1e400]}"#,
    ] {
        let shared = fsl_semantics::model::intake::parse_neutral_document(bytes).unwrap_err();
        let adapter = parse_neutral_document(bytes).unwrap_err();
        assert_eq!(shared.code, adapter.code);
        assert_eq!(shared.cause, adapter.cause);
        assert_eq!(shared.detail, adapter.detail);
    }
    let bytes =
        br#"{"package":{"identity":"unselected invalid identity"},"n":[9007199254740992,0.1,0.5]}"#;
    let shared = fsl_semantics::model::intake::parse_neutral_document(bytes).unwrap();
    let adapter = parse_neutral_document(bytes).unwrap();
    assert_eq!(shared.tree(), adapter.tree());
}
