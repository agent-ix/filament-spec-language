// SPDX-License-Identifier: AGPL-3.0-or-later
use super::{canonical_api, PropertyKey};
use crate::model_check::product::ProductKey;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::GbaBuilder;
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[trace("TC-453", "FR-101-AC-2")]
#[test]
fn product_key_matches_the_canonical_array_encoding() {
    let mut automaton = GbaBuilder::new();
    let after = automaton.add_state();
    let properties = [PropertyKey::Undefined, PropertyKey::After(after.index())];
    let mut checked_literal = false;
    for model in [
        json!({"type": "simulation-state", "objects": [{"key": "rover", "speed": 300}]}),
        json!({"type": "simulation-state", "label": "quote \" and slash \\", "empty": []}),
    ] {
        let identity = IdentityLimits::default();
        let model_bytes = filament_canonical::to_vec(
            &model,
            filament_canonical::Limits::new(identity.input_bytes),
        )
        .expect("the representative model key is canonical");
        let model_document =
            ProductKey::<canonical_api::CanonicalValue, PropertyKey>::read_model_value(
                &model_bytes,
                identity.input_bytes,
            )
            .expect("the representative model key can be read");
        for property in properties {
            let product = filament_canonical::to_vec(
                &ProductKey {
                    model: model.clone(),
                    property,
                },
                filament_canonical::Limits::new(identity.input_bytes),
            )
            .expect("the representative product key is canonical");
            let reused =
                ProductKey::<canonical_api::CanonicalValue, _>::canonical_bytes_with_model_value(
                    &model_document,
                    property,
                    identity.input_bytes,
                )
                .expect("the cached model key composes within the identity limit");
            if !checked_literal {
                let model_literal =
                    br#"{"objects":[{"key":"rover","speed":300}],"type":"simulation-state"}"#;
                let product_literal = br#"[{"objects":[{"key":"rover","speed":300}],"type":"simulation-state"},["undefined"]]"#;
                assert_eq!(model_bytes.as_slice(), model_literal);
                assert_eq!(product.as_slice(), product_literal);
                assert_eq!(reused.as_slice(), product_literal);
                checked_literal = true;
            }
            assert_eq!(reused, product);
            let property_value = match property {
                PropertyKey::After(index) => json!(["after", index]),
                PropertyKey::Undefined => json!(["undefined"]),
            };
            let expected = filament_canonical::to_vec(
                &json!([model.clone(), property_value]),
                filament_canonical::Limits::new(identity.input_bytes),
            )
            .expect("the expected two-component array is canonical");
            assert_eq!(product, expected);

            let decoded: Value = serde_json::from_slice(&product)
                .expect("the product bytes remain valid canonical JSON");
            assert_eq!(decoded[0], model);

            let boundary = identity.with_input_bytes(
                u64::try_from(expected.len().saturating_sub(1))
                    .expect("the representative key length fits u64"),
            );
            let reused_error =
                ProductKey::<canonical_api::CanonicalValue, _>::canonical_bytes_with_model_value(
                    &model_document,
                    property,
                    boundary.input_bytes,
                )
                .expect_err("the reused product key exceeds the one-byte-short limit");
            let product_error = filament_canonical::to_vec(
                &ProductKey {
                    model: model.clone(),
                    property,
                },
                filament_canonical::Limits::new(boundary.input_bytes),
            )
            .expect_err("the product key exceeds the one-byte-short limit");
            let expected_error = filament_canonical::to_vec(
                &json!([model.clone(), property_value]),
                filament_canonical::Limits::new(boundary.input_bytes),
            )
            .expect_err("the expected array exceeds the same limit");
            assert!(matches!(
                (reused_error, product_error, expected_error),
                (
                    filament_canonical::Error::Limit(reused),
                    filament_canonical::Error::Limit(product),
                    filament_canonical::Error::Limit(expected),
                ) if reused == product && product == expected
            ));
        }
    }
}
