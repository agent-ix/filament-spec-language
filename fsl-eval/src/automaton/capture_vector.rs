// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 capture vectors shared by the closure producer and checker.

use filament_canonical::Limits;
use filament_exact::{FieldValue, NodeKey, PathSegmentView, Value, ValueType};
use ix_trace_rs::implements;
use serde_json::Value as Json;

use super::key::KeyRefusal;
use crate::simulation::model::encode::{untyped_value_enc, Enc};
use fsl_eval_kernel::automaton::key::canonical;
/// Render a step identity from the canonical JSON held by its native
/// single-Bytes composite. Ordinary values use the standard untyped value
/// encoder; enum values need the model's declaration-aware encoder instead.
/// Options preserve FR-181's typed option envelope.
#[implements("FR-338-AC-27")]
pub fn capture_value_json(value: &Value, max_bytes: u64) -> Result<Json, KeyRefusal> {
    match value {
        Value::Composite(composite) if step_identity_key(composite.declaration()) => {
            let [FieldValue::Present(Value::Bytes(bytes))] = composite.slots() else {
                return Err(KeyRefusal::Encoding);
            };
            let document = filament_canonical::read(bytes, max_bytes)
                .map_err(|error| KeyRefusal::read_error(error, max_bytes))?;
            if canonical(document.root(), max_bytes)?.as_slice() != &**bytes {
                return Err(KeyRefusal::NotCanonical);
            }
            let value: Json = serde_json::from_slice(bytes).map_err(|_| KeyRefusal::Encoding)?;
            capture_identity_json(value, max_bytes)
        }
        Value::Option(option) => Ok(serde_json::json!({
            "type": "option",
            "value": option.payload().map(|value| capture_value_json(value, max_bytes)).transpose()?,
        })),
        other => {
            let bytes =
                filament_canonical::to_vec(&untyped_value_enc(other), Limits::new(max_bytes))
                    .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))?;
            serde_json::from_slice(&bytes).map_err(|_| KeyRefusal::Encoding)
        }
    }
}

/// Whether a value, including a nested or absent option, has a native step
/// identity type. Ordinary typed values must use the model's own encoder,
/// whose declaration environment supplies enum and reference identities.
pub fn is_step_capture(mut value: &Value) -> bool {
    loop {
        match value {
            Value::Composite(composite) => return step_identity_key(composite.declaration()),
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    value = payload;
                } else {
                    let mut declared = option.payload_type();
                    while let ValueType::Option(inner) = declared {
                        declared = &**inner;
                    }
                    return matches!(declared, ValueType::Composite(key) if step_identity_key(key));
                }
            }
            _ => return false,
        }
    }
}

fn step_identity_key(key: &NodeKey) -> bool {
    let mut path = key.view().path();
    matches!(
        (path.next(), path.next(), path.next(), path.next()),
        (
            Some(PathSegmentView::Text("protocol")),
            Some(PathSegmentView::Text("step_identity_type")),
            Some(PathSegmentView::Text(_)),
            None
        )
    )
}

/// Native delivery reads use the FR-828 value's `index` member;
/// FR-338 names that member `delivery` in its captured value. Other native
/// identities already have FSpec FR-425's complete object spelling.
#[implements("FR-338-AC-27")]
#[ix_trace_rs::string_edge]
fn capture_identity_json(mut value: Json, max_bytes: u64) -> Result<Json, KeyRefusal> {
    if value.get("type").and_then(Json::as_str) == Some("delivery-identity") {
        let Json::Object(members) = &mut value else {
            return Err(KeyRefusal::Encoding);
        };
        if members.len() != 3 || !members.contains_key("message") {
            return Err(KeyRefusal::Encoding);
        }
        let index = members.remove("index").ok_or(KeyRefusal::Encoding)?;
        if !index.is_string() {
            return Err(KeyRefusal::Encoding);
        }
        members.insert("delivery".into(), index);
        members.insert("type".into(), Json::String("delivery".into()));
    }
    // The delivery spelling is longer than its native spelling; check its
    // own allowance, not just that of the input transition identity.
    filament_canonical::to_vec(&Enc::Json(value.clone()), Limits::new(max_bytes))
        .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))?;
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::stop::into_stop;
    use filament_canonical::Limits;
    use filament_exact::{FieldValue, NodeKey, OptionValue, PathSegment, Value, ValueType};
    use fsl_eval_kernel::automaton::capture_vector::{CaptureBound, CaptureVector};
    use ix_trace_rs::trace;

    fn fixture_key(path: Vec<PathSegment>) -> NodeKey {
        let (bounds, storage) = crate::test_support::context();
        NodeKey::construct("fixture".to_owned(), path, 0, &bounds, &storage).expect("fixture node")
    }

    fn capture(value: Json) -> CaptureVector {
        CaptureVector {
            values: vec![(
                fixture_key(vec![PathSegment::Text("capture".into())]),
                Some(value),
            )],
            bound: Some(CaptureBound {
                instance: 0,
                removed: false,
            }),
        }
    }

    fn step_value(kind: &str, identity: &impl filament_canonical::Encode) -> Value {
        let node = fixture_key(vec![
            PathSegment::Text("protocol".into()),
            PathSegment::Text("step_identity_type".into()),
            PathSegment::Text(kind.into()),
        ]);
        let bytes = filament_canonical::to_vec(identity, Limits::new(4096)).expect("identity");
        let (bounds, storage) = crate::test_support::context();
        into_stop(filament_exact::from_admitted_slots(
            node,
            Box::new([FieldValue::Present(
                Value::bytes(&bytes, &bounds, &storage).expect("identity bytes fit"),
            )]),
            &bounds,
            &storage,
        ))
        .expect("an admitted step identity")
    }

    #[test]
    #[trace("FR-338-AC-27")]
    fn step_capture_vectors_have_the_specified_message_delivery_and_effect_objects() {
        use crate::simulation::protocol::{
            BusinessEffectOccurrence, DeliveryIdentity, MessageOccurrence, ThreadPath,
        };
        let path = ThreadPath::root(0);
        let message = MessageOccurrence::new(0, "Main/Send".into(), path.clone(), 3);
        let delivery = DeliveryIdentity::new(message.clone(), 4);
        let effect = BusinessEffectOccurrence::new(0, "Main/Paid".into(), path, 5);
        let cases: [(Value, &[u8]); 3] = [
            (
                step_value("message", &message),
                br#"["captures",[[{"ordinal":0,"package":"fixture","path":["capture"]},{"instance":"0","node":"Main/Send","ordinal":"3","path":{"instance":"0","steps":[],"type":"thread-path"},"type":"message-occurrence"}]],["instance","0","live"]]"#,
            ),
            (
                step_value("delivery", &delivery),
                br#"["captures",[[{"ordinal":0,"package":"fixture","path":["capture"]},{"delivery":"4","message":{"instance":"0","node":"Main/Send","ordinal":"3","path":{"instance":"0","steps":[],"type":"thread-path"},"type":"message-occurrence"},"type":"delivery"}]],["instance","0","live"]]"#,
            ),
            (
                step_value("effect-occurrence", &effect),
                br#"["captures",[[{"ordinal":0,"package":"fixture","path":["capture"]},{"instance":"0","node":"Main/Paid","ordinal":"5","path":{"instance":"0","steps":[],"type":"thread-path"},"type":"effect-occurrence"}]],["instance","0","live"]]"#,
            ),
        ];
        for (value, expected) in cases {
            assert!(is_step_capture(&value));
            let value = capture_value_json(&value, 4096).expect("captured identity object");
            assert_eq!(capture(value).key_bytes(4096).unwrap(), expected);
        }
    }

    #[test]
    #[trace("FR-338-AC-27")]
    fn nested_absent_step_options_keep_the_native_value_encoder_selection() {
        let key = fixture_key(vec![
            PathSegment::Text("protocol".into()),
            PathSegment::Text("step_identity_type".into()),
            PathSegment::Text("delivery".into()),
        ]);
        let (bounds, storage) = crate::test_support::context();
        let nested = ValueType::option(ValueType::Composite(key), &bounds, &storage)
            .expect("a nested option type");
        let absent = into_stop(OptionValue::construct(nested, None, &bounds, &storage))
            .expect("an absent option");
        assert!(is_step_capture(&absent));
        assert_eq!(
            capture_value_json(&absent, 4096).unwrap(),
            serde_json::json!({"type":"option","value":null}),
        );
        let plain = into_stop(OptionValue::construct(
            ValueType::Boolean,
            None,
            &bounds,
            &storage,
        ))
        .expect("an absent plain option");
        assert!(!is_step_capture(&plain));
    }
}
