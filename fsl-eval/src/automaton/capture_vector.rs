// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 capture vectors shared by the closure producer and checker.

use filament_canonical::Limits;
use filament_exact::{FieldValue, NodeKey, PathSegment, Value, ValueType};
use ix_trace_rs::implements;
use serde_json::Value as Json;

use super::key::{canonical, KeyRefusal};
use super::key_state::{normal, sorted_set, Configuration, Obligation, Window};
use crate::simulation::model::encode::{untyped_value_enc, Enc};

/// The protocol instance to which an activation belongs, including its
/// status after the removing step. Model activations have no bound instance.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CaptureBound {
    /// The instance ordinal supplied by the protocol system.
    pub instance: u64,
    /// Whether the instance's removing step has been taken.
    pub removed: bool,
}

/// One activation's source-ordered, read captures and bound instance.
/// Values are the already admitted FR-181 typed canonical values, supplied
/// by the model's value encoder. `None` denotes a dead value, spelled `null`.
#[derive(Clone, Debug, PartialEq)]
pub struct CaptureVector {
    /// Capture parameter node and value, in declaration order. Unread
    /// captures must not be included.
    pub values: Vec<(NodeKey, Option<Json>)>,
    /// The bound protocol instance, or `None` for a model activation.
    pub bound: Option<CaptureBound>,
}

impl CaptureVector {
    /// Encode `["captures", values, bound]` under the canonical byte limit.
    #[implements("FR-338-AC-27")]
    pub fn key_bytes(&self, max_bytes: u64) -> Result<Vec<u8>, KeyRefusal> {
        filament_canonical::to_vec(&self.enc(), Limits::new(max_bytes))
            .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))
    }

    /// Admit a vector by comparing it with this independently re-derived
    /// activation. This rejects missing, unread, mistyped and stale values,
    /// including a dead step identity that was retained instead of `null`.
    #[implements("FR-338-AC-27")]
    pub fn admit(&self, octets: &[u8], max_bytes: u64) -> Result<(), KeyRefusal> {
        let document = filament_canonical::read(octets, max_bytes)
            .map_err(|error| KeyRefusal::read_error(error, max_bytes))?;
        if canonical(document.root(), max_bytes)? != octets {
            return Err(KeyRefusal::NotCanonical);
        }
        if self.key_bytes(max_bytes)? != octets {
            return Err(KeyRefusal::Unreachable);
        }
        Ok(())
    }

    #[implements("FR-338-AC-27")]
    pub(super) fn enc(&self) -> Enc {
        let values = self
            .values
            .iter()
            .map(|(node, value)| {
                Enc::Array(vec![
                    Enc::Node(node.clone()),
                    value
                        .as_ref()
                        .map_or(Enc::Null, |value| Enc::Json(value.clone())),
                ])
            })
            .collect();
        let bound = self.bound.map_or(Enc::Null, |bound| {
            Enc::Array(vec![
                Enc::text("instance"),
                Enc::text(bound.instance.to_string()),
                Enc::text(if bound.removed { "removed" } else { "live" }),
            ])
        });
        Enc::Array(vec![Enc::text("captures"), Enc::Array(values), bound])
    }
}

/// The viable configurations of one independent activation. Activations
/// are conjoined; the configurations within an activation are alternatives.
#[derive(Clone, Debug)]
pub struct CapturedLane {
    /// The activation's viable monitor configurations.
    pub branches: Vec<Configuration>,
    /// The capture vector fixed at this activation's original position.
    pub captures: CaptureVector,
}

/// Whether all facts of these activations can be represented by the
/// specified obligation suffix. An open lower shift becomes an interval
/// obligation; other window state and past memory have no capture slot.
/// A configuration with neither obligations nor shifts has no place to
/// preserve a latent capture vector. Such proofs stay uncertified.
pub fn capture_lanes_supported(lanes: &[CapturedLane]) -> bool {
    lanes.iter().all(|lane| {
        lane.branches.iter().all(|branch| {
            (!branch.obligations.is_empty() || !branch.windows.is_empty())
                && branch.past.is_empty()
                && branch.windows.iter().all(|window| {
                    matches!(window, Window::Shift(_, offset) if offset.checked_add(1).is_some())
                })
                && branch.acceptance.is_empty()
        })
    })
}

/// Render a step identity from the canonical JSON held by its native
/// single-Bytes composite. Ordinary values use the standard untyped value
/// encoder; enum values need the model's declaration-aware encoder instead.
/// Options preserve FR-181's typed option envelope.
#[implements("FR-338-AC-27")]
pub fn capture_value_json(value: &Value, max_bytes: u64) -> Result<Json, KeyRefusal> {
    match value {
        Value::Composite(composite) if step_identity_key(&composite.declaration()) => {
            let [FieldValue::Present(Value::Bytes(bytes))] = composite.slots() else {
                return Err(KeyRefusal::Encoding);
            };
            let document = filament_canonical::read(bytes, max_bytes)
                .map_err(|error| KeyRefusal::read_error(error, max_bytes))?;
            if canonical(document.root(), max_bytes)? != *bytes {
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
            Value::Composite(composite) => return step_identity_key(&composite.declaration()),
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    value = payload;
                } else {
                    let mut declared = option.payload_type();
                    while let ValueType::Option(inner) = declared {
                        declared = inner;
                    }
                    return matches!(declared, ValueType::Composite(key) if step_identity_key(key));
                }
            }
            _ => return false,
        }
    }
}

fn step_identity_key(key: &NodeKey) -> bool {
    matches!(
        key.path().as_slice(),
        [PathSegment::Text(protocol), PathSegment::Text(kind), PathSegment::Text(_)]
            if protocol == "protocol" && kind == "step_identity_type"
    )
}

/// Native delivery identities use the transition identity's `index` member;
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

/// Conjoin independent activation branch sets without flattening them into
/// alternatives. The final set order is complete canonical byte order.
#[implements("FR-338-AC-27")]
pub(super) fn safety_lanes_enc(lanes: &[CapturedLane], max_bytes: u64) -> Result<Enc, KeyRefusal> {
    if !capture_lanes_supported(lanes) {
        return Err(KeyRefusal::Unresolved);
    }
    let mut combinations = vec![Vec::<Enc>::new()];
    for lane in lanes {
        let projected = lane
            .branches
            .iter()
            .map(captured_configuration)
            .collect::<Result<Vec<_>, _>>()?;
        let alternatives = normal(&projected, max_bytes)?;
        let mut next = Vec::new();
        for earlier in &combinations {
            for branch in &alternatives {
                let mut obligations = earlier.clone();
                for obligation in &branch.obligations {
                    let mut encoded = obligation.enc();
                    let Enc::Array(members) = &mut encoded else {
                        return Err(KeyRefusal::Members);
                    };
                    members.push(lane.captures.enc());
                    obligations.push(encoded);
                }
                // A product branch cannot use less than one byte per
                // obligation; bound allocation before the canonical writer.
                if u64::try_from(obligations.len()).unwrap_or(u64::MAX) > max_bytes
                    || u64::try_from(next.len()).unwrap_or(u64::MAX) >= max_bytes
                {
                    return Err(KeyRefusal::Encoding);
                }
                next.push(obligations);
            }
        }
        combinations = next;
    }
    let branches = combinations
        .into_iter()
        .map(|obligations| {
            Ok(Enc::Array(vec![
                sorted_set(obligations, max_bytes)?,
                Enc::Array(Vec::new()),
                Enc::Array(Vec::new()),
                Enc::Array(Vec::new()),
            ]))
        })
        .collect::<Result<_, KeyRefusal>>()?;
    Ok(Enc::Array(vec![
        Enc::text("safety"),
        sorted_set(branches, max_bytes)?,
    ]))
}

/// Open shifts in the engine count from the next letter. The closure
/// interval obligation counts from the position just observed, so its
/// lower distance is one greater. Keeping the signed occurrence unchanged
/// lets the checker resolve it in the original checked formula.
#[implements("FR-338-AC-27")]
fn captured_configuration(branch: &Configuration) -> Result<Configuration, KeyRefusal> {
    let mut projected = Configuration {
        obligations: branch.obligations.clone(),
        ..Configuration::default()
    };
    for window in &branch.windows {
        let Window::Shift(occurrence, offset) = window else {
            return Err(KeyRefusal::Unresolved);
        };
        projected.obligations.push(Obligation::Interval {
            occurrence: occurrence.clone(),
            lower: offset.checked_add(1).ok_or(KeyRefusal::Unresolved)?,
            upper: None,
        });
    }
    Ok(projected)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::automaton::{Obligation, Occurrence, Polarity};
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    fn step_value(kind: &str, identity: &impl filament_canonical::Encode) -> Value {
        let node = NodeKey::new(
            "fixture",
            vec![
                PathSegment::Text("protocol".into()),
                PathSegment::Text("step_identity_type".into()),
                PathSegment::Text(kind.into()),
            ],
            0,
        )
        .expect("a native identity type");
        let bytes = filament_canonical::to_vec(identity, Limits::new(4096))
            .expect("native canonical identity");
        filament_exact::from_admitted_slots(
            node,
            Box::new([FieldValue::Present(Value::Bytes(bytes))]),
        )
    }

    fn capture(value: Option<Json>, removed: bool) -> CaptureVector {
        CaptureVector {
            values: vec![(
                NodeKey::new("fixture", vec![PathSegment::Text("capture".into())], 0)
                    .expect("a capture node"),
                value,
            )],
            bound: Some(CaptureBound {
                instance: 0,
                removed,
            }),
        }
    }

    fn branch(path: Vec<u64>) -> Configuration {
        Configuration {
            obligations: vec![Obligation::Current(Occurrence::new(
                path,
                Polarity::Positive,
            ))],
            ..Configuration::default()
        }
    }

    #[test]
    #[trace("FR-338-AC-27")]
    fn removed_dead_capture_is_null_and_retained_identity_is_not_admitted() {
        let dead = capture(None, true);
        let bytes = dead.key_bytes(4096).expect("dead vector encodes");
        assert_eq!(
            bytes,
            br#"["captures",[[{"ordinal":0,"package":"fixture","path":["capture"]},null]],["instance","0","removed"]]"#,
        );
        dead.admit(&bytes, 4096).expect("re-derived dead vector");
        let retained = capture(Some(serde_json::json!({"type":"message"})), true)
            .key_bytes(4096)
            .expect("retained value encodes");
        assert_eq!(dead.admit(&retained, 4096), Err(KeyRefusal::Unreachable));
    }

    #[test]
    #[trace("FR-338-AC-27")]
    fn different_activation_vectors_conjoin_instead_of_becoming_alternatives() {
        let lanes = vec![
            CapturedLane {
                branches: vec![branch(vec![0]), branch(vec![1])],
                captures: capture(
                    Some(serde_json::json!({"type":"integer","value":"0"})),
                    false,
                ),
            },
            CapturedLane {
                branches: vec![branch(vec![2])],
                captures: capture(
                    Some(serde_json::json!({"type":"integer","value":"1"})),
                    false,
                ),
            },
        ];
        let bytes = filament_canonical::to_vec(
            &safety_lanes_enc(&lanes, 4096).expect("supported configurations"),
            Limits::new(4096),
        )
        .expect("canonical state");
        let state: Json = serde_json::from_slice(&bytes).expect("state JSON");
        let branches = state[1].as_array().expect("branches");
        assert_eq!(branches.len(), 2, "first activation has two alternatives");
        for branch in branches {
            let obligations = branch[0].as_array().expect("obligations");
            assert_eq!(obligations.len(), 2, "both activations must hold");
            assert_ne!(obligations[0][2], obligations[1][2]);
        }
        let mut reversed = lanes;
        reversed.reverse();
        assert_eq!(
            bytes,
            filament_canonical::to_vec(
                &safety_lanes_enc(&reversed, 4096).expect("reordered activations"),
                Limits::new(4096),
            )
            .expect("canonical reordered state"),
        );
    }

    #[test]
    #[trace("FR-338-AC-27")]
    fn an_obligation_free_lane_cannot_erase_its_latent_capture_vector() {
        let lanes = vec![CapturedLane {
            branches: vec![Configuration::default()],
            captures: capture(
                Some(serde_json::json!({"type":"integer","value":"0"})),
                false,
            ),
        }];
        assert!(!capture_lanes_supported(&lanes));
        assert!(matches!(
            safety_lanes_enc(&lanes, 4096),
            Err(KeyRefusal::Unresolved)
        ));
    }

    #[test]
    #[trace("FR-338-AC-27")]
    fn an_open_lower_shift_carries_its_vector_on_an_interval_obligation() {
        let mut lanes = vec![CapturedLane {
            branches: vec![Configuration {
                windows: vec![Window::Shift(
                    Occurrence::new(vec![0], Polarity::Negative),
                    0,
                )],
                ..Configuration::default()
            }],
            captures: capture(
                Some(serde_json::json!({"type":"integer","value":"0"})),
                false,
            ),
        }];
        assert!(capture_lanes_supported(&lanes));
        let bytes = filament_canonical::to_vec(
            &safety_lanes_enc(&lanes, 4096).expect("an open shift is an interval obligation"),
            Limits::new(4096),
        )
        .expect("canonical captured interval");
        assert_eq!(
            bytes,
            br#"["safety",[[[[["0"],"negative","1","open",["captures",[[{"ordinal":0,"package":"fixture","path":["capture"]},{"type":"integer","value":"0"}]],["instance","0","live"]]]],[],[],[]]]]"#,
        );
        lanes[0].branches[0].windows = vec![Window::Deadline(
            Occurrence::new(vec![0], Polarity::Negative),
            1,
        )];
        assert!(
            !capture_lanes_supported(&lanes),
            "a finite deadline has no cv slot"
        );
        lanes[0].branches[0].windows = vec![Window::Shift(
            Occurrence::new(vec![0], Polarity::Negative),
            u64::MAX,
        )];
        assert!(
            !capture_lanes_supported(&lanes),
            "an overflowing shift is not encoded"
        );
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
                br#"["captures",[[{"ordinal":0,"package":"fixture","path":["capture"]},{"instance":"0","node":"Main/Paid","ordinal":"5","path":{"instance":"0","steps":[],"type":"thread-path"},"type":"business-effect-occurrence"}]],["instance","0","live"]]"#,
            ),
        ];
        for (value, expected) in cases {
            assert!(is_step_capture(&value));
            let value = capture_value_json(&value, 4096).expect("captured identity object");
            assert_eq!(
                capture(Some(value), false).key_bytes(4096).unwrap(),
                expected
            );
        }
    }

    #[test]
    #[trace("FR-338-AC-27")]
    fn nested_absent_step_options_keep_the_native_value_encoder_selection() {
        let key = NodeKey::new(
            "fixture",
            vec![
                PathSegment::Text("protocol".into()),
                PathSegment::Text("step_identity_type".into()),
                PathSegment::Text("delivery".into()),
            ],
            0,
        )
        .expect("identity type");
        let absent = filament_exact::OptionValue::none(ValueType::Option(std::sync::Arc::new(
            ValueType::Composite(key),
        )));
        assert!(is_step_capture(&absent));
        assert_eq!(
            capture_value_json(&absent, 4096).unwrap(),
            serde_json::json!({"type":"option","value":null}),
        );
        assert!(!is_step_capture(&filament_exact::OptionValue::none(
            ValueType::Boolean
        )));
    }
}
