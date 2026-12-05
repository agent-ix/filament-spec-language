// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 capture vectors shared by the closure producer and checker.

use filament_canonical::Limits;
use filament_exact::{FieldValue, NodeKey, RankedNode, RankedSegment, Value};
use ix_trace_rs::implements;
use serde_json::Value as Json;

use super::key::{canonical, KeyRefusal};
use super::key_state::{normal, sorted_set, Configuration};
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
/// specified obligation suffix. Past/window state has no vector slot in
/// FR-338's existing algebra, and an obligation-free configuration has no
/// place to preserve a latent capture vector. Such proofs stay uncertified.
pub fn capture_lanes_supported(lanes: &[CapturedLane]) -> bool {
    lanes.iter().all(|lane| {
        lane.branches.iter().all(|branch| {
            !branch.obligations.is_empty()
                && branch.past.is_empty()
                && branch.windows.is_empty()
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
        Value::Composite(composite)
            if composite.declaration().segments().any(|segment| {
                matches!(segment, RankedSegment::Leaf { text, .. } if text == "step_identity_type")
            }) =>
        {
            let [FieldValue::Present(Value::Bytes(bytes))] = composite.slots() else {
                return Err(KeyRefusal::Encoding);
            };
            let document = filament_canonical::read(bytes, max_bytes)
                .map_err(|error| KeyRefusal::read_error(error, max_bytes))?;
            if canonical(document.root(), max_bytes)? != *bytes {
                return Err(KeyRefusal::NotCanonical);
            }
            serde_json::from_slice(bytes).map_err(|_| KeyRefusal::Encoding)
        }
        Value::Option(option) => Ok(serde_json::json!({
            "type": "option",
            "value": option.payload().map(|value| capture_value_json(value, max_bytes)).transpose()?,
        })),
        other => {
            let bytes = filament_canonical::to_vec(&untyped_value_enc(other), Limits::new(max_bytes))
                .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))?;
            serde_json::from_slice(&bytes).map_err(|_| KeyRefusal::Encoding)
        }
    }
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
        let alternatives = normal(&lane.branches, max_bytes)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::automaton::{Obligation, Occurrence, Polarity};
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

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
}
