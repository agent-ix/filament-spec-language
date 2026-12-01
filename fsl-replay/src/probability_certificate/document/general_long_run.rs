// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-920's shared General region control and complete-key wire admission.
//! These codecs establish no source geometry, probability law or sharpness.

use super::{ProbabilityDocumentError, ProbabilityDocumentLimits, ProbabilityProductKey};
use crate::Schedule;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use serde_json::Value;

mod envelope;
pub(super) use envelope::{identity_with_budget, read_with_budget};
pub use envelope::{
    read_general_long_run_probability_certificate, write_general_long_run_probability_certificate,
    GeneralLongRunDocument, ProbabilityLimitReading,
};

/// The seven closed General monitor stages. References retain complete native
/// keys; schedules retain their original raw canonical owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GeneralLongRunControl {
    /// An original actual position.
    Ready {
        /// Predicate held at this position.
        held: bool,
    },
    /// Free waiting before the current plan is committed.
    Free {
        /// Predicate inherited from the actual position.
        held: bool,
        /// The original ready position, never a later free-wait position.
        ready: ProbabilityProductKey,
    },
    /// The full current Given vector, public before any free proposal.
    Given {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Original ready position.
        ready: ProbabilityProductKey,
        /// Complete Given vector in strictly increasing Schedule order.
        given: Vec<(Schedule, u64)>,
    },
    /// Committed original minimum tie at the actual pre-fire corner.
    Fire {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Original ready position.
        ready: ProbabilityProductKey,
        /// Immutable complete Given vector.
        given: Vec<(Schedule, u64)>,
        /// Original nonempty minimum tie in strictly increasing Schedule order.
        tie: Vec<Schedule>,
    },
    /// Physical waiting under one committed plan.
    Wait {
        /// Predicate inherited from the actual position.
        held: bool,
        /// Immutable target fire key.
        fire: ProbabilityProductKey,
    },
    /// Remaining due identities, retaining the original fire law.
    Tied {
        /// Predicate at the latest actual position.
        held: bool,
        /// Original fire key, never a previous tied key.
        fire: ProbabilityProductKey,
        /// Nonempty remaining due identities in strictly increasing order.
        remaining: Vec<Schedule>,
    },
    /// One selected operation with its public pending draw in the key.
    Operation {
        /// Predicate inherited from the physical pre-position.
        held: bool,
        /// Complete physical pre-position.
        physical_pre: ProbabilityProductKey,
        /// Original operation identity, including nonrandom arguments.
        identity: Box<Schedule>,
    },
}

#[derive(Serialize, Deserialize)]
enum Tag {
    #[serde(rename = "delay-long-run")]
    DelayLongRun,
}

#[derive(Serialize, Deserialize)]
enum Stage {
    #[serde(rename = "region-ready")]
    Ready,
    #[serde(rename = "region-free")]
    Free,
    #[serde(rename = "region-given")]
    Given,
    #[serde(rename = "region-fire")]
    Fire,
    #[serde(rename = "region-wait")]
    Wait,
    #[serde(rename = "region-tied")]
    Tied,
    #[serde(rename = "region-operation")]
    Operation,
}

type GivenWire<Payload = Box<RawValue>> = Vec<(Payload, String)>;

/// Tuple arities and tags are decoded once, by the same type the writer emits.
#[derive(Serialize, Deserialize)]
#[serde(untagged)]
enum WireControl<Payload = Box<RawValue>> {
    Ready((Tag, Stage, bool)),
    Reference((Tag, Stage, bool, String)),
    Payload((Tag, Stage, bool, String, Payload)),
    Fire((Tag, Stage, bool, String, GivenWire<Payload>, Vec<Payload>)),
}

impl GeneralLongRunControl {
    /// The held predicate; an inactive instance uses the false sentinel.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn held(&self) -> bool {
        match self {
            Self::Ready { held }
            | Self::Free { held, .. }
            | Self::Given { held, .. }
            | Self::Fire { held, .. }
            | Self::Wait { held, .. }
            | Self::Tied { held, .. }
            | Self::Operation { held, .. } => *held,
        }
    }

    /// Validate and write the closed monitor. Complete references are admitted
    /// structurally; source membership and immutable-law comparison are separate.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn to_json(&self) -> Result<Value, ProbabilityDocumentError> {
        let reference = |key: &ProbabilityProductKey| {
            let text = URL_SAFE_NO_PAD.encode(key.as_bytes());
            Self::read_key(&text, transport_limits())?;
            Ok::<_, ProbabilityDocumentError>(text)
        };
        let wire = match self {
            Self::Ready { held } => WireControl::Ready((Tag::DelayLongRun, Stage::Ready, *held)),
            Self::Free { held, ready } => {
                WireControl::Reference((Tag::DelayLongRun, Stage::Free, *held, reference(ready)?))
            }
            Self::Given { held, ready, given } => WireControl::Payload((
                Tag::DelayLongRun,
                Stage::Given,
                *held,
                reference(ready)?,
                raw(&given_wire(given)?)?,
            )),
            Self::Fire {
                held,
                ready,
                given,
                tie,
            } => WireControl::Fire((
                Tag::DelayLongRun,
                Stage::Fire,
                *held,
                reference(ready)?,
                given_wire(given)?,
                due_wire(tie)?,
            )),
            Self::Wait { held, fire } => {
                WireControl::Reference((Tag::DelayLongRun, Stage::Wait, *held, reference(fire)?))
            }
            Self::Tied {
                held,
                fire,
                remaining,
            } => WireControl::Payload((
                Tag::DelayLongRun,
                Stage::Tied,
                *held,
                reference(fire)?,
                raw(&due_wire(remaining)?)?,
            )),
            Self::Operation {
                held,
                physical_pre,
                identity,
            } => WireControl::Payload((
                Tag::DelayLongRun,
                Stage::Operation,
                *held,
                reference(physical_pre)?,
                schedule_wire(identity)?,
            )),
        };
        let value = serde_json::to_value(wire).map_err(|_| malformed())?;
        // Reference roles and payload grammar use the same decoder as readers.
        Self::from_json(&value, transport_limits())?;
        Ok(value)
    }

    /// Read a closed General monitor using the caller's existing byte limits.
    /// No field here authenticates a source clock, draw or probability law.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn from_json(
        value: &Value,
        limits: ProbabilityDocumentLimits,
    ) -> Result<Self, ProbabilityDocumentError> {
        let bytes = super::canonical(value, limits.bytes)?;
        let wire: WireControl<Value> = serde_json::from_slice(&bytes).map_err(|_| malformed())?;
        Ok(match wire {
            WireControl::Ready((_, Stage::Ready, held)) => Self::Ready { held },
            WireControl::Reference((_, Stage::Free, held, ready)) => Self::Free {
                held,
                ready: ready_key(&ready, limits)?,
            },
            WireControl::Payload((_, Stage::Given, held, ready, given)) => Self::Given {
                held,
                ready: ready_key(&ready, limits)?,
                given: read_given(&given)?,
            },
            WireControl::Fire((_, Stage::Fire, held, ready, given, tie)) => Self::Fire {
                held,
                ready: ready_key(&ready, limits)?,
                given: decode_given(given)?,
                tie: read_due(tie)?,
            },
            WireControl::Reference((_, Stage::Wait, held, fire)) => Self::Wait {
                held,
                fire: fire_key(&fire, limits)?,
            },
            WireControl::Payload((_, Stage::Tied, held, fire, remaining)) => Self::Tied {
                held,
                fire: fire_key(&fire, limits)?,
                remaining: read_due(serde_json::from_value(remaining).map_err(|_| malformed())?)?,
            },
            WireControl::Payload((_, Stage::Operation, held, physical_pre, identity)) => {
                Self::Operation {
                    held,
                    physical_pre: Self::read_key(&physical_pre, limits)?,
                    identity: Box::new(read_schedule(&identity)?),
                }
            }
            _ => return Err(malformed()),
        })
    }

    /// Admit an existing complete General key's canonical octets and return its
    /// typed monitor. Original binding and activation bytes are retained.
    #[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[implements("FR-921-AC-32")]
    pub fn from_key(
        key: &ProbabilityProductKey,
        limits: ProbabilityDocumentLimits,
    ) -> Result<Self, ProbabilityDocumentError> {
        Self::read_key(&URL_SAFE_NO_PAD.encode(key.as_bytes()), limits)?;
        monitor_from_key(key, limits)
    }

    /// Read complete unpadded KeyText through the existing eight-slot native
    /// owner, with this family's explicit admission instead of legacy admission.
    #[implements("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[implements("FR-921-AC-32")]
    pub fn read_key(
        text: &str,
        limits: ProbabilityDocumentLimits,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        super::decode_key_admitting(text, limits, |parts| {
            super::key::admit_general_parts(parts, limits)
        })
    }

    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub(crate) fn validate_monitor(value: &Value) -> Result<Self, ProbabilityDocumentError> {
        Self::from_json(value, transport_limits())
    }

    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub(crate) fn validate_key(
        key: &ProbabilityProductKey,
    ) -> Result<(), ProbabilityDocumentError> {
        Self::read_key(&URL_SAFE_NO_PAD.encode(key.as_bytes()), transport_limits()).map(|_| ())
    }
}

fn malformed() -> ProbabilityDocumentError {
    ProbabilityDocumentError::Malformed
}

// This matches the existing RegionKey encoder's transport-only allocation
// policy. Real document readers always supply their finite caller limits.
fn transport_limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: u64::MAX,
        storage_bytes: u64::MAX,
        states: usize::MAX,
        edges: usize::MAX,
        scalar_bits: u64::MAX,
        accounting: crate::AccountingLimits::default().0,
    }
}

fn raw(value: &impl Serialize) -> Result<Box<RawValue>, ProbabilityDocumentError> {
    serde_json::value::to_raw_value(value).map_err(|_| malformed())
}

fn schedule_wire(schedule: &Schedule) -> Result<Box<RawValue>, ProbabilityDocumentError> {
    let text = String::from_utf8(schedule.as_bytes().to_vec()).map_err(|_| malformed())?;
    RawValue::from_string(text).map_err(|_| malformed())
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn read_schedule(value: &Value) -> Result<Schedule, ProbabilityDocumentError> {
    let bytes = super::canonical(value, u64::MAX)?;
    Schedule::read_canonical(&bytes).map_err(|_| malformed())
}

fn ordered<'a>(
    schedules: impl IntoIterator<Item = &'a Schedule>,
) -> Result<(), ProbabilityDocumentError> {
    let mut previous = None;
    for schedule in schedules {
        if previous.is_some_and(|last| last >= schedule) {
            return Err(malformed());
        }
        previous = Some(schedule);
    }
    Ok(())
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn given_wire(given: &[(Schedule, u64)]) -> Result<GivenWire, ProbabilityDocumentError> {
    ordered(given.iter().map(|(schedule, _)| schedule))?;
    given
        .iter()
        .map(|(schedule, delay)| Ok((schedule_wire(schedule)?, delay.to_string())))
        .collect()
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn due_wire(due: &[Schedule]) -> Result<Vec<Box<RawValue>>, ProbabilityDocumentError> {
    if due.is_empty() {
        return Err(malformed());
    }
    ordered(due)?;
    due.iter().map(schedule_wire).collect()
}

fn read_given(value: &Value) -> Result<Vec<(Schedule, u64)>, ProbabilityDocumentError> {
    decode_given(serde_json::from_value(value.clone()).map_err(|_| malformed())?)
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn decode_given(wire: GivenWire<Value>) -> Result<Vec<(Schedule, u64)>, ProbabilityDocumentError> {
    let given = wire
        .into_iter()
        .map(|(schedule, delay)| {
            let value = delay.parse::<u64>().map_err(|_| malformed())?;
            if value.to_string() != delay {
                return Err(malformed());
            }
            Ok((read_schedule(&schedule)?, value))
        })
        .collect::<Result<Vec<_>, _>>()?;
    ordered(given.iter().map(|(schedule, _)| schedule))?;
    Ok(given)
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn read_due(wire: Vec<Value>) -> Result<Vec<Schedule>, ProbabilityDocumentError> {
    let due = wire
        .iter()
        .map(|schedule| read_schedule(schedule))
        .collect::<Result<Vec<_>, _>>()?;
    if due.is_empty() {
        return Err(malformed());
    }
    ordered(&due)?;
    Ok(due)
}

fn monitor_from_key(
    key: &ProbabilityProductKey,
    limits: ProbabilityDocumentLimits,
) -> Result<GeneralLongRunControl, ProbabilityDocumentError> {
    let value: Value = serde_json::from_slice(key.as_bytes()).map_err(|_| malformed())?;
    GeneralLongRunControl::from_json(value.get(5).ok_or_else(malformed)?, limits)
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn ready_key(
    text: &str,
    limits: ProbabilityDocumentLimits,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let key = GeneralLongRunControl::read_key(text, limits)?;
    if !matches!(
        monitor_from_key(&key, limits)?,
        GeneralLongRunControl::Ready { .. }
    ) {
        return Err(malformed());
    }
    Ok(key)
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn fire_key(
    text: &str,
    limits: ProbabilityDocumentLimits,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let key = GeneralLongRunControl::read_key(text, limits)?;
    if !matches!(
        monitor_from_key(&key, limits)?,
        GeneralLongRunControl::Fire { .. }
    ) {
        return Err(malformed());
    }
    Ok(key)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ActivationPhase, ClaimClock, ClockPlace, Corner, DigitalTail, ProductAction, RegionClock,
        RegionKey,
    };
    use filament_exact::{Cancel, ObjectId, ObjectReference};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn limits() -> ProbabilityDocumentLimits {
        super::super::tests::limits()
    }

    fn reference() -> ObjectReference {
        ObjectReference::new(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            ObjectId::new("receiver").unwrap(),
        )
    }

    fn reference_json() -> Value {
        serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&reference()).unwrap(),
        )
        .unwrap()
    }

    fn identity(field: &str, slot: u64) -> Value {
        json!({"type":"clock_place", "object":reference_json(), "field":{"package":"fixture","node":field},
            "path":[{"type":"slot","index":slot.to_string()}]})
    }

    fn schedule(name: &str) -> Schedule {
        let value = json!([{"package":"fixture","node":name}, reference_json(), []]);
        Schedule::read_canonical(&super::super::canonical(&value, limits().bytes).unwrap()).unwrap()
    }

    fn boundary(control: &GeneralLongRunControl) -> RegionKey {
        RegionKey {
            binding: Some(reference_json()),
            discrete: serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap(),
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(&crate::fixture_node(2)).unwrap()
            ]),
            scale: 1,
            clocks: Vec::new(),
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: Some(control.to_json().unwrap()),
            accumulator: None,
            pending: None,
            corner: Some(Corner {
                coordinates: Vec::new(),
                ticks_per_unit: 1,
            }),
        }
    }

    fn key(control: &GeneralLongRunControl) -> ProbabilityProductKey {
        boundary(control).encode().unwrap()
    }

    fn changed(
        key: &ProbabilityProductKey,
        edit: impl FnOnce(&mut Value),
    ) -> ProbabilityProductKey {
        let mut value: Value = serde_json::from_slice(key.as_bytes()).unwrap();
        edit(&mut value);
        ProbabilityProductKey::from_canonical_bytes(
            super::super::canonical(&value, limits().bytes).unwrap(),
        )
    }

    fn fire(ready: &ProbabilityProductKey) -> GeneralLongRunControl {
        GeneralLongRunControl::Fire {
            held: true,
            ready: ready.clone(),
            given: vec![(schedule("A"), 2), (schedule("B"), 3)],
            tie: vec![schedule("A"), schedule("B")],
        }
    }

    #[trace("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn all_seven_general_stages_round_trip_through_shared_keys_and_raw_post_states() {
        let ready_control = GeneralLongRunControl::Ready { held: true };
        let ready = key(&ready_control);
        let fire_control = fire(&ready);
        let mut physical = boundary(&fire_control);
        physical.claim_clocks = vec![ClaimClock::Commit {
            bound: 2,
            place: ClockPlace::Integer(0),
        }];
        physical.corner.as_mut().unwrap().coordinates = vec![0];
        let fire = physical.encode().unwrap();
        let operation_control = GeneralLongRunControl::Operation {
            held: true,
            physical_pre: ready.clone(),
            identity: Box::new(schedule("A")),
        };
        let mut operation = boundary(&operation_control);
        operation.pending = Some(json!([
            "drawn",
            serde_json::from_slice::<Value>(schedule("A").as_bytes()).unwrap(),
            []
        ]));
        let controls = [
            (ready_control, ready.clone()),
            {
                let c = GeneralLongRunControl::Free {
                    held: true,
                    ready: ready.clone(),
                };
                let k = key(&c);
                (c, k)
            },
            {
                let c = GeneralLongRunControl::Given {
                    held: true,
                    ready: ready.clone(),
                    given: vec![(schedule("A"), 0), (schedule("B"), 3)],
                };
                let k = key(&c);
                (c, k)
            },
            (fire_control, fire.clone()),
            {
                let c = GeneralLongRunControl::Wait {
                    held: true,
                    fire: fire.clone(),
                };
                let k = key(&c);
                (c, k)
            },
            {
                let c = GeneralLongRunControl::Tied {
                    held: true,
                    fire: fire.clone(),
                    remaining: vec![schedule("B")],
                };
                let k = key(&c);
                (c, k)
            },
            (operation_control, operation.encode().unwrap()),
        ];
        for (control, key) in controls {
            assert_eq!(
                GeneralLongRunControl::from_json(&control.to_json().unwrap(), limits()).unwrap(),
                control
            );
            assert_eq!(
                GeneralLongRunControl::from_key(&key, limits()).unwrap(),
                control
            );
            assert_eq!(
                GeneralLongRunControl::read_key(&URL_SAFE_NO_PAD.encode(key.as_bytes()), limits())
                    .unwrap(),
                key
            );
            let action = ProductAction::PostState(key.clone());
            let bytes = action.to_bytes().unwrap();
            assert_eq!(ProductAction::parse(&bytes).unwrap(), action);
            let raw: Value = serde_json::from_slice(&bytes).unwrap();
            assert!(
                raw[1].is_array(),
                "only PostState carries the raw complete key array"
            );
            let monitor = control.to_json().unwrap();
            if !matches!(control, GeneralLongRunControl::Ready { .. }) {
                assert!(
                    monitor[3].is_string(),
                    "monitor references use complete KeyText"
                );
            }
        }
        let wire: Value = serde_json::from_slice(fire.as_bytes()).unwrap();
        assert_eq!(wire[4][1][5], json!(["commit", "2", "0", "0"]));
    }

    #[trace("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    #[test]
    fn general_controls_refuse_unknown_stages_arities_reordered_sets_and_wrong_reference_roles() {
        let ready = key(&GeneralLongRunControl::Ready { held: true });
        let fire_key = key(&fire(&ready));
        let valid = GeneralLongRunControl::Given {
            held: true,
            ready: ready.clone(),
            given: vec![(schedule("A"), 0), (schedule("B"), 3)],
        }
        .to_json()
        .unwrap();
        let mut malformed = Vec::new();
        let mut value = valid.clone();
        value[1] = json!("region-unknown");
        malformed.push(value);
        let mut value = valid.clone();
        value.as_array_mut().unwrap().push(Value::Null);
        malformed.push(value);
        let mut value = valid.clone();
        value.as_array_mut().unwrap().pop();
        malformed.push(value);
        let mut value = valid.clone();
        value[4].as_array_mut().unwrap().reverse();
        malformed.push(value);
        let mut value = valid.clone();
        value[4][1] = value[4][0].clone();
        malformed.push(value);
        let mut value = valid.clone();
        value[4][0][1] = json!("01");
        malformed.push(value);
        let mut value = valid.clone();
        value[3] = serde_json::from_slice(ready.as_bytes()).unwrap();
        malformed.push(value);
        let mut value = valid.clone();
        value[3] = json!(URL_SAFE_NO_PAD.encode(fire_key.as_bytes()));
        malformed.push(value);
        let mut value = fire(&ready).to_json().unwrap();
        value[5] = json!([]);
        malformed.push(value);
        let mut value = fire(&ready).to_json().unwrap();
        value[5].as_array_mut().unwrap().reverse();
        malformed.push(value);
        let mut value = fire(&ready).to_json().unwrap();
        value[5][1] = value[5][0].clone();
        malformed.push(value);
        let mut value = GeneralLongRunControl::Wait {
            held: true,
            fire: fire_key,
        }
        .to_json()
        .unwrap();
        value[3] = json!(URL_SAFE_NO_PAD.encode(ready.as_bytes()));
        malformed.push(value);
        for value in malformed {
            assert!(
                GeneralLongRunControl::from_json(&value, limits()).is_err(),
                "malformed monitor admitted: {value}"
            );
        }
        let mut reversed = fire(&ready);
        if let GeneralLongRunControl::Fire { tie, .. } = &mut reversed {
            tie.reverse();
        }
        assert!(
            reversed.to_json().is_err(),
            "the typed writer enforces the same canonical sets"
        );
    }

    #[trace("FR-920-AC-11", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn general_activation_and_pending_draw_use_the_original_native_slots() {
        let origin = key(&GeneralLongRunControl::Ready { held: false });
        for phase in [ActivationPhase::Waiting, ActivationPhase::Active] {
            let activated = origin
                .with_activation(
                    &reference(),
                    phase,
                    crate::ProbabilityDocumentIoLimits::default(),
                    &Cancel::new(),
                )
                .unwrap();
            let wire: Value = serde_json::from_slice(activated.as_bytes()).unwrap();
            assert_eq!(wire[1], reference_json());
            assert_eq!(wire[2], reference_json());
            assert_eq!(
                wire[3],
                json!(match phase {
                    ActivationPhase::Waiting => "waiting",
                    ActivationPhase::Active => "active",
                })
            );
            assert_eq!(wire.as_array().unwrap().len(), 8);
            assert_eq!(
                GeneralLongRunControl::from_key(&activated, limits()).unwrap(),
                GeneralLongRunControl::Ready { held: false }
            );
        }
        let waiting = origin
            .with_activation(
                &reference(),
                ActivationPhase::Waiting,
                crate::ProbabilityDocumentIoLimits::default(),
                &Cancel::new(),
            )
            .unwrap();
        assert!(GeneralLongRunControl::from_key(
            &changed(&waiting, |value| value[5][2] = json!(true)),
            limits()
        )
        .is_err());
        let control = GeneralLongRunControl::Operation {
            held: false,
            physical_pre: origin.clone(),
            identity: Box::new(schedule("A")),
        };
        let mut pending = boundary(&control);
        assert!(
            pending.encode().is_err(),
            "operation-pending retains even an empty public draw"
        );
        pending.pending = Some(json!([
            "drawn",
            serde_json::from_slice::<Value>(schedule("A").as_bytes()).unwrap(),
            []
        ]));
        let key = pending.encode().unwrap();
        assert_eq!(
            GeneralLongRunControl::from_key(&key, limits()).unwrap(),
            control
        );
        for malformed in [
            changed(&key, |value| {
                value[7][1] = serde_json::from_slice(schedule("B").as_bytes()).unwrap()
            }),
            changed(&key, |value| value[7][2] = Value::Null),
            changed(&key, |value| {
                value[7].as_array_mut().unwrap().push(Value::Null)
            }),
            changed(&key, |value| {
                value.as_array_mut().unwrap().push(Value::Null)
            }),
            changed(&key, |value| value[3] = json!("active")),
        ] {
            assert!(GeneralLongRunControl::from_key(&malformed, limits()).is_err());
        }
        let model_only = serde_json::from_slice::<Value>(origin.as_bytes()).unwrap()[4].clone();
        assert!(GeneralLongRunControl::read_key(
            &URL_SAFE_NO_PAD.encode(super::super::canonical(&model_only, limits().bytes).unwrap()),
            limits()
        )
        .is_err());
        assert!(
            super::super::decode_key(&URL_SAFE_NO_PAD.encode(origin.as_bytes()), limits()).is_err(),
            "ordinary family does not implicitly admit General"
        );
    }

    #[trace("FR-920-AC-11", "FR-920-AC-2", "FSpec-FR-725-AC-14")]
    #[test]
    fn general_commit_has_joint_fraction_ranks_and_the_last_sorted_corner_coordinate() {
        let mut source = boundary(&GeneralLongRunControl::Ready { held: true });
        source.clocks = vec![
            RegionClock {
                identity: identity("z", 1),
                cap: 4,
                place: ClockPlace::Open {
                    integer: 1,
                    class: 2,
                },
            },
            RegionClock {
                identity: identity("a", 0),
                cap: 4,
                place: ClockPlace::Integer(0),
            },
        ];
        source.claim_clocks = vec![ClaimClock::Commit {
            bound: 2,
            place: ClockPlace::Open {
                integer: 0,
                class: 1,
            },
        }];
        source.corner.as_mut().unwrap().coordinates = vec![2, 0, 1];
        let key = source.encode().unwrap();
        let wire: Value = serde_json::from_slice(key.as_bytes()).unwrap();
        assert_eq!(wire[4][1][4][0][0], identity("a", 0));
        assert_eq!(wire[4][1][4][1][0], identity("z", 1));
        assert_eq!(wire[4][1][5], json!(["commit", "2", "0", "1"]));
        assert_eq!(wire[4][1][7], json!(["0", "2", "1"]));
        assert!(GeneralLongRunControl::from_key(&key, limits()).is_ok());
        for role in ["deadline", "elapsed"] {
            assert!(GeneralLongRunControl::from_key(
                &changed(&key, |value| value[4][1][5][0] = json!(role)),
                limits()
            )
            .is_err());
        }
        for malformed in [
            changed(&key, |value| {
                value[4][1][4][0][0] = json!(["Type", "clock", reference_json()])
            }),
            changed(&key, |value| {
                value[4][1][4][0][0]["field"] = json!("synthetic")
            }),
            changed(&key, |value| value[4][1][4][0][0]["extra"] = Value::Null),
            changed(&key, |value| value[4][1][5][3] = json!("3")),
            changed(&key, |value| value[4][1][5][2] = json!("4")),
            changed(&key, |value| {
                value[4][1][7].as_array_mut().unwrap().pop();
            }),
        ] {
            assert!(GeneralLongRunControl::from_key(&malformed, limits()).is_err());
        }
        source.claim_clocks = vec![ClaimClock::Deadline {
            limit: 2,
            place: ClockPlace::Integer(0),
        }];
        assert!(source.encode().is_err());
        source.clocks.clear();
        source.claim_clocks = vec![ClaimClock::Commit {
            bound: 0,
            place: ClockPlace::Saturated,
        }];
        source.corner.as_mut().unwrap().coordinates = vec![1];
        let all_free = source.encode().unwrap();
        assert_eq!(
            serde_json::from_slice::<Value>(all_free.as_bytes()).unwrap()[4][1][5],
            json!(["commit", "0", "1", "0"])
        );
        source.claim_clocks = vec![ClaimClock::Commit {
            bound: u64::MAX,
            place: ClockPlace::Integer(0),
        }];
        assert!(source.encode().is_err());
    }

    fn envelope_document(
        optimization: super::super::LongRunOptimization,
        reading: ProbabilityLimitReading,
    ) -> GeneralLongRunDocument {
        use super::super::{
            ExactProbabilityValue, LongRunPolicyChoice, LongRunPolicyRow,
            LongRunProbabilityComponent, LongRunProbabilityDocument,
        };
        let state = key(&GeneralLongRunControl::Ready { held: true });
        GeneralLongRunDocument {
            certificate: LongRunProbabilityDocument {
                identity: super::super::ObligationIdentity::new(crate::fixture_node(1), None, 0),
                optimization,
                fairness: Vec::new(),
                predicate_states: vec![state.clone()],
                values: vec![ExactProbabilityValue {
                    state: state.clone(),
                    value: filament_exact::Rational::new(1_i64.into(), 1_i64.into()).unwrap(),
                }],
                components: vec![LongRunProbabilityComponent {
                    value: filament_exact::Rational::new(1_i64.into(), 1_i64.into()).unwrap(),
                    gain: filament_exact::Rational::new(1_i64.into(), 1_i64.into()).unwrap(),
                    bias: vec![ExactProbabilityValue {
                        state: state.clone(),
                        value: filament_exact::Rational::new(0_i64.into(), 1_i64.into()).unwrap(),
                    }],
                    policy: Some(vec![LongRunPolicyRow {
                        state,
                        choice: LongRunPolicyChoice::Deterministic(ProductAction::TerminalStutter),
                    }]),
                }],
            },
            unit: crate::fixture_node(2),
            scale: 2,
            reading,
            ranking: Vec::new(),
            policy: Vec::new(),
            conditional: None,
        }
    }

    #[trace("FR-920-AC-12", "FSpec-FR-725-AC-13")]
    #[test]
    fn general_envelope_round_trips_all_five_optimizations_and_directional_readings() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        for (optimization, reading, label) in [
            (
                LongRunOptimization::Minimum,
                ProbabilityLimitReading::Liminf,
                "minimum",
            ),
            (
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
                "maximum",
            ),
            (
                LongRunOptimization::Workload,
                ProbabilityLimitReading::Liminf,
                "workload",
            ),
            (
                LongRunOptimization::Workload,
                ProbabilityLimitReading::Limsup,
                "workload",
            ),
            (
                LongRunOptimization::WorkloadMinimum,
                ProbabilityLimitReading::Liminf,
                "workload-minimum",
            ),
            (
                LongRunOptimization::WorkloadMaximum,
                ProbabilityLimitReading::Limsup,
                "workload-maximum",
            ),
        ] {
            let expected = envelope_document(optimization, reading);
            let bytes =
                write_general_long_run_probability_certificate(&expected, limits(), &cancel)
                    .unwrap();
            assert_eq!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
                expected
            );
            let wire: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(wire["objective"]["optimization"], label);
            assert_eq!(
                wire["objective"]["timed"]["projection"],
                "region-corner-envelope/v1"
            );
            assert_eq!(wire["realization"], json!({"kind":"corner-limit/v1"}));
            super::super::tests::assert_backend_provider_schema(&bytes);
        }
    }

    #[trace("FR-920-AC-12", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_conditional_codec_preserves_roles_and_forbids_outer_component_recipes() {
        use super::super::{LongRunOptimization, ProbabilityConditional};
        let cancel = Cancel::new();
        let part = write_general_long_run_probability_certificate(
            &envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            ),
            limits(),
            &cancel,
        )
        .unwrap();
        for conditional in [
            ProbabilityConditional::Ratio {
                numerator: part.clone(),
                denominator: part.clone(),
            },
            ProbabilityConditional::Optimum {
                post: part.clone(),
                reset: part.clone(),
            },
            ProbabilityConditional::Vacuous,
        ] {
            let mut expected = envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            );
            expected.certificate.components.clear();
            if matches!(conditional, ProbabilityConditional::Vacuous) {
                expected.certificate.values.clear();
            }
            expected.conditional = Some(conditional);
            let bytes =
                write_general_long_run_probability_certificate(&expected, limits(), &cancel)
                    .unwrap();
            assert_eq!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
                expected
            );
            let wire: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(wire["kind"], "conditional");
            for member in ["components", "ranking", "policy", "realization"] {
                assert!(
                    wire.get(member).is_none(),
                    "outer conditional contains {member}"
                );
                let mut altered = wire.clone();
                altered[member] = if member == "realization" {
                    json!({"kind":"corner-limit/v1"})
                } else {
                    json!([])
                };
                assert!(read_general_long_run_probability_certificate(
                    &super::super::canonical(&altered, limits().bytes).unwrap(),
                    limits(),
                    &cancel
                )
                .is_err());
                altered[member] = Value::Null;
                let bytes = super::super::canonical(&altered, limits().bytes).unwrap();
                let mut meter = limits().accounting_meter(&cancel);
                assert!(
                    identity_with_budget(&bytes, limits(), &cancel, &mut meter, &mut 0).is_err(),
                    "a forbidden null {member} is still a present outer member"
                );
            }
            super::super::tests::assert_backend_provider_schema(&bytes);
            expected.certificate.components = envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            )
            .certificate
            .components;
            assert!(
                write_general_long_run_probability_certificate(&expected, limits(), &cancel)
                    .is_err()
            );
        }
    }

    #[trace("FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-13")]
    #[test]
    fn general_envelope_rejects_mixed_recipes_wrong_direction_and_policy_aliases() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        let bytes = write_general_long_run_probability_certificate(
            &envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            ),
            limits(),
            &cancel,
        )
        .unwrap();
        let original: Value = serde_json::from_slice(&bytes).unwrap();
        let edits: &[fn(&mut Value)] = &[
            |wire| wire["objective"]["timed"]["reading"] = json!("liminf"),
            |wire| wire["objective"]["timed"]["projection"] = json!("reset-position/v1"),
            |wire| wire["objective"]["timed"]["projection"] = json!("unknown"),
            |wire| {
                wire["objective"]["timed"]
                    .as_object_mut()
                    .unwrap()
                    .remove("projection");
            },
            |wire| wire["realization"] = json!({"kind":"fixed/v1"}),
            |wire| wire["realization"]["epsilon"] = json!("1/10"),
            |wire| wire["counter"] = json!(0),
            |wire| wire["clock_mask"] = json!([]),
            |wire| wire["components"][0]["policy"] = json!([]),
            |wire| {
                wire["components"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove("policy");
            },
            |wire| wire["components"][0]["policy"][0]["choice"] = json!(["free-delays", []]),
            |wire| {
                wire["objective"]["fairness"] =
                    json!([{"kind":"strong","operation":"A","granularity":"whole"}])
            },
        ];
        for edit in edits {
            let mut wire = original.clone();
            edit(&mut wire);
            let bytes = super::super::canonical(&wire, limits().bytes).unwrap();
            assert!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).is_err(),
                "admitted malformed envelope {wire}"
            );
        }
    }

    #[trace("FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-13")]
    #[test]
    fn general_decoder_preserves_the_callers_consumed_work_and_storage() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        let bytes = write_general_long_run_probability_certificate(
            &envelope_document(
                LongRunOptimization::Maximum,
                ProbabilityLimitReading::Limsup,
            ),
            limits(),
            &cancel,
        )
        .unwrap();
        let mut limits = limits();
        limits.accounting.work_units = 5;
        let scope = filament_exact::WorkScope::new(limits.accounting);
        let mut meter = scope.meter();
        meter
            .charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                    .work(filament_exact::Integer::from(4_u64)),
            )
            .unwrap();
        let mut storage = 17;
        assert!(matches!(
            read_with_budget(&bytes, limits, &cancel, &mut meter, &mut storage),
            Err(ProbabilityDocumentError::Accounting(_))
        ));
        assert_eq!(scope.consumed_work(), 4);
        assert_eq!(storage, 17);
        let mut meter = self::limits().accounting_meter(&cancel);
        let mut storage = self::limits().storage_bytes;
        assert!(matches!(
            read_with_budget(&bytes, self::limits(), &cancel, &mut meter, &mut storage),
            Err(ProbabilityDocumentError::Limit {
                limit: super::super::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
    }

    #[trace("FR-921-AC-33", "FR-920-AC-12", "FSpec-FR-725-AC-15")]
    #[test]
    fn general_identity_header_leaves_objective_and_numerical_rows_for_original_instancing() {
        use super::super::LongRunOptimization;
        let cancel = Cancel::new();
        let expected = envelope_document(
            LongRunOptimization::Maximum,
            ProbabilityLimitReading::Limsup,
        );
        let bytes =
            write_general_long_run_probability_certificate(&expected, limits(), &cancel).unwrap();
        let wire: Value = serde_json::from_slice(&bytes).unwrap();
        for edit in [
            (|wire: &mut Value| wire["values"][0]["value"] = json!({"not-a-rational":true}))
                as fn(&mut Value),
            |wire: &mut Value| wire["objective"] = json!(false),
        ] {
            let mut altered = wire.clone();
            edit(&mut altered);
            let bytes = super::super::canonical(&altered, limits().bytes).unwrap();
            let mut meter = limits().accounting_meter(&cancel);
            let mut storage = 0;
            assert_eq!(
                identity_with_budget(&bytes, limits(), &cancel, &mut meter, &mut storage).unwrap(),
                expected.certificate.identity
            );
            assert!(
                read_general_long_run_probability_certificate(&bytes, limits(), &cancel).is_err()
            );
        }
        let mut altered = wire;
        altered["invented_member"] = json!([]);
        let bytes = super::super::canonical(&altered, limits().bytes).unwrap();
        let mut meter = limits().accounting_meter(&cancel);
        assert!(identity_with_budget(&bytes, limits(), &cancel, &mut meter, &mut 0).is_err());
    }
}
