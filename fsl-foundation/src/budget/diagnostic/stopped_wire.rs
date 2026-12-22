// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286's common stop record as a diagnostic cause. One closed shape covers
//! every value, storage, search, live-frame, input, deadline and cancellation
//! stop; a field with no applicable value is `null`, never omitted.

use alloc::string::String;
use alloc::vec::Vec;
use filament_exact::Needed;
use ix_trace_rs::implements;
use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::scalar_wire::U64String;
use crate::stop_record::{StopCause, StopNeeded, StopUnit};

/// The wire spelling of how much was needed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum NeededKind {
    Exact,
    AtLeast,
    Unrepresentable,
}

impl NeededKind {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Exact => "exact",
            Self::AtLeast => "at-least",
            Self::Unrepresentable => "unrepresentable",
        }
    }

    fn from_code(code: &str) -> Option<Self> {
        match code {
            "exact" => Some(Self::Exact),
            "at-least" => Some(Self::AtLeast),
            "unrepresentable" => Some(Self::Unrepresentable),
            _ => None,
        }
    }
}

const UNITS: [StopUnit; 9] = [
    StopUnit::Bits,
    StopUnit::Digits,
    StopUnit::Places,
    StopUnit::Bytes,
    StopUnit::Scalars,
    StopUnit::Edges,
    StopUnit::Occurrences,
    StopUnit::Frames,
    StopUnit::Count,
];

/// One needed amount: its kind, its amount (absent when unrepresentable) and
/// its unit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct NeededWire {
    kind: NeededKind,
    amount: Option<u64>,
    unit: StopUnit,
}

impl From<StopNeeded> for NeededWire {
    fn from(needed: StopNeeded) -> Self {
        let (kind, amount) = match needed.amount {
            Needed::Exact(amount) => (NeededKind::Exact, Some(amount)),
            Needed::AtLeast(amount) => (NeededKind::AtLeast, Some(amount)),
            Needed::Unrepresentable => (NeededKind::Unrepresentable, None),
        };
        Self {
            kind,
            amount,
            unit: needed.unit,
        }
    }
}

impl Serialize for NeededWire {
    #[implements("FR-286-AC-5")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut fields = serializer.serialize_struct("StopNeeded", 3)?;
        fields.serialize_field("kind", self.kind.as_str())?;
        fields.serialize_field("amount", &self.amount.map(U64String))?;
        fields.serialize_field("unit", self.unit.as_str())?;
        fields.end()
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawNeeded {
    kind: String,
    amount: Option<U64String>,
    unit: String,
}

impl<'de> Deserialize<'de> for NeededWire {
    #[implements("FR-286-AC-5")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let raw = RawNeeded::deserialize(decoder)?;
        let kind = NeededKind::from_code(&raw.kind)
            .ok_or_else(|| serde::de::Error::custom("unknown needed kind"))?;
        let unit = UNITS
            .into_iter()
            .find(|unit| unit.as_str() == raw.unit)
            .ok_or_else(|| serde::de::Error::custom("unknown needed unit"))?;
        match (kind, raw.amount) {
            (NeededKind::Unrepresentable, None) => Ok(Self {
                kind,
                amount: None,
                unit,
            }),
            (NeededKind::Exact | NeededKind::AtLeast, Some(amount)) => Ok(Self {
                kind,
                amount: Some(amount.0),
                unit,
            }),
            _ => Err(serde::de::Error::custom(
                "needed amount disagrees with its kind",
            )),
        }
    }
}

/// One frame of the call stack: the callee and where it was called.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, bound(deserialize = "Where: Deserialize<'de>"))]
pub(super) struct FrameWire<Where> {
    callee: String,
    location: Option<Where>,
}

/// The route's own search position.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PositionWire {
    kind: String,
    index: U64String,
}

/// The owned, read form of the portable stop record.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(
    deny_unknown_fields,
    bound(
        deserialize = "Where: Deserialize<'de>",
        serialize = "Where: Serialize"
    )
)]
pub(super) struct StoppedWire<Where> {
    cause: String,
    setting: Option<String>,
    bound: Option<U64String>,
    needed: Option<NeededWire>,
    location: Option<Where>,
    call_stack: Option<Vec<FrameWire<Where>>>,
    position: Option<PositionWire>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    steps: Option<U64String>,
}

impl<Where> StoppedWire<Where> {
    /// Whether the record is a closed, self-consistent stop record.
    #[implements("FR-286-AC-5")]
    pub(super) fn is_valid(&self) -> bool {
        let Some(cause) = StopCause::from_code(&self.cause) else {
            return false;
        };
        match cause {
            StopCause::Cancelled => self.setting.is_none() && self.bound.is_none(),
            StopCause::Deadline => self.bound.is_none(),
            StopCause::ValueLimit
            | StopCause::StorageLimit
            | StopCause::SearchLimit
            | StopCause::LiveFrames
            | StopCause::InputLimit => {
                self.setting.as_deref().is_some_and(|name| !name.is_empty()) && self.bound.is_some()
            }
        }
    }

    /// The text this record retains beyond its inline size.
    pub(super) fn retained_text_bytes(&self) -> u128 {
        let text = |text: &str| u128::try_from(text.len()).unwrap_or(u128::MAX);
        let frames = self.call_stack.as_ref().map_or(0, |frames| {
            frames
                .iter()
                .map(|frame| text(&frame.callee))
                .fold(0_u128, u128::saturating_add)
        });
        text(&self.cause)
            .saturating_add(self.setting.as_deref().map_or(0, text))
            .saturating_add(self.position.as_ref().map_or(0, |at| text(&at.kind)))
            .saturating_add(frames)
    }

    /// The borrowed source points this record carries.
    pub(super) fn points(&self) -> impl Iterator<Item = &Where> {
        self.location.iter().chain(
            self.call_stack
                .iter()
                .flatten()
                .filter_map(|frame| frame.location.as_ref()),
        )
    }
}

/// The borrowed, written form of the canonical stop record.
pub(super) struct StoppedRef<'a, Where> {
    pub(super) record: &'a crate::stop_record::StopRecord,
    pub(super) at: Option<&'a Where>,
}

enum StoppedLocationRef<'a, Where> {
    Diagnostic(&'a Where),
    Record(&'a filament_exact::Location),
}

impl<Where: Serialize> Serialize for StoppedLocationRef<'_, Where> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Diagnostic(location) => location.serialize(serializer),
            Self::Record(location) => location.serialize(serializer),
        }
    }
}

impl<Where: Serialize> Serialize for StoppedRef<'_, Where> {
    #[implements("FR-286-AC-5")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let record = self.record;
        let mut fields = serializer.serialize_struct("DiagnosticStopped", 9)?;
        fields.serialize_field("type", "stopped")?;
        fields.serialize_field("cause", record.cause.as_str())?;
        fields.serialize_field("setting", &record.setting)?;
        fields.serialize_field("bound", &record.bound.map(U64String))?;
        fields.serialize_field("needed", &record.needed.map(NeededWire::from))?;
        let location = match (self.at, record.location.as_ref()) {
            (Some(location), _) => Some(StoppedLocationRef::Diagnostic(location)),
            (None, Some(location)) => Some(StoppedLocationRef::Record(location)),
            (None, None) => None,
        };
        fields.serialize_field("location", &location)?;
        let call_stack = record
            .call_stack
            .iter()
            .map(|frame| FrameWire {
                callee: frame.callee.clone(),
                location: frame.location.as_ref(),
            })
            .collect::<Vec<_>>();
        fields.serialize_field("call_stack", &Some(call_stack))?;
        let position = record.position.map(|position| PositionWire {
            kind: position.kind.to_owned(),
            index: U64String(position.index),
        });
        fields.serialize_field("position", &position)?;
        fields.serialize_field("steps", &record.steps.map(U64String))?;
        fields.end()
    }
}
