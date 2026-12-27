// SPDX-License-Identifier: AGPL-3.0-or-later
//! The tagged diagnostic's projection of FR-286's common stop.

use alloc::string::String;
use filament_exact::DecodedStopRecord;
use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::stop_record::{engine_position, portable_setting, wire_at, StopRecord};

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub(super) struct StoppedWire<Where>(DecodedStopRecord<Where>);

impl<'de, Where: Deserialize<'de>> Deserialize<'de> for StoppedWire<Where> {
    #[implements("FR-286-AC-5")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        DecodedStopRecord::decode(decoder, portable_setting, engine_position).map(Self)
    }
}

impl<Where> StoppedWire<Where> {
    /// The text this record retains beyond its inline size.
    pub(super) fn retained_text_bytes(&self) -> u128 {
        let text = |text: &str| u128::try_from(text.len()).unwrap_or(u128::MAX);
        let frames = self.0.call_stack().unwrap_or_default();
        text(self.0.cause().as_str())
            .saturating_add(self.0.setting().map_or(0, text))
            .saturating_add(self.0.position().map_or(0, |at| text(at.kind)))
            .saturating_add(
                frames
                    .iter()
                    .map(|frame| text(&frame.callee))
                    .fold(0, u128::saturating_add),
            )
    }

    /// The borrowed source points this record carries.
    pub(super) fn points(&self) -> impl Iterator<Item = &Where> {
        self.0.location().into_iter().chain(
            self.0
                .call_stack()
                .unwrap_or_default()
                .iter()
                .filter_map(|frame| frame.location.as_ref()),
        )
    }
}

/// The diagnostic tag and its caller-supplied source point.
pub(super) struct StoppedRef<'a, Where> {
    pub(super) record: &'a StopRecord,
    pub(super) at: Option<&'a Where>,
}

impl<Where: Serialize> Serialize for StoppedRef<'_, Where> {
    #[implements("FR-286-AC-5")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut members = wire_at(self.record, self.at).map_err(serde::ser::Error::custom)?;
        members.insert(
            String::from("type"),
            serde_json::Value::String(String::from("stopped")),
        );
        members.serialize(serializer)
    }
}
