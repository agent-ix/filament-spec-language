// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-426 send record and interval entry fields, shared by projection and read.

use ix_trace_rs::implements;

use super::shape::{Field, Kind};
use super::{encoded, IdentityProjection, IdentityValue, SendEntryIdentity, SendRecord};

pub(super) const SEND_TAG: &str = "send-record";
const CHANNEL: Field = Field::required("channel", Kind::Text);
const PAYLOAD: Field = Field::required("payload", Kind::Typed);
const OUTCOME: Field = Field::required("outcome", Kind::Outcome);
const DISPLACED: Field = Field::required("displaced", Kind::Displaced);
const COUNT: Field = Field::required("count", Kind::Ordinal);
const ENTRIES: Field = Field::required("entries", Kind::Entries);
const PENDING: Field = Field::required("pending", Kind::Ordinal);

pub(super) const ENTRY_FIELDS: &[Field; 2] = &[OUTCOME, DISPLACED];
const ORDINARY_FIELDS: &[Field; 4] = &[CHANNEL, PAYLOAD, OUTCOME, DISPLACED];
const INTERVAL_FIELDS: &[Field; 5] = &[CHANNEL, PAYLOAD, COUNT, ENTRIES, PENDING];

#[implements("FR-941-AC-10")]
pub(super) fn send_fields(interval: bool) -> &'static [Field] {
    if interval {
        INTERVAL_FIELDS
    } else {
        ORDINARY_FIELDS
    }
}

impl IdentityProjection for SendEntryIdentity<'_> {
    const TAG: Option<&'static str> = None;
    #[implements("FR-941-AC-10")]
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        let [outcome, displaced] = ENTRY_FIELDS;
        emit(outcome.name, IdentityValue::Text(self.outcome.text()))?;
        emit(displaced.name, encoded(self.displaced))
    }
}

impl IdentityProjection for SendRecord {
    const TAG: Option<&'static str> = Some(SEND_TAG);
    #[implements("FR-941-AC-10")]
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit(CHANNEL.name, IdentityValue::Text(&self.channel))?;
        emit(PAYLOAD.name, IdentityValue::Tree(&self.payload))?;
        if let Some(interval) = &self.interval {
            emit(COUNT.name, IdentityValue::Ordinal(interval.count))?;
            emit(
                ENTRIES.name,
                IdentityValue::Entries(&interval.outcomes, &interval.displacements),
            )?;
            emit(PENDING.name, IdentityValue::Ordinal(interval.pending))?;
        } else {
            emit(OUTCOME.name, IdentityValue::Text(self.outcome.text()))?;
            emit(DISPLACED.name, encoded(self.displaced.as_ref()))?;
        }
        Ok(())
    }
}
