// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-485 "Replay": the strict reader of a `contract-counterexample`
//! state record.
//!
//! A record is read as a state record only when it satisfies every rule of
//! FR-485-AC-19. A record that does not is [`StateRecordRefusal`], and a
//! counterexample that holds one does not reproduce.

use fsl_eval::simulation::model::{ObjectShape, PopulationShape, StateRecordShape};
pub use fsl_eval::simulation::model::{ReadLink, ReadStateRecord};
use ix_trace_rs::implements;
use serde_json::Value as Json;

/// Why a record is no state record (FSpec FR-485-AC-19).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateRecordRefusal {
    /// The value is no FR-181 `record`, or its name is not the context's.
    Record,
    /// Fewer than `T` entries follow the object fields.
    TooFewMembers,
    /// A member is not of the right name.
    MemberName,
    /// A population is not a `map`, or an extent not a `set` of link records.
    MemberForm,
    /// A map key is not a `reference`.
    KeyNotReference,
    /// A map key repeats.
    KeyRepeated,
    /// Map keys are not in RFC 8785 byte order.
    KeyOrder,
    /// An object record is not named by the declaration-key text of its key's
    /// `object_type.original`.
    ObjectName,
    /// An object record's type is unknown to the reader.
    ObjectUnknown,
    /// An object record's fields are not its type's, in declared order.
    FieldOrder,
    /// An object is of a type its population does not cover.
    TypeNotCovered,
    /// A population holds more objects than its authored maximum.
    OverMaximum,
    /// A link end is no object of the state.
    LinkEnd,
}

fn bytes(value: &Json) -> Option<Vec<u8>> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX)).ok()
}

fn name_of(value: &Json) -> Option<&str> {
    value.get("name").and_then(Json::as_str)
}

fn member<'v>(
    entry: &'v Json,
    expected: &str,
    form: &str,
    elements: &str,
) -> Result<&'v Vec<Json>, StateRecordRefusal> {
    if name_of(entry) != Some(expected) {
        return Err(StateRecordRefusal::MemberName);
    }
    let value = entry.get("value").ok_or(StateRecordRefusal::MemberForm)?;
    if value.get("type").and_then(Json::as_str) != Some(form) {
        return Err(StateRecordRefusal::MemberForm);
    }
    value
        .get(elements)
        .and_then(Json::as_array)
        .ok_or(StateRecordRefusal::MemberForm)
}

/// The declaration-key text of a reference's `object_type.original`.
fn original_text(reference: &Json) -> Option<Vec<u8>> {
    bytes(reference.get("object_type")?.get("original")?)
}

fn read_population(
    shape: &PopulationShape,
    entries: &[Json],
    types: &[ObjectShape],
) -> Result<Vec<(Json, Json)>, StateRecordRefusal> {
    let mut previous: Option<Vec<u8>> = None;
    let mut read = Vec::with_capacity(entries.len());
    for entry in entries {
        let key = entry
            .get("key")
            .ok_or(StateRecordRefusal::KeyNotReference)?;
        if key.get("type").and_then(Json::as_str) != Some("reference") {
            return Err(StateRecordRefusal::KeyNotReference);
        }
        let key_bytes = bytes(key).ok_or(StateRecordRefusal::KeyNotReference)?;
        match previous.as_ref().map(|earlier| earlier.cmp(&key_bytes)) {
            Some(std::cmp::Ordering::Equal) => return Err(StateRecordRefusal::KeyRepeated),
            Some(std::cmp::Ordering::Greater) => return Err(StateRecordRefusal::KeyOrder),
            _ => {}
        }
        previous = Some(key_bytes);
        let record = entry.get("value").ok_or(StateRecordRefusal::ObjectName)?;
        let original = original_text(key).ok_or(StateRecordRefusal::ObjectName)?;
        let named = name_of(record).ok_or(StateRecordRefusal::ObjectName)?;
        if named.as_bytes() != original.as_slice() {
            return Err(StateRecordRefusal::ObjectName);
        }
        let known = types
            .iter()
            .find(|candidate| candidate.name == named)
            .ok_or(StateRecordRefusal::ObjectUnknown)?;
        if !shape.covers.iter().any(|covered| covered == named) {
            return Err(StateRecordRefusal::TypeNotCovered);
        }
        let fields = record
            .get("fields")
            .and_then(Json::as_array)
            .ok_or(StateRecordRefusal::FieldOrder)?;
        let written: Vec<Option<&str>> = fields.iter().map(name_of).collect();
        if written.len() != known.fields.len()
            || written
                .iter()
                .zip(&known.fields)
                .any(|(written, declared)| *written != Some(declared.as_str()))
        {
            return Err(StateRecordRefusal::FieldOrder);
        }
        read.push((key.clone(), record.clone()));
    }
    if shape
        .maximum
        .is_some_and(|maximum| u64::try_from(read.len()).map_or(true, |held| held > maximum))
    {
        return Err(StateRecordRefusal::OverMaximum);
    }
    Ok(read)
}

fn read_links(name: &str, elements: &[Json]) -> Result<Vec<ReadLink>, StateRecordRefusal> {
    elements
        .iter()
        .map(|link| {
            if link.get("type").and_then(Json::as_str) != Some("record")
                || name_of(link) != Some(name)
            {
                return Err(StateRecordRefusal::MemberForm);
            }
            let fields = link
                .get("fields")
                .and_then(Json::as_array)
                .ok_or(StateRecordRefusal::MemberForm)?;
            let end = |label: &str| {
                fields
                    .iter()
                    .find(|field| name_of(field) == Some(label))
                    .and_then(|field| field.get("value"))
                    .filter(|value| value.get("type").and_then(Json::as_str) == Some("reference"))
                    .cloned()
                    .ok_or(StateRecordRefusal::LinkEnd)
            };
            // An ordered end's position is an FR-181 `integer`.
            let position =
                |label: &str| match fields.iter().find(|field| name_of(field) == Some(label)) {
                    None => Ok(None),
                    Some(field) => field
                        .get("value")
                        .filter(|value| value.get("type").and_then(Json::as_str) == Some("integer"))
                        .and_then(|value| value.get("value"))
                        .and_then(Json::as_str)
                        .and_then(|text| text.parse::<u64>().ok().filter(|n| n.to_string() == text))
                        .map(Some)
                        .ok_or(StateRecordRefusal::MemberForm),
                };
            Ok(ReadLink {
                source: end("source")?,
                target: end("target")?,
                source_position: position("source_position")?,
                target_position: position("target_position")?,
            })
        })
        .collect()
}

/// Read `record` as the state record of `shape`.
///
/// # Errors
///
/// The first rule of FSpec FR-485-AC-19 the record breaks.
#[implements("FSpec-FR-485-AC-19")]
pub fn read_state_record(
    record: &Json,
    shape: &StateRecordShape,
) -> Result<ReadStateRecord, StateRecordRefusal> {
    if record.get("type").and_then(Json::as_str) != Some("record")
        || name_of(record) != Some(shape.context.as_str())
    {
        return Err(StateRecordRefusal::Record);
    }
    let fields = record
        .get("fields")
        .and_then(Json::as_array)
        .ok_or(StateRecordRefusal::Record)?;
    let members = shape.populations.len() + shape.relationships.len();
    let first = fields
        .len()
        .checked_sub(members)
        .ok_or(StateRecordRefusal::TooFewMembers)?;
    let (first_part, tail) = fields.split_at(first);
    let (population_entries, link_entries) = tail.split_at(shape.populations.len());
    let populations = shape
        .populations
        .iter()
        .zip(population_entries)
        .map(|(population, entry)| {
            let entries = member(entry, &population.name, "map", "entries")?;
            read_population(population, entries, &shape.types)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let links = shape
        .relationships
        .iter()
        .zip(link_entries)
        .map(|(relationship, entry)| {
            let elements = member(entry, relationship, "set", "elements")?;
            read_links(relationship, elements)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let held: Vec<Vec<u8>> = populations
        .iter()
        .flatten()
        .filter_map(|(key, _)| bytes(key))
        .collect();
    let is_held = |end: &Json| bytes(end).is_some_and(|end| held.contains(&end));
    if links
        .iter()
        .flatten()
        .any(|link| !is_held(&link.source) || !is_held(&link.target))
    {
        return Err(StateRecordRefusal::LinkEnd);
    }
    Ok(ReadStateRecord {
        first_part: first_part.to_vec(),
        populations,
        links,
    })
}
