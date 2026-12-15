// SPDX-License-Identifier: AGPL-3.0-or-later
//! Context-free certificate source arguments. Object identities have already
//! passed the transition reader's nonempty lowercase-hex and UTF-8 checks.

use super::{
    array, child, count, member_str, object, refuse, text, typed_value, Value, WireDefect,
    WireDefectKind,
};
use crate::shared_wire::clock_place::{selector, valid_text, FIELD, PLACE, REFERENCE};
use ix_trace_rs::implements;

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-418-AC-23")]
pub(in crate::shared_wire::transition) fn argument(
    value: &Value,
    at: &str,
) -> Result<(), WireDefect> {
    match member_str(value, "type") {
        Some("clock_reference") => {
            let map = object(value, at, &REFERENCE, &[])?;
            return text(&map["place_id"], &child(at, "place_id")).map(drop);
        }
        Some("clock_place") => {}
        _ => return typed_value(value, at),
    }
    let place = object(value, at, &PLACE, &[])?;
    let owner = child(at, "object");
    if member_str(&place["object"], "type") != Some("reference") {
        return refuse(&child(&owner, "type"), WireDefectKind::UnknownVariant);
    }
    typed_value(&place["object"], &owner)?;
    owner_keys(&place["object"], &owner)?;
    let field_at = child(at, "field");
    let field = object(&place["field"], &field_at, &FIELD, &[])?;
    for name in FIELD {
        text(&field[name], &child(&field_at, name))?;
    }
    let path_at = child(at, "path");
    let steps = array(&place["path"], &path_at)?;
    if steps.is_empty() {
        return refuse(&path_at, WireDefectKind::Invalid);
    }
    for (index, step) in steps.iter().enumerate() {
        let step_at = child(&path_at, index);
        let Some(name) = member_str(step, "type").and_then(|kind| selector(index, kind)) else {
            return refuse(&child(&step_at, "type"), WireDefectKind::UnknownVariant);
        };
        let map = object(step, &step_at, &["type", name], &[])?;
        let at = child(&step_at, name);
        if !valid_text(name, &text(&map[name], &at)?) {
            return refuse(&at, WireDefectKind::Invalid);
        }
    }
    Ok(())
}

/// The general model reader leaves node segments and original-key content
/// to its caller. A clock owner carries a checked-package-v2 NodeId.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-418-AC-23")]
fn owner_keys(owner: &Value, at: &str) -> Result<(), WireDefect> {
    let path_at = child(at, "universe/path");
    let path = array(&owner["universe"]["path"], &path_at)?;
    if path.is_empty() {
        return refuse(&path_at, WireDefectKind::Invalid);
    }
    for (index, segment) in path.iter().enumerate() {
        if segment.is_string() {
            continue;
        }
        let name = if segment.get("operand").is_some() {
            "operand"
        } else {
            "node"
        };
        let at = child(&path_at, index);
        let entry = object(segment, &at, &[name], &[])?;
        count(&entry[name], &child(&at, name))?;
    }
    let mut effective = &owner["object_type"];
    let mut key_at = child(at, "object_type");
    while !effective.is_null() {
        for name in FIELD {
            if effective["original"][name] == "" {
                return refuse(
                    &child(&child(&key_at, "original"), name),
                    WireDefectKind::Invalid,
                );
            }
        }
        effective = &effective["owner_effective_type"];
        key_at.push_str("/owner_effective_type");
    }
    Ok(())
}
