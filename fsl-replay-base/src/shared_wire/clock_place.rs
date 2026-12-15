// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-418 direct source argument vocabulary shared by both certificate readers.

use ix_trace_rs::implements;

pub(crate) const PLACE: [&str; 4] = ["type", "object", "field", "path"];
pub(crate) const FIELD: [&str; 2] = ["package", "node"];
pub(crate) const REFERENCE: [&str; 2] = ["type", "place_id"];

/// The first selector must name a field. The checker binds its name to the declaration.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-418-AC-23")]
pub(crate) fn selector(index: usize, kind: &str) -> Option<&'static str> {
    match kind {
        "field" => Some("name"),
        "union" if index != 0 => Some("case"),
        "slot" if index != 0 => Some("index"),
        _ => None,
    }
}

/// Slot spelling is independent of the host's integer width.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-418-AC-23")]
pub(crate) fn valid_text(member: &str, text: &str) -> bool {
    !text.is_empty()
        && (member != "index"
            || text == "0"
            || (!text.starts_with('0') && text.bytes().all(|b| b.is_ascii_digit())))
}
