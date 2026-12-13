// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_exact::CollectionKind;

/// The collection kind a value form's single tag names: `sequence`, `set`,
/// `bag` or `ordered-set` (FR-106 "Document forms"), or `None` for any other
/// tag.
#[must_use]
#[ix_trace_rs::string_edge]
pub fn collection_kind_of_tag(tag: &str) -> Option<CollectionKind> {
    match tag {
        "sequence" => Some(CollectionKind::Sequence),
        "set" => Some(CollectionKind::Set),
        "bag" => Some(CollectionKind::Bag),
        "ordered-set" => Some(CollectionKind::OrderedSet),
        _ => None,
    }
}

/// The wire tag of a collection kind: the inverse of
/// [`collection_kind_of_tag`].
#[must_use]
pub fn collection_tag(kind: CollectionKind) -> &'static str {
    match kind {
        CollectionKind::Sequence => "sequence",
        CollectionKind::Set => "set",
        CollectionKind::Bag => "bag",
        CollectionKind::OrderedSet => "ordered-set",
    }
}
