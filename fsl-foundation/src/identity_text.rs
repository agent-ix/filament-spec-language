// SPDX-License-Identifier: AGPL-3.0-or-later
//! Text spellings of the structural identities a wire names: a node, a
//! unit, a universe, an effective declaration and a variant. Each is the
//! compact JSON of its components, read back through the same shape, so a
//! wire string member carries one identity without a digest or a hex
//! spelling.
//!
//! Every spelling is written and read under the caller's [`WireLimits`]. A
//! reader returns `Ok(None)` for a spelling that is not an identity and
//! `Err(Stop)` when a bound or the cancel stopped it first: a stop is never
//! the answer "not an identity".

use crate::node_wire::{discard_node_json, node_key_from_json, node_key_to_json};
use alloc::{borrow::ToOwned, format, string::String, vec::Vec};
use filament_exact::{
    Bounds, EffectiveId, Integer, NodeKey, OriginalDeclarationKey, Stop, StorageBudget, UnitId,
    UniverseId, VariantId,
};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

/// The bounds and storage owner a wire spelling is written or read under.
#[derive(Clone, Copy)]
pub struct WireLimits<'a> {
    /// The value limits and the cancel.
    pub bounds: &'a Bounds,
    /// The owner every constructed identity reserves its storage from.
    pub storage: &'a StorageBudget,
}

impl<'a> WireLimits<'a> {
    /// Read and write under `bounds`, reserving from `storage`.
    #[must_use]
    pub fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self { bounds, storage }
    }

    /// The canonical decimal spelling of `value`.
    ///
    /// # Errors
    /// The kernel stop when the value or its spelling exceeds a bound.
    pub fn integer_text(&self, value: &Integer) -> Result<String, Stop> {
        Ok(value
            .to_decimal_text(self.bounds, self.storage)?
            .as_str()
            .to_owned())
    }

    /// The integer a canonical decimal `text` spells, `None` when `text` is
    /// not a canonical integer spelling.
    ///
    /// # Errors
    /// The kernel stop when a bound or the cancel stopped the parse.
    pub fn parse_integer(&self, text: &str) -> Result<Option<Integer>, Stop> {
        settle(Integer::parse_canonical(text, self.bounds, self.storage))
    }
}

/// A kernel refusal of the spelling is "not an identity"; every other stop is
/// a stop.
pub(crate) fn settle<T>(result: Result<T, Stop>) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// A unit spelling read back: a declared unit names its node, which only the
/// admitted unit table can turn into an identity; a compound unit is built.
pub enum UnitSpelling {
    /// The declared unit whose node this is.
    Declared(NodeKey),
    /// The compound unit its terms spell.
    Compound(UnitId),
}

fn node_json(node: &NodeKey, w: &WireLimits<'_>) -> Result<Value, Stop> {
    node_key_to_json(node, w.bounds, w.storage)
}

fn node_of(value: &Value, w: &WireLimits<'_>) -> Result<Option<NodeKey>, Stop> {
    settle(node_key_from_json(value, w.bounds, w.storage))
}

fn written(value: Value) -> Option<String> {
    let text = serde_json::to_string(&value).ok();
    discard_node_json(value);
    text
}

fn parsed(text: &str) -> Option<Value> {
    serde_json::from_str(text).ok()
}

fn member<'v>(object: &'v Map<String, Value>, name: &str) -> Option<&'v Value> {
    object.get(name)
}

/// A node as its compact JSON object.
///
/// # Errors
/// The kernel stop when the node or its spelling exceeds a bound.
pub fn node_text(node: &NodeKey, w: &WireLimits<'_>) -> Result<String, Stop> {
    Ok(
        crate::node_wire::node_key_to_text(node, w.bounds, w.storage)?
            .as_str()
            .into(),
    )
}

/// A node's spelling for a message, which has no caller bounds to spell it
/// under: the node was admitted within the published value limits, and one
/// that is not spellable within them is named by its ordinal.
#[implements("FR-259-AC-7")]
#[must_use]
pub fn node_for_message(node: &NodeKey) -> String {
    let bounds = filament_exact::Bounds::new(
        crate::setting::default_value_limits(),
        filament_exact::Cancel::new(),
    );
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
    node_text(node, &WireLimits::new(&bounds, &storage))
        .unwrap_or_else(|_| format!("ordinal {}", node.ordinal()))
}

/// The node `text` spells.
///
/// # Errors
/// The kernel stop when a bound or the cancel stopped the read.
pub fn node_from_text(text: &str, w: &WireLimits<'_>) -> Result<Option<NodeKey>, Stop> {
    settle(crate::node_wire::node_key_from_text(
        text, w.bounds, w.storage,
    ))
}

/// A unit identity: a declared unit's node, or a compound unit's terms.
///
/// # Errors
/// The kernel stop when a part or its spelling exceeds a bound.
pub fn unit_text(unit: &UnitId, w: &WireLimits<'_>) -> Result<Option<String>, Stop> {
    if let Some(node) = unit.declared_key() {
        return Ok(written(json!({ "declared": node_json(node, w)? })));
    }
    let Some(terms) = unit.compound_terms() else {
        return Ok(None);
    };
    let mut spelled = Vec::with_capacity(terms.len());
    for (node, exponent) in terms {
        spelled.push(json!({
            "node": node_json(node, w)?,
            "exponent": w.integer_text(exponent)?,
        }));
    }
    Ok(written(json!({ "compound": spelled })))
}

/// The unit identity `text` spells.
///
/// # Errors
/// The kernel stop when a bound or the cancel stopped the read.
pub fn unit_from_text(text: &str, w: &WireLimits<'_>) -> Result<Option<UnitSpelling>, Stop> {
    let Some(value) = parsed(text) else {
        return Ok(None);
    };
    let Some(object) = value.as_object() else {
        return Ok(None);
    };
    if object.len() != 1 {
        return Ok(None);
    }
    if let Some(declared) = member(object, "declared") {
        return Ok(node_of(declared, w)?.map(UnitSpelling::Declared));
    }
    let Some(items) = member(object, "compound").and_then(Value::as_array) else {
        return Ok(None);
    };
    let mut terms = Vec::new();
    for term in items {
        let Some(term) = term.as_object() else {
            return Ok(None);
        };
        if term.len() != 2 {
            return Ok(None);
        }
        let Some(node) = member(term, "node")
            .map(|node| node_of(node, w))
            .transpose()?
            .flatten()
        else {
            return Ok(None);
        };
        let Some(exponent) = member(term, "exponent").and_then(Value::as_str) else {
            return Ok(None);
        };
        let Some(exponent) = w.parse_integer(exponent)? else {
            return Ok(None);
        };
        terms.push((node, exponent));
    }
    Ok(
        settle(UnitId::from_compound_terms(terms, w.bounds, w.storage))?
            .map(UnitSpelling::Compound),
    )
}

/// A universe identity: its root type's node.
///
/// # Errors
/// The kernel stop when the node or its spelling exceeds a bound.
pub fn universe_text(universe: &UniverseId, w: &WireLimits<'_>) -> Result<String, Stop> {
    node_text(universe.root_type(), w)
}

/// The universe identity `text` spells.
///
/// # Errors
/// The kernel stop when a bound or the cancel stopped the read.
pub fn universe_from_text(text: &str, w: &WireLimits<'_>) -> Result<Option<UniverseId>, Stop> {
    match node_from_text(text, w)? {
        Some(node) => settle(UniverseId::construct(node, w.bounds, w.storage)),
        None => Ok(None),
    }
}

/// A checked occurrence for a message: its node, role and ordinal.
#[must_use]
pub fn occurrence_for_message(key: &filament_semantic_value::provenance::OccurrenceKey) -> String {
    format!(
        "{} {}/{}",
        node_for_message(key.node()),
        key.origin().role().as_str(),
        key.origin().ordinal()
    )
}

/// An effective declaration identity: its owner chain, root type first.
#[must_use]
pub fn effective_text(id: &EffectiveId) -> Option<String> {
    let chain: Vec<Value> = id
        .owner_chain()
        .iter()
        .map(|original| json!({ "package": original.package(), "node": original.node() }))
        .collect();
    written(Value::Array(chain))
}

/// The effective declaration identity `text` spells.
///
/// # Errors
/// The kernel stop when a bound or the cancel stopped the read.
#[implements("NFR-011-AC-4")]
pub fn effective_from_text(text: &str, w: &WireLimits<'_>) -> Result<Option<EffectiveId>, Stop> {
    let Some(value) = parsed(text) else {
        return Ok(None);
    };
    let Some(items) = value.as_array() else {
        return Ok(None);
    };
    let links = items.iter().map(|original| {
        let original = original
            .as_object()
            .filter(|original| original.len() == 2)
            .ok_or(Unread::NotAnIdentity)?;
        let (Some(package), Some(node)) = (
            member(original, "package").and_then(Value::as_str),
            member(original, "node").and_then(Value::as_str),
        ) else {
            return Err(Unread::NotAnIdentity);
        };
        OriginalDeclarationKey::construct(package.into(), node.into(), w.bounds, w.storage)
            .map_err(Unread::from)
    });
    match EffectiveId::from_chain(links, w.bounds, w.storage) {
        Ok(id) => Ok(id),
        Err(Unread::NotAnIdentity) => Ok(None),
        Err(Unread::Stopped(stop)) => settle(Err(stop)),
    }
}

/// Why a spelled owner chain gave no identity.
enum Unread {
    /// A link is not a declaration key.
    NotAnIdentity,
    /// The kernel refused or stopped a link.
    Stopped(Stop),
}

impl From<Stop> for Unread {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A variant identity: its owner declaration node and case name.
///
/// # Errors
/// The kernel stop when the owner or its spelling exceeds a bound.
pub fn variant_text(variant: &VariantId, w: &WireLimits<'_>) -> Result<Option<String>, Stop> {
    Ok(written(
        json!({ "owner": node_json(variant.owner(), w)?, "case": variant.case() }),
    ))
}

/// The variant identity `text` spells.
///
/// # Errors
/// The kernel stop when a bound or the cancel stopped the read.
pub fn variant_from_text(text: &str, w: &WireLimits<'_>) -> Result<Option<VariantId>, Stop> {
    let Some(value) = parsed(text) else {
        return Ok(None);
    };
    let Some(object) = value.as_object() else {
        return Ok(None);
    };
    if object.len() != 2 {
        return Ok(None);
    }
    let Some(owner) = member(object, "owner")
        .map(|owner| node_of(owner, w))
        .transpose()?
        .flatten()
    else {
        return Ok(None);
    };
    let Some(case) = member(object, "case").and_then(Value::as_str) else {
        return Ok(None);
    };
    settle(VariantId::construct(
        owner,
        case.into(),
        w.bounds,
        w.storage,
    ))
}

/// Run `check` under the fixed, finite limits of a read-time shape check.
///
/// A serde `Deserialize` impl has no caller context to take bounds from. The
/// shape check it makes only parses identity spellings, so it runs under these
/// limits and a private storage owner, never unbounded.
pub(crate) fn with_shape_limits<T>(check: impl FnOnce(&WireLimits<'_>) -> T) -> T {
    use filament_exact::{Cancel, StorageClass, ValueLimits};
    let bounds = Bounds::new(
        ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            scale_expansion: 1 << 16,
            text_input_bytes: 1 << 20,
            text_scalars: 1 << 20,
            normalized_scalars: 1 << 20,
            unit_edges: 1 << 10,
            value_occurrences: 1 << 20,
        },
        Cancel::new(),
    );
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    check(&WireLimits::new(&bounds, &storage))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// The bytes allocated to read an identity of `links` declarations.
    fn bytes_to_read(links: usize) -> u64 {
        let link = |level| json!({"package": "p", "node": format!("n{level:06}")});
        let text = Value::Array((0..links).map(link).collect()).to_string();
        with_shape_limits(|w| {
            let mut read = None;
            let measured = allocation_counter::measure(|| {
                read = effective_from_text(&text, w).ok().flatten();
            });
            assert_eq!(read.expect("the chain reads").owner_chain().len(), links);
            measured.bytes_total
        })
    }

    #[trace("NFR-011-AC-4")]
    #[test]
    fn reading_an_owner_chain_from_text_allocates_in_proportion_to_its_length() {
        let _ = allocation_counter::measure(|| {});
        let (short, long) = (bytes_to_read(256), bytes_to_read(1024));
        assert!(long < 6 * short, "{short} bytes became {long}");
    }
}
