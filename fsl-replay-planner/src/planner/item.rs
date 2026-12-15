// SPDX-License-Identifier: AGPL-3.0-or-later
//! `planner::read_premise_item` (FSL FR-529): the strict reader of a premise's
//! FR-331 request item. It reads exactly the slot-key members of FSpec FR-492
//! "Slot key" (subject, claim, kind, `item_kind`, fairness, `stutter_closure`,
//! `correspondence`, `premises`, extent classification) and the item's
//! `request_index`; a member that is not a slot-key member (limits,
//! candidates, options, ...) is skipped, and a malformed slot-key member is
//! refused.

use ix_trace_rs::implements;
use serde_json::Value;

use super::json::{count, object, require, string, Fault};
use super::key::{read_item_key, ItemKey};
use fsl_replay_base::proof_result::child;

/// A premise's request item as read: its slot key, its position in the
/// request and, for a `bounded` extent, the substituted bounds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PremiseItem {
    /// The slot key the item has.
    pub key: ItemKey,
    /// The item's `request_index`, the join key of its result entry.
    pub request_index: u64,
    /// The `ProofBound`s of a `bounded` extent, in order, as written; empty
    /// for an `unbounded` extent.
    pub bounds: Vec<Value>,
}

/// Read a premise's FR-331 request item.
///
/// # Errors
///
/// [`Fault`] with the member's RFC 6901 pointer relative to `item`:
/// `wrong-value-kind` for a member of the wrong JSON kind,
/// `missing-member` for an absent slot-key member and `invalid-value` for a
/// slot-key member outside its domain, including a `temporal`,
/// `correspondence` or `premises` member on an item of another kind.
#[ix_trace_rs::string_edge]
pub fn read_premise_item(item: &Value) -> Result<PremiseItem, Fault> {
    let members = object(item, "")?;
    let request_index = count(require(members, "request_index", "")?, "/request_index")?;
    let key = read_item_key(members, "")?;
    let extent_pointer = child("", "extent");
    let extent = object(require(members, "extent", "")?, &extent_pointer)?;
    let bounds = match extent.get("bounds") {
        None => Vec::new(),
        Some(bounds) => {
            let pointer = child(&extent_pointer, "bounds");
            let class = string(
                require(extent, "classification", &extent_pointer)?,
                &child(&extent_pointer, "classification"),
            )?;
            if class != "bounded" {
                return Err(Fault::invalid(pointer));
            }
            super::json::array(bounds, &pointer)?.clone()
        }
    };
    Ok(PremiseItem {
        key,
        request_index,
        bounds,
    })
}

/// Bind FR-331 state-search options at the request/result join. Options
/// themselves never become part of FR-492's slot key.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-75", "FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
pub(super) fn bind_search(
    request: &Value,
    item: &PremiseItem,
    entry: &super::entry::ResultEntry,
    pointer: &str,
) -> Result<(), Fault> {
    use super::key::{ClaimKind, TemporalItemKind};
    use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    let eligible = match item.key.kind {
        ClaimKind::GlobalConformance => item.key.temporal.is_some(),
        ClaimKind::TemporalSatisfaction => item
            .key
            .temporal
            .as_ref()
            .is_some_and(|key| key.item_kind != TemporalItemKind::TimeLockFreedom),
        // A supplied pair alone cannot establish that the selected declaration
        // is a state invariant. Native command selection retains that owner.
        _ => false,
    };
    let bad_option = |name| Fault::invalid(child(&child(pointer, "request"), name));
    let bad_result = || Fault::invalid(child(&child(pointer, "result"), "cause"));
    let fingerprint = request.get("fingerprint");
    if let Some(option) = fingerprint {
        if !eligible
            || !option.as_object().is_some_and(|object| object.len() == 2)
            || !matches!(option["bits"].as_u64(), Some(64 | 128))
            || !option["seed"].as_str().is_some_and(|seed| {
                seed.len() == 64
                    && seed
                        .bytes()
                        .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
            })
        {
            return Err(bad_option("fingerprint"));
        }
    }
    let ceiling = request
        .get("spill_memory_ceiling_bytes")
        .map(|value| {
            let path = child(&child(pointer, "request"), "spill_memory_ceiling_bytes");
            let bound = count(value, &path)?;
            if !eligible || bound == 0 {
                return Err(Fault::invalid(path));
            }
            Ok(bound)
        })
        .transpose()?;
    if entry.limit_reached.as_ref().is_some_and(|limit| {
        limit.limit == ModelCheckLimit::SpillMemoryBytes.as_str() && ceiling != Some(limit.value)
    }) {
        return Err(bad_result());
    }
    match entry.record.value() {
        TerminalValue::SpillStorageFailed(_) if ceiling.is_none() => Err(bad_result()),
        TerminalValue::Inconclusive(InconclusiveCause::FingerprintCollisionBound {
            fingerprint_bits,
            fingerprint_seed,
            ..
        }) => {
            let option = fingerprint.ok_or_else(bad_result)?;
            if option["bits"] != *fingerprint_bits
                || option["seed"] != fsl_replay_base::outcome::locus::hex_bytes(fingerprint_seed)
            {
                return Err(bad_result());
            }
            Ok(())
        }
        TerminalValue::Proved { .. } if fingerprint.is_some() => Err(bad_result()),
        _ => Ok(()),
    }
}
