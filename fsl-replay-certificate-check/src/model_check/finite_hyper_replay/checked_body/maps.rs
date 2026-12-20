// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned canonical map selection and traversal.

use filament_exact::{Bounds, MapValue, PhysicalStop, Stop, StorageBudget, Value};

/// Two map keys in FSpec FR-144 canonical key order.
///
/// # Errors
/// The kernel stop of the bounded key comparison.
fn compare_map_keys(
    left: &Value,
    right: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<std::cmp::Ordering>, Stop> {
    match (left, right) {
        (Value::Float(left), Value::Float(right)) => {
            Ok(Some(left.total_order_key().cmp(&right.total_order_key())))
        }
        _ => filament_exact::compare_keys(left, right, bounds, storage),
    }
}

/// The value of the entry of `map` whose key equals `key` in FSpec FR-144
/// canonical key order: an entry is located by its key's canonical key, so no
/// member is walked or tested.
///
/// # Errors
/// The kernel stop of a bounded key comparison.
pub(super) fn entry<'m>(
    map: &'m MapValue,
    key: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<&'m Value>, Stop> {
    for (held, value) in map.entries() {
        if compare_map_keys(held, key, bounds, storage)? == Some(std::cmp::Ordering::Equal) {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

/// Map entries in FSpec FR-144 canonical key order. Float keys use their
/// membership identity's IEEE total order; integer and decimal keys use their
/// mathematical ordering through `compare_keys`. `None` when two keys are
/// incomparable.
///
/// # Errors
/// The kernel stop of a bounded key comparison, or the allocation stop of
/// the entry list.
pub(super) fn ordered_entries<'m>(
    map: &'m MapValue,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<&'m (Value, Value)>>, Stop> {
    use std::cmp::Ordering;

    let mut entries = Vec::new();
    entries.try_reserve(map.entries().len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: map
                .entries()
                .len()
                .saturating_mul(std::mem::size_of::<&(Value, Value)>()),
        })
    })?;
    entries.extend(map.entries().iter());
    let mut incomparable = false;
    let mut stopped = None;
    entries.sort_unstable_by(|(left, _), (right, _)| {
        if stopped.is_some() {
            return Ordering::Equal;
        }
        match compare_map_keys(left, right, bounds, storage) {
            Ok(Some(ordering)) => ordering,
            Ok(None) => {
                incomparable = true;
                Ordering::Equal
            }
            Err(stop) => {
                stopped = Some(stop);
                Ordering::Equal
            }
        }
    });
    if let Some(stop) = stopped {
        return Err(stop);
    }
    Ok((!incomparable).then_some(entries))
}
