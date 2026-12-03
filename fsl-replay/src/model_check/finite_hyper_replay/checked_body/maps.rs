// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned canonical map selection and traversal.

fn compare_map_keys(
    left: &filament_exact::Value,
    right: &filament_exact::Value,
) -> Option<std::cmp::Ordering> {
    match (left, right) {
        (filament_exact::Value::Float(left), filament_exact::Value::Float(right)) => {
            Some(left.total_order_key().cmp(&right.total_order_key()))
        }
        _ => filament_exact::compare_keys(left, right),
    }
}

pub(super) fn entry<'m>(
    map: &'m filament_exact::MapValue,
    key: &filament_exact::Value,
) -> Option<&'m filament_exact::Value> {
    map.entries()
        .iter()
        .find(|(held, _)| compare_map_keys(held, key) == Some(std::cmp::Ordering::Equal))
        .map(|(_, value)| value)
}

pub(super) fn ordered_entries(
    map: &filament_exact::MapValue,
) -> Option<Vec<&(filament_exact::Value, filament_exact::Value)>> {
    use std::cmp::Ordering;

    let mut entries = Vec::new();
    entries.try_reserve(map.entries().len()).ok()?;
    entries.extend(map.entries().iter());
    let mut incomparable = false;
    entries.sort_unstable_by(|(left, _), (right, _)| {
        compare_map_keys(left, right).unwrap_or_else(|| {
            incomparable = true;
            Ordering::Equal
        })
    });
    (!incomparable).then_some(entries)
}
