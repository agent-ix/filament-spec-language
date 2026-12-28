// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared checked clock-map keys and collection shapes.

use crate::model::domain_package::{DomainPackageRecord, ValueTypeRef};
use filament_checked::key::DeclarationKey;
use filament_checked::model::timed::ClockCollectionShape;
#[cfg(test)]
use std::collections::BTreeMap;

/// The declared name of a scalar map key. Unsupported references return
/// `None` so a clock-place path is omitted instead of borrowing the map type's
/// identity as its key rendering.
fn rendered_map_key_name<'a>(
    record: impl Fn(&DeclarationKey) -> Option<&'a DomainPackageRecord>,
    value_type: &ValueTypeRef,
) -> Option<String> {
    match value_type {
        ValueTypeRef::Native(native) => Some(native.as_str().to_owned()),
        ValueTypeRef::Package(key) => match record(key) {
            Some(
                DomainPackageRecord::AliasType(_)
                | DomainPackageRecord::ScalarType(_)
                | DomainPackageRecord::Enum(_),
            ) => Some(key.node.clone()),
            _ => None,
        },
        ValueTypeRef::Unit(name) => Some(name.clone()),
        ValueTypeRef::Clock | ValueTypeRef::Resolved(_) => None,
    }
}

pub(crate) fn write_clock_map_prefix<'a>(
    output: &mut String,
    record: impl Fn(&DeclarationKey) -> Option<&'a DomainPackageRecord>,
    key_type: &ValueTypeRef,
) -> bool {
    let Some(key) = rendered_map_key_name(record, key_type) else {
        return false;
    };
    output.push_str("Map<");
    output.push_str(&key);
    output.push_str(", ");
    true
}

pub(crate) fn clock_map_shape(
    map: &crate::model::domain_package::MapTypeRecord,
) -> ClockCollectionShape {
    filament_checked::construct::clock_collection_shape(false, true, map.lower, map.upper, true)
}

/// Test-only: the production walk writes the same text in one pass.
#[cfg(test)]
pub(super) fn rendered_map_type(
    records: &BTreeMap<DeclarationKey, DomainPackageRecord>,
    key_type: &ValueTypeRef,
    value_type: &str,
) -> Option<String> {
    Some(format!(
        "Map<{}, {value_type}>",
        rendered_map_key_name(|key| records.get(key), key_type)?
    ))
}
