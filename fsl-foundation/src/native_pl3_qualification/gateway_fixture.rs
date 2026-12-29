// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared checked leaf and binding for the native gateway qualification.

use filament_exact::{
    Bounds, Cancel, NodeKey, Origin, PathSegment, Role, ValueLimits,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::identity_text::WireLimits;

use fsl_foundation::native_pl3::result_owner::{
    FamilyResultOwner, FamilyResultRegistry, NativeResultOwners,
    StaticNativeResultLeafAuthorities,
};

use super::{Binding, ContentDigest, FrameBudget};

pub(super) const REQUEST_ID: u64 = u64::MAX;
pub(super) const FUNCTION: &str = "missing-function";

pub(super) type Owners<'a> = NativeResultOwners<'a, StaticNativeResultLeafAuthorities<'static>>;

pub(super) fn owners<'a>(
    bounds: &'a Bounds,
    storage: &'a filament_exact::StorageBudget,
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
) -> Owners<'a> {
    owners_with_registry(
        bounds,
        storage,
        types,
        FamilyResultRegistry::new(&[]).expect("empty fixture registry is valid"),
    )
}

pub(super) fn owners_with_registry<'a>(
    bounds: &'a Bounds,
    storage: &'a filament_exact::StorageBudget,
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
    registry: FamilyResultRegistry<'a>,
) -> Owners<'a> {
    let family = FamilyResultOwner::new(registry, bounds, storage, types);
    const OPERATIONS: [&str; 1] = ["filament.op.text.to_integer"];
    const CATALOGS: [filament_semantic_value::catalog::CatalogCode; 0] = [];
    const FIELDS: [&str; 0] = [];
    let authorities = StaticNativeResultLeafAuthorities::new(&[], &OPERATIONS, &CATALOGS, &FIELDS)
        .expect("fixture authority identities are unique");
    NativeResultOwners::new(authorities, family)
}

pub(super) fn bounds(cancel: Cancel) -> Bounds {
    Bounds::new(
        ValueLimits {
            integer_bits: 64,
            decimal_digits: 16,
            scale_expansion: 16,
            text_input_bytes: 1024,
            text_scalars: 1024,
            normalized_scalars: 1024,
            unit_edges: 16,
            value_occurrences: 32,
        },
        cancel,
    )
}

pub(super) fn binding(
    package: ContentDigest,
    plan: ContentDigest,
    wire: &WireLimits<'_>,
) -> Binding {
    let node = NodeKey::construct(
        "fixture".into(),
        vec![PathSegment::Text("call".into())],
        0,
        wire.bounds,
        wire.storage,
    )
    .unwrap();
    let role = Role::construct("result".into(), wire.bounds, wire.storage).unwrap();
    let origin = Origin::construct(role, u64::MAX, wire.bounds, wire.storage).unwrap();
    Binding::new(package, plan, &OccurrenceKey::new(node, origin), wire).unwrap()
}

pub(super) fn exchange_budget() -> FrameBudget {
    FrameBudget::new(8192, 16384)
}
