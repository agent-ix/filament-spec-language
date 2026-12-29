// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared checked leaf and binding for the native gateway qualification.

use std::cell::Cell;

use filament_canonical::{NodeRef, Sink, Writer};
use filament_eval::result_wire::{
    read_input_refusal, write_input_refusal, FaultIdentity, ResultLeaf, ResultReadScope,
    ResultWireError,
};
use filament_eval::{CallAdmissionFailure, UnsupportedEntry};
use filament_exact::{
    Bounds, Cancel, CheckedInvariantCause, Location, NodeKey, Origin, PathSegment, Role, Stop,
    StopRecord, Value, ValueLimits, ValueType,
};
use filament_semantic_value::{
    call::InputRefusal,
    declaration::EnvironmentFailure,
    location::ExpressionLocation,
    loss::ValueLoss,
    provenance::OccurrenceKey,
    supplied_stop::{SuppliedStop, UnsupportedHelperStop},
};
use fsl_foundation::identity_text::WireLimits;

use fsl_foundation::native_pl3::result_owner::{
    FamilyResultOwner, FamilyResultRegistry, NativeResultLeafAuthorities, NativeResultOwners,
};

use super::{Binding, ContentDigest, FrameBudget};

pub(super) const REQUEST_ID: u64 = u64::MAX;
pub(super) const FUNCTION: &str = "missing-function";

#[derive(Default)]
pub(super) struct LeafOwners {
    pub(super) reads: Cell<usize>,
}

pub(super) type Owners<'a> = NativeResultOwners<'a, LeafOwners>;

macro_rules! unsupported_leaves {
    ($($leaf:ty),+ $(,)?) => {
        $(impl ResultLeaf<$leaf> for LeafOwners {
            fn write<S: Sink + ?Sized>(
                &self,
                _: &$leaf,
                _: &mut Writer<'_, S>,
            ) -> Result<(), ResultWireError> {
                Err(ResultWireError::UnsupportedOwner)
            }

            fn read(
                &self,
                _: NodeRef<'_>,
                _: &mut ResultReadScope<'_>,
            ) -> Result<$leaf, ResultWireError> {
                Err(ResultWireError::UnsupportedOwner)
            }
        })+
    };
}

unsupported_leaves!(
    Value,
    ValueType,
    ValueLoss,
    ExpressionLocation,
    Location,
    NodeKey,
    Stop,
    StopRecord,
    CheckedInvariantCause,
    CallAdmissionFailure,
    EnvironmentFailure,
    SuppliedStop,
    UnsupportedHelperStop,
    UnsupportedEntry,
);

impl ResultLeaf<InputRefusal> for LeafOwners {
    fn write<S: Sink + ?Sized>(
        &self,
        value: &InputRefusal,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), ResultWireError> {
        write_input_refusal(value, writer)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut ResultReadScope<'_>,
    ) -> Result<InputRefusal, ResultWireError> {
        self.reads.set(self.reads.get() + 1);
        read_input_refusal(value, scope)
    }
}

impl NativeResultLeafAuthorities for LeafOwners {
    fn fault_identity(&self, _: &str, _: &str) -> Option<FaultIdentity> {
        None
    }

    fn operation_identity(&self, operation: &str) -> Option<&'static str> {
        (operation == "filament.op.text.to_integer").then_some("filament.op.text.to_integer")
    }
}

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
    NativeResultOwners::new(LeafOwners::default(), family)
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
