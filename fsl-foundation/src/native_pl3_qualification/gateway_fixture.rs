// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared checked leaf and binding for the native gateway qualification.

use std::cell::Cell;

use filament_canonical::{NodeRef, Sink, Writer};
use filament_eval::result_wire::{
    read_input_refusal, write_input_refusal, FaultIdentity, ResultLeaf, ResultOwners,
    ResultReadScope, ResultWireError,
};
use filament_eval::{CallAdmissionFailure, FamilyResult, UnsupportedEntry};
use filament_exact::{
    Bounds, Cancel, CheckedInvariantCause, Location, NodeKey, Origin, PathSegment, Role, Stop,
    StopRecord, Value, ValueLimits,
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

use super::{Binding, ContentDigest, FrameBudget};

pub(super) const REQUEST_ID: u64 = u64::MAX;
pub(super) const FUNCTION: &str = "missing-function";

#[derive(Default)]
pub(super) struct Owners {
    pub(super) reads: Cell<usize>,
}

macro_rules! unsupported_leaves {
    ($($leaf:ty),+ $(,)?) => {
        $(impl ResultLeaf<$leaf> for Owners {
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
    ValueLoss,
    ExpressionLocation,
    Location,
    NodeKey,
    Stop,
    StopRecord,
    CheckedInvariantCause,
    FamilyResult,
    CallAdmissionFailure,
    EnvironmentFailure,
    SuppliedStop,
    UnsupportedHelperStop,
    UnsupportedEntry,
);

impl ResultLeaf<InputRefusal> for Owners {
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

impl ResultOwners for Owners {
    fn fault_identity(&self, _: &str, _: &str) -> Option<FaultIdentity> {
        None
    }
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
