// SPDX-License-Identifier: AGPL-3.0-or-later
//! NativeCallCodec regression using Eval's real typed input-refusal leaf.
//!
//! Include as a test-only child module of `aot::native_call`.

use std::cell::Cell;

use filament_canonical::{Node, NodeRef, Sink, Writer};
use filament_eval::result_wire::{
    read_input_refusal, write_input_refusal, FaultIdentity, ResultLeaf, ResultOwners,
    ResultReadScope, ResultWireError,
};
use filament_eval::{CallAdmissionFailure, CallFailure, FamilyResult, UnsupportedEntry};
use filament_exact::{
    Bounds, Cancel, CheckedInvariantCause, Location, NodeKey, Origin, PathSegment, Role, Stop,
    StopRecord, StorageBudget, StorageClass, Value, ValueLimits,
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
use ix_trace_rs::trace;

use super::super::{framing::write_native_request, ContentDigest};
use super::{Binding, FrameBudget, FrameError, Kind, NativeCallCodec, NativeCallWireError};

const REQUEST_ID: u64 = u64::MAX;
const FUNCTION: &str = "missing-function";

#[derive(Default)]
struct Owners {
    reads: Cell<usize>,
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

fn bounds() -> Bounds {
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
        Cancel::new(),
    )
}

fn binding(package: &[u8], wire: &WireLimits<'_>) -> Binding {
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
    Binding::new(
        ContentDigest::package(package),
        ContentDigest::plan(b"plan"),
        &OccurrenceKey::new(node, origin),
        wire,
    )
    .unwrap()
}

fn exchange_budget() -> FrameBudget {
    FrameBudget::new(8192, 16384)
}

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-4", "FR-1059-AC-6")]
fn native_call_correlates_before_decoding_and_retains_the_typed_refusal() {
    let parent_bounds = bounds();
    let parent_storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let parent_wire = WireLimits::new(&parent_bounds, &parent_storage);
    let parent_owners = Owners::default();
    let parent = NativeCallCodec::new(&parent_owners, parent_wire);

    let child_bounds = bounds();
    let child_storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let child_owners = Owners::default();
    let child = NativeCallCodec::new(
        &child_owners,
        WireLimits::new(&child_bounds, &child_storage),
    );

    let expected = binding(b"package", &parent_wire);
    let wrong = binding(b"different package", &parent_wire);
    let baseline = parent_storage.live();
    let mut request = Vec::new();
    let mut parent_budget = exchange_budget();
    write_native_request(
        &mut request,
        &mut parent_budget,
        REQUEST_ID,
        Kind::Call,
        &expected,
        &parent_wire,
        |writer| writer.string(FUNCTION),
        |writer| writer.integer(7),
        |writer| writer.bool(false),
    )
    .unwrap()
    .unwrap();

    let mut discarded_reply = Vec::new();
    assert!(matches!(
        child.serve::<bool>(
            &mut request.as_slice(),
            &mut discarded_reply,
            &mut exchange_budget(),
            &wrong,
            |_, _, _| panic!("an uncorrelated request reached the child executor"),
        ),
        Err(NativeCallWireError::Frame(FrameError::Identity))
    ));
    assert!(discarded_reply.is_empty());

    let mut reply = Vec::new();
    child
        .serve(
            &mut request.as_slice(),
            &mut reply,
            &mut exchange_budget(),
            &expected,
            |inputs, limits, state| {
                assert!(matches!(inputs.node(), Node::String(FUNCTION)));
                assert!(matches!(limits.node(), Node::Number(n) if n.text() == "7"));
                assert!(matches!(state.node(), Node::Bool(false)));
                let refusal = InputRefusal::UnknownFunction(FUNCTION.into());
                Ok((Err(CallFailure::Input(refusal)), false))
            },
        )
        .unwrap();
    assert_eq!(child_storage.live(), 0);

    assert!(matches!(
        parent.receive(
            &mut reply.as_slice(),
            &mut exchange_budget(),
            REQUEST_ID - 1,
            &expected,
        ),
        Err(NativeCallWireError::Frame(FrameError::Identity))
    ));
    let mut duplicate = reply.clone();
    duplicate.extend_from_slice(&reply);
    assert!(matches!(
        parent.receive(
            &mut duplicate.as_slice(),
            &mut exchange_budget(),
            REQUEST_ID,
            &expected,
        ),
        Err(NativeCallWireError::Frame(FrameError::Trailing))
    ));
    assert_eq!(parent_owners.reads.get(), 0);
    assert_eq!(parent_storage.live(), baseline);

    let retained = parent
        .receive(
            &mut reply.as_slice(),
            &mut parent_budget,
            REQUEST_ID,
            &expected,
        )
        .unwrap();
    assert!(matches!(
        retained.as_result(),
        Err(CallFailure::Input(InputRefusal::UnknownFunction(name))) if name == FUNCTION
    ));
    assert_eq!(parent_owners.reads.get(), 1);
    assert_eq!(parent_storage.live(), baseline + FUNCTION.len() as u64);
    drop(retained);
    assert_eq!(parent_storage.live(), baseline);
}
