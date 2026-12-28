// SPDX-License-Identifier: AGPL-3.0-or-later
//! NativeCallCodec regression using Eval's real typed input-refusal leaf.

use filament_canonical::Node;
use filament_eval::CallFailure;
use filament_exact::{Cancel, StorageBudget, StorageClass};
use filament_semantic_value::call::InputRefusal;
use fsl_foundation::identity_text::WireLimits;
use ix_trace_rs::trace;

use super::super::{framing::write_native_request, ContentDigest};
use super::{Binding, FrameBudget, FrameError, Kind, NativeCallCodec, NativeCallWireError};

#[path = "gateway_fixture.rs"]
mod fixture;
use fixture::{binding, bounds, exchange_budget, Owners, FUNCTION, REQUEST_ID};

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-4", "FR-1059-AC-6")]
fn native_call_correlates_before_decoding_and_retains_the_typed_refusal() {
    let parent_bounds = bounds(Cancel::new());
    let parent_storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let parent_wire = WireLimits::new(&parent_bounds, &parent_storage);
    let parent_owners = Owners::default();
    let parent = NativeCallCodec::new(&parent_owners, parent_wire);

    let child_bounds = bounds(Cancel::new());
    let child_storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let child_owners = Owners::default();
    let child = NativeCallCodec::new(
        &child_owners,
        WireLimits::new(&child_bounds, &child_storage),
    );

    let plan = ContentDigest([3; 32]);
    let expected = binding(ContentDigest([1; 32]), plan, &parent_wire);
    let wrong = binding(ContentDigest([2; 32]), plan, &parent_wire);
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
            |_, _, _, _| panic!("an uncorrelated request reached the child executor"),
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
            |_, inputs, limits, state| {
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
