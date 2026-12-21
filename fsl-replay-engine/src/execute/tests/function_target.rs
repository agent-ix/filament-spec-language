// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original decoded target checks at the owner of the private parity guard.
use crate::request_fixture::wire;
use fsl_replay_certificate_check::request::decoder::{decode, to_wire};
use fsl_replay_base::request::ReplayRequestRefusal;
use fsl_replay_base::target::{ReplayTarget, ReplayTargetMembers, RequestTargetWire};
use fsl_foundation::QualifiedName;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;
/// FR-071, FR-098-AC-32: a `function` target round-trips its
/// `function_owner`, an owner-less one decodes owner-less, and an owner
/// without a `function` refuses at `/replay/function_owner`.
#[trace("FR-098-AC-32", "TC-444")]
#[trace("FSpec-TC-1484", "FSpec-FR-323-AC-36", "FSpec-FR-323-AC-37")]
#[test]
fn a_function_target_round_trips_its_owner() {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let function = QualifiedName::parse("f", &bounds, exec.storage().budget()).unwrap();
    let owner = LibraryName::new("test/units".to_owned()).unwrap();
    let key = fsl_replay_base::target::test_key();
    let mut owned = wire(1);
    owned.replay_target =
        RequestTargetWire::imported_function(owner.clone(), function.clone(), key.clone());
    let request = decode(owned, fsl_replay_base::bounds::ReplayLimits::default()).unwrap();
    let target = request.replay_target().unwrap();
    assert_eq!(target.function_owner(), Some(&owner));
    assert_eq!(target.as_function(), Some(&function));
    let again = decode(
        to_wire(&request, &bounds, exec.storage().budget())
            .expect("the bounded target converts")
            .expect("external request target converts"),
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .unwrap();
    assert_eq!(again.replay_target(), request.replay_target());
    assert_eq!(
        again.replay_target().and_then(ReplayTarget::function_owner),
        Some(&owner)
    );

    let mut plain = wire(1);
    plain.replay_target = RequestTargetWire::function(function.clone(), key.clone());
    let plain = decode(plain, fsl_replay_base::bounds::ReplayLimits::default()).unwrap();
    assert_eq!(
        plain.replay_target().and_then(ReplayTarget::function_owner),
        None
    );
    assert_ne!(plain.replay_target(), request.replay_target());
    // The unit-only entries refuse an owner-carrying target, and accept
    // the owner-less one.
    for entry in [
        fsl_replay_base::target::ReplayEntry::ReplayValueParity,
        fsl_replay_base::target::ReplayEntry::ReplayOperatorParity,
        fsl_replay_base::target::ReplayEntry::ReplayCompositeParity,
    ] {
        assert!(matches!(
            crate::execute::function_target(&request, entry),
            Err(fsl_replay_certificate_check::execute::refusal::ReplayRefusal::ImportedFunctionTarget { .. })
        ));
        assert_eq!(
            crate::execute::function_target(&plain, entry).unwrap(),
            &function
        );
    }

    let mut orphan = wire(1);
    orphan.replay_target = RequestTargetWire {
        members: ReplayTargetMembers {
            function_owner: Some(owner),
            ..ReplayTargetMembers::default()
        },
        ..RequestTargetWire::default()
    };
    let refusal = decode(orphan, fsl_replay_base::bounds::ReplayLimits::default()).unwrap_err();
    assert_eq!(refusal, ReplayRequestRefusal::FunctionOwnerWithoutFunction);
    assert_eq!(refusal.pointer(), Some("/replay/function_owner"));
    assert_eq!(refusal.cause(), Some("unknown-member"));
}
