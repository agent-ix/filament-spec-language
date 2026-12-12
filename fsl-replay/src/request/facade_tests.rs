// SPDX-License-Identifier: AGPL-3.0-or-later
//! Decoded requests that exercise the upper executor and diagnostic writer.
use super::decoder::{decode, to_wire};
use super::fixture::wire;
use super::ReplayRequestRefusal;
use crate::target::{ReplayTarget, ReplayTargetMembers, RequestTargetWire};
use filament_exact::Identifier;
use fsl_foundation::QualifiedName;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;

/// FR-865-AC-21, FR-286-AC-40: the refusal of a package reference with no
/// byte-provision entry is `missing_import`/`missing-selection` and its
/// diagnostic carries the `byte-provision` kind and that row's hint.
#[trace("TC-3199", "FR-865-AC-21", "FR-865-AC-24", "FR-286-AC-40")]
#[test]
fn incomplete_byte_provision_diagnostic_carries_its_selection() {
    let mut incomplete = wire(1);
    incomplete.byte_provision.clear();
    let refused = decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
    let document =
        crate::OutcomeDocument::from_replay_refusal(&crate::ReplayRefusal::Request(refused));
    let diagnostic = document.diagnostics().first().expect("one diagnostic");
    let wire = crate::outcome::assert_diagnostic_valid(diagnostic);
    let diagnostic = &wire;
    assert_eq!(diagnostic["code"], "missing_import", "{wire}");
    assert_eq!(diagnostic["cause"], "missing-selection", "{wire}");
    assert_eq!(diagnostic["selection"], "byte-provision", "{wire}");
    assert_eq!(
        diagnostic["hint"],
        "Add a byte_provision entry for the named source to the replay request.",
        "{wire}"
    );
}

/// FR-071, FR-098-AC-32: a `function` target round-trips its
/// `function_owner`, an owner-less one decodes owner-less, and an owner
/// without a `function` refuses at `/replay/function_owner`.
#[trace("FR-098-AC-32", "TC-444")]
#[trace("FSpec-TC-1484", "FSpec-FR-323-AC-36", "FSpec-FR-323-AC-37")]
#[test]
fn a_function_target_round_trips_its_owner() {
    let function = QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap();
    let owner = LibraryName::new("test/units".to_owned()).unwrap();
    let key = crate::target::test_key();
    let mut owned = wire(1);
    owned.replay_target =
        RequestTargetWire::imported_function(owner.clone(), function.clone(), key.clone());
    let request = decode(owned, crate::ReplayLimits::default()).unwrap();
    let target = request.replay_target().unwrap();
    assert_eq!(target.function_owner(), Some(&owner));
    assert_eq!(target.as_function(), Some(&function));
    let again = decode(
        to_wire(&request).expect("external request target converts"),
        crate::ReplayLimits::default(),
    )
    .unwrap();
    assert_eq!(again.replay_target(), request.replay_target());
    assert_eq!(
        again.replay_target().and_then(ReplayTarget::function_owner),
        Some(&owner)
    );

    let mut plain = wire(1);
    plain.replay_target = RequestTargetWire::function(function.clone(), key.clone());
    let plain = decode(plain, crate::ReplayLimits::default()).unwrap();
    assert_eq!(
        plain.replay_target().and_then(ReplayTarget::function_owner),
        None
    );
    assert_ne!(plain.replay_target(), request.replay_target());
    // The unit-only entries refuse an owner-carrying target, and accept
    // the owner-less one.
    for entry in [
        crate::ReplayEntry::ReplayValueParity,
        crate::ReplayEntry::ReplayOperatorParity,
        crate::ReplayEntry::ReplayCompositeParity,
    ] {
        assert!(matches!(
            crate::execute::function_target(&request, entry),
            Err(crate::ReplayRefusal::ImportedFunctionTarget { .. })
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
    let refusal = decode(orphan, crate::ReplayLimits::default()).unwrap_err();
    assert_eq!(refusal, ReplayRequestRefusal::FunctionOwnerWithoutFunction);
    assert_eq!(refusal.pointer(), Some("/replay/function_owner"));
    assert_eq!(refusal.cause(), Some("unknown-member"));
}
