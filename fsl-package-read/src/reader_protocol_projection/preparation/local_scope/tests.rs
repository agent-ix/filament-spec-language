// SPDX-License-Identifier: AGPL-3.0-or-later
//! Binding, sharing and growth of the binder scope.
use super::super::caller::PreparationCaller;
use super::*;
use filament_contract_model::CheckedNodePathSegment;
use ix_trace_rs::trace;

fn id(ordinal: u64) -> CheckedNodeId {
    CheckedNodeId {
        package: "p".into(),
        path: vec![CheckedNodePathSegment::Name("binder".into())],
        ordinal,
    }
}

fn bind(scope: &mut LocalScope, ordinal: u64, slot: usize) {
    assert!(scope.insert(id(ordinal), slot, None).is_ok());
}

fn slot(scope: &LocalScope, ordinal: u64) -> Option<usize> {
    scope.get(&id(ordinal), None).ok().flatten()
}

#[trace("FR-226-AC-13", "FR-752-AC-26")]
#[test]
fn a_child_scope_keeps_its_bindings_from_its_parent_and_sibling() {
    let mut outer = LocalScope::default();
    assert_eq!((slot(&outer, 1), outer.max_slot()), (None, None));
    bind(&mut outer, 1, 0);
    let (mut first, mut second) = (outer.clone(), outer.clone());
    bind(&mut first, 2, 1);
    bind(&mut second, 1, 4);
    assert_eq!((slot(&outer, 1), slot(&outer, 2)), (Some(0), None));
    assert_eq!((slot(&first, 1), slot(&first, 2)), (Some(0), Some(1)));
    assert_eq!((slot(&second, 1), slot(&second, 2)), (Some(4), None));
    assert_eq!(
        (outer.max_slot(), first.max_slot(), second.max_slot()),
        (Some(0), Some(1), Some(4))
    );
}

/// The height of a branch, checked against the stored one and for balance.
fn checked_height(link: &Link) -> usize {
    let Some(branch) = link else { return 0 };
    let (left, right) = (checked_height(&branch.left), checked_height(&branch.right));
    assert!(
        left.abs_diff(right) <= 1,
        "{left} and {right} are unbalanced"
    );
    assert_eq!(branch.height, left.max(right) + 1);
    branch.height
}

#[trace("FR-226-AC-13", "FR-752-AC-26")]
#[test]
fn a_scope_stays_balanced_and_complete_in_any_binding_order() {
    const BINDERS: u64 = 1_000;
    for order in [
        |at: u64| at,
        |at: u64| BINDERS - 1 - at,
        |at: u64| at * 7919 % BINDERS,
    ] {
        let mut scope = LocalScope::default();
        for at in 0..BINDERS {
            bind(&mut scope, order(at), at as usize);
        }
        for at in 0..BINDERS {
            assert_eq!(slot(&scope, order(at)), Some(at as usize));
        }
        assert_eq!(slot(&scope, BINDERS), None);
        // A balanced tree of 1,000 entries is at most 1.44 * log2(1,002) high.
        assert!(checked_height(&scope.root) <= 14);
    }
}

/// The bytes `binders` nested scopes hold together, every scope kept.
fn held(binders: u64) -> u64 {
    let (bounds, storage) = crate::term_scan::deep::limits();
    let caller = PreparationCaller::borrowing(&bounds, &storage);
    let funding = Some(MapFunding::Diagnostic(&caller));
    let mut scopes = vec![LocalScope::default()];
    for at in 0..binders {
        let mut inner = scopes[scopes.len() - 1].clone();
        assert!(inner.insert(id(at), at as usize, funding).is_ok());
        scopes.push(inner);
    }
    assert_eq!(slot(&scopes[1], 1), None);
    storage.live()
}

#[trace("FR-531-AC-41")]
#[test]
fn nested_scopes_do_not_hold_the_square_of_their_binders() {
    let (once, twice) = (held(1_000), held(2_000));
    assert!(once > 0);
    assert!(twice < once * 5 / 2, "{once} bytes became {twice}");
}
