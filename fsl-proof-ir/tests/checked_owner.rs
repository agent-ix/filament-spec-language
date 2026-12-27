// SPDX-License-Identifier: AGPL-3.0-or-later
//! A downstream reader can borrow the original checked proof selection.

use fsl_proof_ir::rule::ClaimRoute;
use fsl_proof_ir::term::{Occurrence, Selected};
use ix_trace_rs::trace;

mod support;

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn external_reader_projects_the_original_checked_requirement() {
    let package = support::checked_package();
    let rows = package.requirement_items();
    let item = &rows[0];
    let occurrence = Occurrence::from_checked(&package, &item.claim, &item.occurrence).unwrap();
    let inputs = [occurrence];
    let selected = Selected::project(occurrence, rows, &inputs, &item.record, &item.extent, 0);
    assert!(std::ptr::eq(selected.occurrence().package(), &*package));
    assert_eq!(selected.request_index(), 0);
    assert_eq!(selected.inputs()[0].site(), &item.occurrence);
    assert!(std::ptr::eq(&selected.members()[0], item));
    assert!(std::ptr::eq(selected.bindings(), &item.record));
    assert!(std::ptr::eq(selected.scope(), &item.extent));

    let mut changed = item.occurrence.clone();
    changed.ordinal = u64::MAX;
    assert!(Occurrence::from_checked(&package, &item.claim, &changed).is_none());
    assert!(matches!(
        ClaimRoute::from_form(filament_contract_model::ClaimForm::ValueValidity),
        ClaimRoute::Rule(_)
    ));
}
