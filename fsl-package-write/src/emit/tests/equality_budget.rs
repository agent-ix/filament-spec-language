// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531 shared equality admission on producer and bytes-only paths.

use super::*;
use crate::equality_file::EqualityDecisionFailure;
use crate::{BarePackage, BareSupply, ReadEqualityRows};
use filament_exact::{Cancel, PhysicalStop, Stop, StorageBudget, StorageClass};
fn emission() -> Emission {
    converted_equality::emitted(
        "function same using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { a = b }",
    )
}

#[trace("TC-1331", "FR-531-AC-28")]
#[test]
fn producer_and_bytes_equality_share_the_decision_and_refuse_without_storage() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emission = emission();
    let Read::Verified { admitted, .. } = read_back(&emission) else {
        panic!("native reader admits")
    };
    let [row] = emission.equality_producer_identity_rows() else {
        panic!("one equality")
    };
    let witness = crate::emit::equality_reader::equality_witness(
        &emission,
        &admitted,
        &bounds,
        &storage,
    )
    .expect("budgeted witness");
    let bytes = witness
        .to_bytes(&admitted, &bounds, &storage)
        .expect("authentic equality bytes");
    let read = ReadEqualityRows::read(&bytes, &admitted, &bounds, &storage).expect("bytes read");
    let expected = crate::emit::equality_reader::admitted_equality(
        &emission,
        &admitted,
        row.checked_node(),
        row.occurrence(),
        &bounds,
        &storage,
    )
    .expect("producer decision");
    assert_eq!(
        expected.schedule(),
        filament_semantic_value::declaration::EqualitySchedule::Text
    );
    assert_eq!(
        expected.operator(),
        filament_semantic_value::declaration::EqualityOperator::Equal
    );
    let decision = read.decision(&admitted, row.checked_node(), &bounds, &storage);
    assert!(matches!(decision, Ok(decision) if decision == expected));

    let empty = StorageBudget::new(StorageClass::Workspace, 0);
    let failure = crate::emit::equality_reader::admitted_equality(
        &emission,
        &admitted,
        row.checked_node(),
        row.occurrence(),
        &bounds,
        &empty,
    )
    .expect_err("no storage admits no decision");
    assert!(matches!(
        failure.stop(),
        Some(Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. }))
    ));
    assert!(matches!(
        read.decision(&admitted, row.checked_node(), &bounds, &empty),
        Err(EqualityDecisionFailure::Stopped(Stop::Physical(
            PhysicalStop::WorkspaceLimit { bound: 0, .. }
        )))
    ));
}

#[trace("TC-1331", "FR-531-AC-28")]
#[test]
fn bare_admission_retains_equality_and_refuses_without_storage() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emission = emission();
    let Read::Verified { admitted, .. } = read_back(&emission) else {
        panic!("native reader admits")
    };
    let identities = crate::emit::identity_rows::identity_rows(
        &emission,
        &admitted,
        &bounds,
        &storage,
    )
    .expect("original identities");
    let witness = crate::emit::equality_reader::equality_witness(
        &emission,
        &admitted,
        &bounds,
        &storage,
    )
    .expect("budgeted witness");
    let bytes = witness
        .to_bytes(&admitted, &bounds, &storage)
        .expect("owner bytes");
    let equality =
        ReadEqualityRows::read(&bytes, &admitted, &bounds, &storage).expect("read owner bytes");
    let supply = BareSupply {
        identities: &identities,
        equality: Some(&equality),
    };
    let bare = BarePackage::new(&admitted)
        .with_supply(supply, &bounds, &storage)
        .expect("full admission");
    let [row] = equality.applications() else {
        panic!("one original row")
    };
    let expected = bare
        .equality_decisions()
        .get(&row.application)
        .expect("retained equality")
        .as_ref()
        .expect("decision");
    assert_eq!(
        expected.schedule(),
        filament_semantic_value::declaration::EqualitySchedule::Text
    );
    assert!(
        equality.source_units().is_empty(),
        "no source-unit join in this fixture"
    );
    bare.world(&bounds, &storage)
        .expect("world uses admitted projections");
    let empty = StorageBudget::new(StorageClass::Workspace, 0);
    let error = BarePackage::new(&admitted)
        .with_supply(supply, &bounds, &empty)
        .expect_err("no storage admits no package");
    assert!(matches!(
        error.stop(),
        Some(Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. }))
    ));
    assert_eq!(empty.live(), 0);
}

#[trace("TC-1331", "FR-531-AC-28")]
#[test]
fn source_evaluation_view_admits_the_equality_row() {
    let package = CheckedPackage::link(converted_equality::checked_graph(
        "function same using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { a = b }",
    ));
    let emission = std::sync::Arc::new(emit(&package));
    let domains = fsl_semantics::model::intake::ModelPackageInput::new();
    let read = crate::read_evaluation_emission(
        &package,
        &emission,
        library(),
        &domains,
        V2ReadLimits::fixture(),
        crate::EmitLimits::fixture(),
        crate::SourceWitnessSupplier::new(&emission),
    )
    .expect("public source reader admits");
    let (bounds, storage) = read.effective_limits().execution_resources(&Cancel::new());
    read.evaluation_view(&bounds, &storage)
        .expect("the bounded reader admits the public view");
}
