// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531 shared equality admission on producer and bytes-only paths.

use super::*;
use crate::equality_file::EqualityDecisionFailure;
use crate::{BarePackage, BareSupply, ReadEqualityRows};
use filament_contract_model::{AdmittedEqualityReadErrorCode as Code, NativeJoinBudget};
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
        &mut NativeJoinBudget::new(1_000_000, 1_000_000),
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
        &mut NativeJoinBudget::new(1_000_000, 1_000_000),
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
    let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
    let decision = read.decision(&admitted, row.checked_node(), &mut budget);
    assert!(matches!(decision, Ok(decision) if decision == expected));

    let failure = crate::emit::equality_reader::admitted_equality(
        &emission,
        &admitted,
        row.checked_node(),
        row.occurrence(),
        &mut crate::emit::tests::no_storage(),
    )
    .expect_err("no storage admits no decision");
    assert!(failure.stop().is_some(), "{failure:?}");
    let Err(EqualityDecisionFailure::Exhausted(native)) = read.decision(
        &admitted,
        row.checked_node(),
        &mut crate::emit::tests::no_storage(),
    ) else {
        panic!("no storage is the original native exhaustion")
    };
    assert_eq!(native.code, Code::Stopped);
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
        &mut NativeJoinBudget::new(1_000_000, 1_000_000),
    )
    .expect("original identities");
    let witness = crate::emit::equality_reader::equality_witness(
        &emission,
        &admitted,
        &mut NativeJoinBudget::new(1_000_000, 1_000_000),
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
        .with_supply(supply, &mut NativeJoinBudget::new(1_000_000, 1_000_000))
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
    let error = BarePackage::new(&admitted)
        .with_supply(supply, &mut crate::emit::tests::no_storage())
        .expect_err("no storage admits no package");
    assert!(error.stop().is_some(), "{error:?}");
    let diagnostic = error.limit().expect("original limit diagnostic");
    assert_eq!(
        diagnostic.setting(),
        fsl_foundation::Setting::I2NativeJoinStorage
    );
    assert_eq!(diagnostic.configured_bound(), 0);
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
    read.evaluation_view()
        .expect("the native allowance admits the public view");
}
