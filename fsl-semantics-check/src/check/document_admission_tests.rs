// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check-backed document admission regression tests.

use crate::model::accounting::ModelNormalizationLimits;
use crate::model::clock_reference::{encode_identity, identity::PlaceIdentity};
use crate::model::key::PopulationKey;
use crate::model::observation::{
    admit_leaf_for_test as admit_leaf, model_views_for_test, ModelSelections, RawObject,
    RawPopulation, RawTypeIdentity, RecordFailure, References, SelectedObject, SnapshotValue,
};
use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass, ValueType};
use ix_trace_rs::trace;

#[cfg(not(feature = "allocation-counter-tests"))]
#[trace("FR-1040-AC-13")]
#[test]
fn ordinary_references_clock_preserves_storage_denial_and_retry() {
    let checked = crate::test_native_clock::checked();
    let graph = &checked.graph;
    let table = graph.clock_declaration_table();
    let selections =
        ModelSelections::new(graph.checked().model_selections(), graph.source_packages())
            .with_clock_declaration_table(table);
    let views = model_views_for_test(
        selections,
        &checked.packages,
        ModelNormalizationLimits::default(),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .expect("original selected models and their Clock authority admit");
    let population = crate::test_native_clock::node(crate::test_native_clock::CLOCKS, "calls");
    let populations = vec![RawPopulation {
        population: population.clone(),
        complete: true,
        objects: vec![RawObject {
            key: "c1".to_owned(),
            type_identity: RawTypeIdentity(crate::test_native_clock::node(
                crate::test_native_clock::CLOCKS,
                "Call",
            )),
            fields: Vec::new(),
        }],
    }];
    let mut references = References::over_for_test(
        &views,
        graph.scope().types(),
        &populations,
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .expect("the original owner is indexed by its declared population");
    let owner = references
        .admitted
        .get(&(population.as_str(), "c1"))
        .expect("the declared owner actually resolves")
        .clone();
    let declaration = references
        .population_keys
        .get(&population)
        .expect("the actual selected declaration");
    let scope = table
        .source_declarations()
        .scope(declaration)
        .expect("the original population scope");
    let (_, place) = table
        .run_places()
        .find(|(_, place)| {
            graph
                .scope()
                .types()
                .conforms(
                    owner.object_type(),
                    &place.owner,
                    crate::check::test_exact::bounds(),
                    crate::check::test_exact::storage(),
                )
                .expect("within the fixture limits")
        })
        .expect("an actual declared Clock place on the admitted owner");
    let identity = PlaceIdentity {
        population: scope,
        owner: owner.object().as_str().to_owned(),
        template: place.template.as_ref().clone(),
        indices: Vec::new(),
    };
    let original = encode_identity(
        &owner,
        &identity,
        filament_canonical::Limits::new(
            filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
        ),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .expect("the original native codec produces the admitted identity");
    let input = SnapshotValue::reference(SelectedObject {
        population: PopulationKey::decode(population.clone()),
        key: original.object().as_str().to_owned(),
    });
    let expected = admit_leaf(&mut references, input.form(), &ValueType::ClockReference)
        .expect("the genuine native Clock DATA admits");

    // A storage owner with no room denies the Clock value's reservation and
    // no Clock value is returned.
    let tiny = StorageBudget::new(StorageClass::Workspace, 0);
    let ample = references.storage;
    references.storage = &tiny;
    let failed = admit_leaf(&mut references, input.form(), &ValueType::ClockReference)
        .expect_err("no Clock value is returned after the storage denial");
    assert!(matches!(
        failed,
        RecordFailure::Stopped(record)
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    assert_eq!(tiny.live(), 0, "a denied reservation is not taken");
    references.storage = ample;
    let retry = admit_leaf(&mut references, input.form(), &ValueType::ClockReference)
        .expect("the retry returns the same authenticated native value");
    assert_eq!(
        filament_exact::compare_keys(
            &retry,
            &expected,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage()
        )
        .expect("within the fixture limits"),
        Some(std::cmp::Ordering::Equal)
    );
}
