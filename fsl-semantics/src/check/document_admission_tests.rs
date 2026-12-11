// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check-backed document admission regression tests.

use crate::model::accounting::ModelNormalizationLimits;
use crate::model::clock_reference::{encode_identity, identity::PlaceIdentity};
use crate::model::key::PopulationKey;
use crate::model::observation::{
    admit_leaf_for_test as admit_leaf, admit_leaf_using_for_test as admit_leaf_using,
    model_views_for_test, ModelSelections, RawObject, RawPopulation, RawTypeIdentity, References,
    SelectedObject, SnapshotValue,
};
use filament_exact::{Value, ValueType};
use ix_trace_rs::trace;

#[cfg(not(feature = "allocation-counter-tests"))]
#[trace("FR-1040-AC-13")]
#[test]
fn ordinary_references_clock_preserves_real_allocation_and_retry() {
    let checked = crate::test_native_clock::checked();
    let graph = &checked.graph;
    let table = graph.clock_declaration_table();
    let selections = ModelSelections::new(graph.checked().model_selections(), graph.source_packages())
        .with_clock_declaration_table(table);
    let views = model_views_for_test(
        selections,
        &checked.packages,
        ModelNormalizationLimits::default(),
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
    let mut references = References::over_for_test(&views, graph.scope().types(), &populations)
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
                .conforms(owner.object_type().clone(), place.owner.clone())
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
    )
    .expect("the original native codec produces the admitted identity");
    let input = SnapshotValue::reference(SelectedObject {
        population: PopulationKey::decode(population.clone()),
        key: original.object().as_str().to_owned(),
    });
    let expected = admit_leaf(&mut references, input.form(), &ValueType::ClockReference)
        .expect("the genuine native Clock DATA admits before the allocator is armed");

    // The original native constructor rejects malformed identity text
    // before it asks the ordinary policy for its text allocation.
    let malformed = filament_exact::ClockPlaceReference::new(
        owner.universe().clone(),
        "place/v2/",
        &mut crate::test_native_clock::FailNativeAllocation,
    );
    let premature_allocation = fsv_failing_allocator::disarm();
    assert!(matches!(
        malformed,
        Err(filament_exact::ClockPlaceReferenceError::Construction(_))
    ));
    assert_eq!(premature_allocation, None);

    let failed = admit_leaf_using(
        &mut references,
        input.form(),
        &ValueType::ClockReference,
        &mut crate::test_native_clock::FailNativeAllocation,
    );
    let requested =
        fsv_failing_allocator::disarm().expect("the original SDK allocator actually failed");
    let failed = failed.expect_err("no Clock value is returned after physical failure");
    assert_eq!(
        failed.catalog,
        fsl_foundation::diagnostic::ALLOCATION_FAILED
    );
    assert_eq!(failed.fields.get("requested"), Some(&requested.to_string()));
    assert!(!failed.fields.contains_key("bound"));
    assert!(!failed.fields.contains_key("setting"));
    let retry = admit_leaf(&mut references, input.form(), &ValueType::ClockReference)
        .expect("disarmed retry returns the same authenticated native value");
    assert_eq!(
        filament_exact::compare_keys(&retry, &expected),
        Some(std::cmp::Ordering::Equal)
    );
}
