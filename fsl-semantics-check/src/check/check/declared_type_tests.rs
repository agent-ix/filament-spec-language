// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private-consumer controls use the owner's thread-local allocator fixture.
use super::*;
use filament_semantic_value::declaration::{StorageRequest, StorageUnit, TypeCheckError};
use ix_trace_rs::trace;

fn scope() -> Scope {
    scope_with_types(TypeEnvironment::new([], []).unwrap())
}

fn scope_with_types(types: TypeEnvironment) -> Scope {
    Scope::new(
        types,
        OperationTable::default(),
        vec![],
        vec![],
        vec![],
        None,
        vec![],
    )
}

fn key(name: &str) -> NodeKey {
    NodeKey::new(
        "declared-type-test".to_owned(),
        vec![filament_exact::PathSegment::Text(name.to_owned())],
        0,
    )
    .unwrap()
}

fn object(name: &str) -> EffectiveId {
    EffectiveId::new(
        None,
        filament_exact::OriginalDeclarationKey::new("declared-type-test", name),
    )
}

#[trace("TC-1339", "FR-534-AC-2", "FR-534-AC-4")]
#[test]
fn owner_traversal_denial_retains_request_and_allows_identical_retry() {
    let scope = scope();
    let before = scope.types.clone();
    let signatures = Signatures::default();
    let mut nodes = 0;
    let typer = Typer::new(
        &scope,
        &signatures,
        CheckingLimits::default(),
        &mut nodes,
        ClauseKind::Body,
        crate::check::family::fixtures::leaked_exec(),
    );
    let ty = ValueType::option(ValueType::Integer);
    let location = Location::at(Origin::Expression, &[2, 4]);
    let fresh = typer.check_declared_type(&ty, &location);
    assert!(fresh.is_ok());
    fsv_failing_allocator::arm(0);
    let owner_failure = scope.types.try_check_type(&ty);
    let owner_denied = fsv_failing_allocator::disarm();
    let Err(TypeCheckError::Allocation(request)) = owner_failure else {
        panic!("the owner must expose the denied traversal request");
    };
    assert_eq!(
        request,
        StorageRequest::new(1, StorageUnit::AdditionalElements)
    );
    fsv_failing_allocator::arm(0);
    let failed = typer.check_declared_type(&ty, &location);
    let denied = fsv_failing_allocator::disarm();
    assert_eq!(denied, Some(core::mem::size_of::<&ValueType>()));
    assert_eq!(denied, owner_denied);
    let failure = failed.expect_err("the real owner root-worklist reservation must fail");
    assert_eq!(failure.location, location);
    assert!(matches!(
        failure.cause.as_ref(),
        CheckCause::TypeCheckAllocation(found) if *found == request
    ));
    assert_eq!(
        failure.cause.code(),
        fsl_foundation::diagnostic::Code::ResourceExhausted
    );
    assert_eq!(failure.cause.cause(), Some("allocation-failed"));
    assert_eq!(
        failure.cause.type_check_stage(),
        Some(CheckingStage::Typing)
    );
    assert_eq!(
        failure.cause.type_check_fields(),
        Some(BTreeMap::from([(
            "requested",
            "additional-elements:1".to_owned()
        )]))
    );
    assert_eq!(scope.types, before);
    assert!(typer.check_declared_type(&ty, &location).is_ok());
}

#[trace("TC-1339", "FR-534-AC-2")]
#[test]
fn local_clock_type_walk_denial_is_a_typed_refusal() {
    let scope = scope();
    let signatures = Signatures::default();
    let mut nodes = 0;
    let typer = Typer::new(
        &scope,
        &signatures,
        CheckingLimits::default(),
        &mut nodes,
        ClauseKind::Body,
        crate::check::family::fixtures::leaked_exec(),
    );
    let ty = ValueType::option(ValueType::Reference(
        crate::model::clock_reference::clock_reference_target(),
    ));
    let location = Location::at(Origin::Expression, &[3, 2]);

    // Find the owner's successful reservation count, then deny the first
    // allocation in the checker's own clock-reference walk.
    let owner_allocations = (0..32)
        .find(|successful| {
            fsv_failing_allocator::arm(*successful);
            let owner = scope.types.try_check_type(&ty);
            let denied = fsv_failing_allocator::disarm();
            denied.is_none() && matches!(owner, Err(TypeCheckError::Refused(_)))
        })
        .expect("the owner's bounded traversal fits within the probe");
    fsv_failing_allocator::arm(owner_allocations);
    let refusal = typer
        .check_declared_type(&ty, &location)
        .expect_err("the local worklist reservation is denied");
    let denied = fsv_failing_allocator::disarm();
    assert!(denied.is_some_and(|bytes| bytes >= core::mem::size_of::<&ValueType>()));
    assert_eq!(refusal.location, location);
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::TypeCheckAllocation(request)
            if *request == StorageRequest::new(1, StorageUnit::AdditionalElements)
    ));
}

#[trace("TC-1339", "FR-534-AC-3")]
#[test]
fn owner_storage_classes_and_units_survive_conversion() {
    let location = Location::at(Origin::Expression, &[3, 1]);
    for (amount, unit, name) in [
        (17, StorageUnit::Bytes, "bytes"),
        (29, StorageUnit::AdditionalElements, "additional-elements"),
    ] {
        let request = StorageRequest::new(amount, unit);
        for (error, expected, field, cause) in [
            (
                TypeCheckError::Allocation(request),
                CheckCause::TypeCheckAllocation(request),
                "requested",
                "allocation-failed",
            ),
            (
                TypeCheckError::Capacity(request),
                CheckCause::TypeCheckCapacity(request),
                "upstream",
                "reservation-size-overflow",
            ),
        ] {
            let refusal = SemanticCheckRefusal::from_type_check(&location, error);
            assert_eq!(refusal.location, location);
            match expected {
                CheckCause::TypeCheckAllocation(expected) => assert!(matches!(
                    refusal.cause.as_ref(),
                    CheckCause::TypeCheckAllocation(found) if *found == expected
                )),
                CheckCause::TypeCheckCapacity(expected) => assert!(matches!(
                    refusal.cause.as_ref(),
                    CheckCause::TypeCheckCapacity(found) if *found == expected
                )),
                _ => unreachable!("the expected type-check cause is a storage outcome"),
            }
            assert_eq!(
                refusal.cause.type_check_stage(),
                Some(CheckingStage::Typing)
            );
            assert_eq!(
                refusal.cause.code(),
                fsl_foundation::diagnostic::Code::ResourceExhausted
            );
            assert_eq!(refusal.cause.cause(), Some(cause));
            assert_eq!(
                refusal.cause.type_check_fields(),
                Some(BTreeMap::from([(field, format!("{name}:{amount}"))]))
            );
        }
    }
}

#[trace("TC-1339", "FR-534-AC-1")]
#[test]
fn declared_types_admit_float_keyed_collections_and_keep_missing_declaration_refusals() {
    use filament_semantic_value::declaration::{CompositeDeclaration, ObjectTypeDeclaration};
    let record = key("Record");
    let reference = object("Object");
    let types = TypeEnvironment::new(
        [CompositeDeclaration::new(
            record.clone(),
            "Record",
            CompositeShape::Tuple(vec![ValueType::Boolean]),
        )],
        [ObjectTypeDeclaration::new(
            reference.clone(),
            "Object",
            vec![],
        )],
    )
    .unwrap();
    let scope = scope_with_types(types);
    let signatures = Signatures::default();
    let mut nodes = 0;
    let typer = Typer::new(
        &scope,
        &signatures,
        CheckingLimits::default(),
        &mut nodes,
        ClauseKind::Body,
        crate::check::family::fixtures::leaked_exec(),
    );
    let location = Location::at(Origin::Expression, &[5, 2]);
    for ty in [
        ValueType::Boolean,
        ValueType::Integer,
        ValueType::Composite(record),
        ValueType::Reference(reference),
        ValueType::option(ValueType::option(ValueType::Integer)),
        ValueType::collection(CollectionType::new(
            CollectionKind::Sequence,
            ValueType::collection(CollectionType::new(
                CollectionKind::Set,
                ValueType::Integer,
                None,
            )),
            None,
        )),
    ] {
        assert!(typer.check_declared_type(&ty, &location).is_ok());
    }
    let ieee = || {
        ValueType::Float(filament_exact::FloatType::exact(
            filament_exact::IeeeWidth::Binary64,
        ))
    };
    let collection =
        |kind, element| ValueType::collection(CollectionType::new(kind, element, None));
    let map_of = |values| {
        ValueType::map(
            filament_exact::MapType::new(ValueType::Integer, values, None).expect("a leaf key"),
        )
    };
    // Set, bag and ordered-set element types holding a float leaf are
    // admitted: members compare by bit identity.
    for ty in [
        collection(CollectionKind::Set, ieee()),
        collection(CollectionKind::Bag, ieee()),
        collection(CollectionKind::OrderedSet, ieee()),
        collection(
            CollectionKind::Bag,
            collection(CollectionKind::Set, ValueType::option(ieee())),
        ),
        collection(CollectionKind::Sequence, map_of(ieee())),
    ] {
        assert!(typer.check_declared_type(&ty, &location).is_ok(), "{ty:?}");
    }
    // A missing declaration keeps its semantic cause and source location,
    // directly and beneath float-keyed collection layers.
    for ty in [
        ValueType::Composite(key("Missing")),
        ValueType::Reference(object("Missing")),
        collection(
            CollectionKind::Bag,
            collection(CollectionKind::Set, ValueType::Composite(key("Missing"))),
        ),
        collection(
            CollectionKind::OrderedSet,
            collection(CollectionKind::Bag, ValueType::Reference(object("Missing"))),
        ),
    ] {
        let refusal = typer
            .check_declared_type(&ty, &location)
            .expect_err("a missing declaration refuses");
        assert_eq!(refusal.location, location);
        assert_eq!(
            refusal.cause.code(),
            fsl_foundation::diagnostic::Code::MissingDeclaration
        );
        assert_eq!(refusal.cause.cause(), Some("missing-name"));
    }
    // More than one possible semantic failure: the bag's element and the
    // set's element each hold a map and an IEEE float. The outer layer's
    // refusal is reported.
    let competing = collection(
        CollectionKind::Bag,
        collection(CollectionKind::Set, map_of(ValueType::option(ieee()))),
    );
    let refusal = typer
        .check_declared_type(&competing, &location)
        .expect_err("the outer layer's ineligible operator refuses");
    assert_eq!(refusal.location, location);
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::OperatorIneligible)
    ));
}
