// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private-consumer controls use the owner's thread-local allocator fixture.
use super::*;
use crate::check::test_exact::{
    bounds, collection_of, effective_id, node_key_of, option_of, scope_over, storage,
    type_environment,
};
use filament_exact::{PhysicalStop, Stop};
use filament_semantic_value::declaration::TypeCheckError;
use ix_trace_rs::trace;

fn scope() -> Scope {
    scope_over(type_environment([], []))
}

fn key(name: &str) -> NodeKey {
    node_key_of(
        "declared-type-test",
        vec![filament_exact::PathSegment::Text(name.to_owned())],
        0,
    )
    .expect("an admissible fixture key")
}

fn object(name: &str) -> EffectiveId {
    effective_id(None, "declared-type-test", name)
}

#[trace("TC-1339", "FR-534-AC-2", "FR-534-AC-4")]
#[test]
fn owner_traversal_denial_retains_request_and_allows_identical_retry() {
    let scope = scope();
    let before = scope
        .types
        .checked_copy(bounds(), storage())
        .expect("within the fixture limits");
    let signatures = Signatures::default();
    let mut nodes = 0;
    let typer = Typer::new(
        &scope,
        &signatures,
        CheckingLimits::default(),
        &mut nodes,
        ClauseKind::Body,
    );
    let ty = option_of(ValueType::Integer);
    let location = Location::at(Origin::Expression, &[2, 4]);
    let fresh = typer.check_declared_type(&ty, &location);
    assert!(fresh.is_ok());
    fsv_failing_allocator::arm(0);
    let owner_failure = scope.types.try_check_type(&ty, bounds(), storage());
    let owner_denied = fsv_failing_allocator::disarm();
    let Err(TypeCheckError::Stopped(Stop::Physical(request))) = owner_failure else {
        panic!("the owner must expose the denied traversal request");
    };
    let PhysicalStop::Allocation { requested_bytes } = request else {
        panic!("the denied request is an allocation");
    };
    assert_eq!(owner_denied, Some(requested_bytes));
    fsv_failing_allocator::arm(0);
    let failed = typer.check_declared_type(&ty, &location);
    let denied = fsv_failing_allocator::disarm();
    assert_eq!(denied, owner_denied);
    let failure = failed.expect_err("the real owner root-worklist reservation must fail");
    assert_eq!(failure.location, location);
    assert!(matches!(
        failure.cause.as_ref(),
        CheckCause::TypeCheckStorage(found) if *found == request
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
            format!("bytes:{requested_bytes}")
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
    );
    let ty = option_of(ValueType::Reference(
        crate::model::clock_reference::clock_reference_target(bounds(), storage())
            .expect("within the fixture limits"),
    ));
    let location = Location::at(Origin::Expression, &[3, 2]);

    // Find the owner's successful reservation count, then deny the first
    // allocation in the checker's own clock-reference walk.
    let owner_allocations = (0..32)
        .find(|successful| {
            fsv_failing_allocator::arm(*successful);
            let owner = scope.types.try_check_type(&ty, bounds(), storage());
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
        CheckCause::TypeCheckStorage(PhysicalStop::Allocation { requested_bytes })
            if *requested_bytes == core::mem::size_of::<&ValueType>()
    ));
}

#[trace("TC-1339", "FR-534-AC-3")]
#[test]
fn owner_storage_classes_survive_conversion() {
    let location = Location::at(Origin::Expression, &[3, 1]);
    for (amount, name) in [(17_usize, "bytes"), (29, "bytes")] {
        for (request, field, value, cause) in [
            (
                PhysicalStop::Allocation {
                    requested_bytes: amount,
                },
                "requested",
                format!("{name}:{amount}"),
                "allocation-failed",
            ),
            (
                PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Exact(amount as u64),
                },
                "upstream",
                format!("{:?}", filament_exact::Needed::Exact(amount as u64)),
                "reservation-size-overflow",
            ),
        ] {
            let refusal = SemanticCheckRefusal::from_type_check(
                &location,
                TypeCheckError::Stopped(Stop::Physical(request.clone())),
            );
            assert_eq!(refusal.location, location);
            assert!(matches!(
                refusal.cause.as_ref(),
                CheckCause::TypeCheckStorage(found) if *found == request
            ));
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
                Some(BTreeMap::from([(field, value)]))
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
    let types = type_environment(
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
    );
    let scope = scope_over(types);
    let signatures = Signatures::default();
    let mut nodes = 0;
    let typer = Typer::new(
        &scope,
        &signatures,
        CheckingLimits::default(),
        &mut nodes,
        ClauseKind::Body,
    );
    let location = Location::at(Origin::Expression, &[5, 2]);
    for ty in [
        ValueType::Boolean,
        ValueType::Integer,
        ValueType::Composite(record),
        ValueType::Reference(reference),
        option_of(option_of(ValueType::Integer)),
        collection_of(CollectionType::new(
            CollectionKind::Sequence,
            collection_of(CollectionType::new(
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
        |kind, element| collection_of(CollectionType::new(kind, element, None));
    let map_of = |values| {
        crate::check::test_exact::map_of(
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
            collection(CollectionKind::Set, option_of(ieee())),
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
        collection(CollectionKind::Set, map_of(option_of(ieee()))),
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
