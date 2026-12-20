// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tests whose checked-value construction belongs to the check crate.

use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::operation::{OperationDeclaration, OperationLookup, OperationTable};
use crate::check::test_exact::{
    bounds, effective_id, option_of, storage, type_environment,
};
use filament_semantic_value::declaration::ObjectTypeDeclaration;

fn ship() -> OperationDeclaration {
    filament_checked::construct::operation_declaration(
        "ship",
        Vec::new(),
        None,
        OperationEffect::default(),
    )
}

/// An operation filed under a key the environment admits as no object
/// type is never visible: resolving it from that same key is `Missing`,
/// though `conforms` is reflexive.
#[test]
fn an_operation_of_an_unadmitted_type_resolves_missing() {
    let unadmitted = effective_id(None, "test", "n7");
    let mut table = OperationTable::default();
    filament_checked::construct::declare_operations(&mut table, unadmitted.clone(), vec![ship()]);
    let types = type_environment([], []);
    assert_eq!(
        table
            .resolve(&types, unadmitted.clone(), "ship", bounds(), storage())
            .expect("within the fixture limits"),
        OperationLookup::Missing
    );
}

/// The same operation filed under an admitted object type resolves to
/// it, declared by that type.
#[test]
fn an_operation_of_an_admitted_type_resolves_declared() {
    let admitted = effective_id(None, "test", "n8");
    let mut table = OperationTable::default();
    filament_checked::construct::declare_operations(&mut table, admitted.clone(), vec![ship()]);
    let types = type_environment(
        [],
        [ObjectTypeDeclaration::new(admitted.clone(), "M::A", vec![])],
    );
    assert_eq!(
        table
            .resolve(&types, admitted.clone(), "ship", bounds(), storage())
            .expect("within the fixture limits"),
        OperationLookup::Declared {
            declaring: admitted,
            operation: &ship(),
        }
    );
}

#[test]
fn omitted_optional_parameter_is_the_same_value_as_explicit_absent() {
    use filament_checked::construct;
    use filament_exact::ValueType;
    use fsl_semantics_model::model::observation::{
        admit_parameters_for_test, References, SnapshotValue,
    };

    let operation = construct::operation_declaration_with_optional_parameters(
        construct::operation_declaration(
            "sample",
            vec![("maybe".to_owned(), option_of(ValueType::Integer))],
            None,
            OperationEffect::default(),
        ),
        &[true],
    );
    let types = type_environment([], []);
    let mut omitted_references =
        References::over_for_test(&[], &types, &[], bounds(), storage()).expect("empty declared catalog");
    let omitted = admit_parameters_for_test(&mut omitted_references, &operation, &[])
        .expect("an optional argument may be omitted");
    let mut explicit_references =
        References::over_for_test(&[], &types, &[], bounds(), storage()).expect("empty declared catalog");
    let explicit = admit_parameters_for_test(
        &mut explicit_references,
        &operation,
        &[("maybe".to_owned(), SnapshotValue::absent())],
    )
    .expect("an explicit absent optional argument admits");
    let [(omitted_name, omitted_value)] = omitted.as_slice() else {
        panic!("the optional parameter is materialized at full arity");
    };
    let [(explicit_name, explicit_value)] = explicit.as_slice() else {
        panic!("the explicit optional parameter is materialized at full arity");
    };
    assert_eq!(omitted_name, explicit_name);
    assert!(matches!(
        filament_exact::member_equal(omitted_value, explicit_value, bounds(), storage()),
        filament_exact::Outcome::Completed(true)
    ));
    assert!(matches!(
        explicit_value,
        filament_exact::Value::Option(option) if option.payload().is_none()
    ));
}
