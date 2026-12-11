// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tests whose checked-value construction belongs to the check crate.

use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::operation::{OperationDeclaration, OperationLookup, OperationTable};
use filament_exact::EffectiveId;
use filament_semantic_value::declaration::{ObjectTypeDeclaration, TypeEnvironment};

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
    let unadmitted = EffectiveId::new(
        None,
        filament_exact::OriginalDeclarationKey::new("test", "n7"),
    );
    let mut table = OperationTable::default();
    filament_checked::construct::declare_operations(&mut table, unadmitted.clone(), vec![ship()]);
    let types = TypeEnvironment::new([], []).expect("an empty environment admits");
    assert_eq!(
        table.resolve(&types, unadmitted.clone(), "ship"),
        OperationLookup::Missing
    );
}

/// The same operation filed under an admitted object type resolves to
/// it, declared by that type.
#[test]
fn an_operation_of_an_admitted_type_resolves_declared() {
    let admitted = EffectiveId::new(
        None,
        filament_exact::OriginalDeclarationKey::new("test", "n8"),
    );
    let mut table = OperationTable::default();
    filament_checked::construct::declare_operations(&mut table, admitted.clone(), vec![ship()]);
    let types = TypeEnvironment::new(
        [],
        [ObjectTypeDeclaration::new(admitted.clone(), "M::A", vec![])],
    )
    .expect("one object type admits");
    assert_eq!(
        table.resolve(&types, admitted.clone(), "ship"),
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
            vec![("maybe".to_owned(), ValueType::option(ValueType::Integer))],
            None,
            OperationEffect::default(),
        ),
        &[true],
    );
    let types = TypeEnvironment::new([], []).expect("an empty environment admits");
    let mut omitted_references =
        References::over_for_test(&[], &types, &[]).expect("empty declared catalog");
    let omitted = admit_parameters_for_test(&mut omitted_references, &operation, &[])
        .expect("an optional argument may be omitted");
    let mut explicit_references =
        References::over_for_test(&[], &types, &[]).expect("empty declared catalog");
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
    assert_eq!(format!("{omitted_value:?}"), format!("{explicit_value:?}"));
}
