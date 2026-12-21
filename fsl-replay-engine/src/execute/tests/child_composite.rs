// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-359-AC-9 (TC-1002): a replay argument holding a record whose
//! most-specific type conforms to its parameter's declared record type is
//! decoded by the declaration it names and admitted at the parameter, at the
//! top, as an `Option` payload and as a collection element. A record that
//! does not conform refuses `WrongValueKind` naming the parameter.

use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, Integer, NodeKey, Presence, Value, ValueType,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
};
use fsl_package::CheckedPackage;
use ix_trace_rs::trace;

use super::{default_run, refused_parameter, WitnessValue};
use crate::execute::argument::convert_arguments;
use fsl_replay_base::witness::{WitnessField, WitnessSlot};

fn key(label: &str) -> NodeKey {
    NodeKey::construct(
        "fixture".to_owned(),
        vec![filament_exact::PathSegment::Text(label.to_owned())],
        0,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("a fixture node")
}

fn record(label: &str, fields: &[&str], supertypes: &[&str]) -> CompositeDeclaration {
    CompositeDeclaration::new(
        key(label),
        label,
        CompositeShape::Record(
            fields
                .iter()
                .map(|name| FieldDeclaration::new(*name, ValueType::Integer, Presence::Required))
                .collect(),
        ),
    )
    .with_supertypes(supertypes.iter().map(|label| key(label)).collect())
}

/// `Money <- TaxedMoney <- GiftTaxedMoney` and the unrelated `Fee`.
fn package() -> CheckedPackage {
    let types = TypeEnvironment::bounded(
        [
            record("Money", &["amount_minor"], &[]),
            record("TaxedMoney", &["amount_minor", "tax_minor"], &["Money"]),
            record(
                "GiftTaxedMoney",
                &["amount_minor", "tax_minor", "wrap_minor"],
                &["TaxedMoney"],
            ),
            record("Fee", &["fee_minor"], &[]),
        ],
        [],
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        &fsl_replay_base::test_support::fixture_bounds(),
        &fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the records admit");
    let mut declarations = fsl_semantics::check::PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = types;
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

fn witness(label: &str, fields: &[(&str, i64)]) -> WitnessValue {
    WitnessValue::Record {
        declaration: key(label).clone(),
        fields: fields
            .iter()
            .map(|(name, value)| WitnessField {
                name: (*name).to_owned(),
                slot: WitnessSlot::Present(WitnessValue::ExactInteger(Integer::from(*value))),
            })
            .collect(),
    }
}

fn taxed() -> WitnessValue {
    witness("TaxedMoney", &[("amount_minor", 100), ("tax_minor", 20)])
}

fn gift() -> WitnessValue {
    witness(
        "GiftTaxedMoney",
        &[("amount_minor", 100), ("tax_minor", 20), ("wrap_minor", 3)],
    )
}

fn plain() -> WitnessValue {
    witness("Money", &[("amount_minor", 100)])
}

fn composite(label: &str) -> ValueType {
    ValueType::Composite(key(label))
}

/// The one argument `value` converted at the parameter type `declared`.
fn converted(value: WitnessValue, declared: ValueType) -> Result<Value, usize> {
    match convert_arguments(
        &package(),
        &[declared],
        &[value],
        &mut default_run(),
        &crate::execute::argument::ReferenceModel::unselected(),
    ) {
        Ok(mut converted) => Ok(converted.values.remove(0)),
        Err(stopped) => Err(refused_parameter(&stopped)
            .unwrap_or_else(|| panic!("a wrong-value-kind refusal, not {stopped:?}"))),
    }
}

fn declaration_of(value: &Value) -> NodeKey {
    match value {
        Value::Composite(composite) => composite.declaration().clone(),
        other => panic!("a record, not {other:?}"),
    }
}

/// A child, and a grandchild, is admitted at a parameter naming an ancestor
/// and keeps its own declaration and fields.
#[trace("FR-359-AC-9", "TC-1002")]
#[test]
fn a_child_record_is_admitted_at_an_ancestor_typed_parameter() {
    let child = converted(taxed(), composite("Money")).expect("a TaxedMoney at Money");
    assert_eq!(declaration_of(&child), key("TaxedMoney"));
    let Value::Composite(held) = &child else {
        unreachable!();
    };
    assert_eq!(held.slots().len(), 2, "the child's own two fields");
    for slot in ["Money", "TaxedMoney"] {
        let grandchild = converted(gift(), composite(slot)).expect("a Gift at an ancestor");
        assert_eq!(declaration_of(&grandchild), key("GiftTaxedMoney"));
    }
    let same = converted(plain(), composite("Money")).expect("a Money at Money");
    assert_eq!(declaration_of(&same), key("Money"));
}

/// A record that is only an ancestor of the slot's type, an unrelated
/// record, or a record missing a field of its own type refuses
/// `WrongValueKind` naming the parameter.
#[trace("FR-359-AC-9", "TC-1002")]
#[test]
fn a_record_that_does_not_conform_refuses_wrong_value_kind() {
    assert_eq!(
        converted(taxed(), composite("GiftTaxedMoney")).err(),
        Some(0)
    );
    assert_eq!(converted(plain(), composite("TaxedMoney")).err(), Some(0));
    assert_eq!(
        converted(witness("Fee", &[("fee_minor", 1)]), composite("Money")).err(),
        Some(0)
    );
    assert_eq!(
        converted(
            witness("TaxedMoney", &[("amount_minor", 100)]),
            composite("Money")
        )
        .err(),
        Some(0),
        "a TaxedMoney without tax_minor is not a TaxedMoney"
    );
}

/// The same records as the payload of an `Option` and as an element of a
/// `Sequence`, a `Set` and a `Bag`, each keeping its own declaration.
#[trace("FR-359-AC-9", "TC-1002")]
#[test]
fn a_child_record_is_admitted_as_a_payload_and_as_an_element() {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    let option = converted(
        WitnessValue::Option(Some(Box::new(taxed()))),
        ValueType::option(composite("Money"), &bounds, &storage).unwrap(),
    )
    .expect("a TaxedMoney in an Option<Money>");
    let Value::Option(option) = &option else {
        panic!("an option");
    };
    assert_eq!(
        declaration_of(option.payload().expect("present")),
        key("TaxedMoney")
    );
    assert!(converted(
        WitnessValue::Option(Some(Box::new(witness("Fee", &[("fee_minor", 1)])))),
        ValueType::option(composite("Money"), &bounds, &storage).unwrap(),
    )
    .is_err());
    for kind in [
        CollectionKind::Sequence,
        CollectionKind::Set,
        CollectionKind::Bag,
        CollectionKind::OrderedSet,
    ] {
        let declared = || {
            ValueType::collection(
                CollectionType::new(
                    kind,
                    composite("Money"),
                    Some(CardinalityBound::new(0, 4).unwrap()),
                ),
                &bounds,
                &storage,
            )
            .unwrap()
        };
        let elements = vec![taxed(), plain()];
        let value = match kind {
            CollectionKind::Sequence => WitnessValue::Sequence(elements),
            CollectionKind::Set => WitnessValue::Set(elements),
            CollectionKind::Bag => WitnessValue::Bag(elements),
            CollectionKind::OrderedSet => WitnessValue::OrderedSet(elements),
        };
        let formed = converted(value, declared()).unwrap_or_else(|_| panic!("{kind:?}"));
        let Value::Collection(collection) = &formed else {
            panic!("a collection");
        };
        let mut keys: Vec<NodeKey> = collection.elements().iter().map(declaration_of).collect();
        assert_eq!(
            keys.len(),
            2,
            "{kind:?} holds both: a child is not its parent"
        );
        keys.sort();
        let mut expected = [key("Money"), key("TaxedMoney")];
        expected.sort();
        assert_eq!(keys, expected);
        let bad = converted(
            match kind {
                CollectionKind::Sequence => {
                    WitnessValue::Sequence(vec![witness("Fee", &[("fee_minor", 1)])])
                }
                CollectionKind::Set => WitnessValue::Set(vec![witness("Fee", &[("fee_minor", 1)])]),
                CollectionKind::Bag => WitnessValue::Bag(vec![witness("Fee", &[("fee_minor", 1)])]),
                CollectionKind::OrderedSet => {
                    WitnessValue::OrderedSet(vec![witness("Fee", &[("fee_minor", 1)])])
                }
            },
            declared(),
        );
        assert!(bad.is_err(), "{kind:?}: an unrelated record is refused");
    }
}

/// A record whose `declaration` digest names no checked composite refuses
/// `WrongValueKind` naming the parameter: the digest is looked up, never
/// minted into a key.
#[trace("FR-359-AC-9", "TC-1002")]
#[test]
fn a_record_naming_an_unknown_declaration_refuses_wrong_value_kind() {
    let unknown = witness("NoSuchRecord", &[("amount_minor", 1)]);
    assert_eq!(converted(unknown, composite("Money")).err(), Some(0));
}
