// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consumer checks for the shared canonical value codec.
use filament_exact::*;
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use fsl_foundation::value_wire::*;
use fsl_package_base::CheckedPackage;

#[cfg(test)]
use crate::test_support::{fixture_bounds, fixture_storage};

#[cfg(test)]
fn limits() -> fsl_foundation::identity_text::WireLimits<'static> {
    fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage())
}

#[cfg(test)]
fn none(payload_type: ValueType) -> Value {
    OptionValue::construct(payload_type, None, fixture_bounds(), fixture_storage())
        .completed()
        .expect("an empty option admits")
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_canonical::Limits;
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::declaration::FieldDeclaration;
    use ix_trace_rs::trace;

    fn package() -> CheckedPackage {
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = TypeEnvironment::bounded(
            [CompositeDeclaration::new(
                crate::fixture_node(1),
                "StringHolder",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "value",
                    ValueType::String,
                    Presence::Required,
                )]),
            )],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
        .expect("the String holder type is valid");
        CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    filament_semantic_value::checking::CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .expect("the String holder package checks"),
        )
    }

    #[trace("FR-056-AC-23")]
    #[test]
    fn native_string_values_round_trip_in_the_closed_canonical_form() {
        let package = package();
        for text in ["ascii", "λ雪", "", "550e8400-e29b-41d4-a716-446655440000"] {
            let encoded = encode_element(&Value::string(text, fixture_bounds(), fixture_storage()).unwrap(), &limits()).unwrap();
            let expected = String::from_utf8(
                filament_canonical::to_vec(
                    &serde_json::json!({"kind": "string", "text": text}),
                    Limits::new(u64::MAX),
                )
                .unwrap(),
            )
            .unwrap();
            assert_eq!(encoded.get(), expected);
            let document = filament_canonical::read(encoded.get().as_bytes(), u64::MAX).unwrap();
            validate_element_shape(document.root(), &limits()).unwrap();
            match decode_element(
                document.root(),
                ValueWireContext::new(package.checked().scope().types(), limits()),
            )
            .unwrap()
            {
                Value::String(decoded) => assert_eq!(decoded.as_str(), text),
                other => panic!("decoded native String as {other:?}"),
            }
        }
    }

    #[trace("FR-056-AC-23")]
    #[test]
    fn native_string_wire_refuses_extra_members_and_lone_surrogates() {
        let extra =
            filament_canonical::read(br#"{"kind":"string","text":"x","extra":true}"#, u64::MAX)
                .unwrap();
        assert!(validate_element_shape(extra.root(), &limits()).is_err());

        assert!(
            filament_canonical::read(br#"{"kind":"string","text":"\ud800"}"#, u64::MAX,).is_err()
        );
    }

    #[trace("FR-056-AC-23")]
    #[test]
    fn native_string_type_uses_a_string_leaf_tag() {
        let package = package();
        let value = none(ValueType::String);
        let encoded = encode_element(&value, &limits()).unwrap();
        assert!(encoded
            .get()
            .contains(r#""payload_type":{"kind":"string"}"#));
        let document = filament_canonical::read(encoded.get().as_bytes(), u64::MAX).unwrap();
        match decode_element(
            document.root(),
            ValueWireContext::new(package.checked().scope().types(), limits()),
        )
        .unwrap()
        {
            Value::Option(option) => assert_eq!(option.payload_type(), &ValueType::String),
            other => panic!("decoded String type leaf in {other:?}"),
        }
    }

    /// `Money <- TaxedMoney`, each with an `amount` and the child's `tax`, and
    /// a `Pair` of two `Money`, in a checked package.
    fn money_package() -> (CheckedPackage, [filament_exact::NodeKey; 3]) {
        use filament_semantic_value::declaration::FieldDeclaration;
        let [money, taxed, pair] = [1, 2, 3].map(crate::fixture_node);
        let field =
            |name: &str, value_type| FieldDeclaration::new(name, value_type, Presence::Required);
        let types = TypeEnvironment::bounded(
            [
                CompositeDeclaration::new(
                    money.clone(),
                    "Money",
                    CompositeShape::Record(vec![field("amount", ValueType::Integer)]),
                ),
                CompositeDeclaration::new(
                    taxed.clone(),
                    "TaxedMoney",
                    CompositeShape::Record(vec![
                        field("amount", ValueType::Integer),
                        field("tax", ValueType::Integer),
                    ]),
                )
                .with_supertypes(vec![money.clone()]),
                CompositeDeclaration::new(
                    pair.clone(),
                    "Pair",
                    CompositeShape::Record(vec![
                        field("first", ValueType::Composite(money.clone())),
                        field("second", ValueType::Composite(money.clone())),
                    ]),
                ),
            ],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
        .expect("the records admit");
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types;
        let package = CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    filament_semantic_value::checking::CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .expect("the package checks"),
        );
        (package, [money, taxed, pair])
    }

    /// FR-359-AC-9 (TC-1002): a deciding element holding a child record at
    /// an ancestor-typed record field, `Option` payload or collection element
    /// decodes to the same typed value, keeping its own declaration, and
    /// encodes to the same bytes. An unrelated record at the slot refuses.
    #[trace("FR-359-AC-9", "TC-1002")]
    #[test]
    fn a_child_record_at_an_ancestor_slot_round_trips() {
        let (package, [money, taxed, pair]) = money_package();
        let types = package.checked().scope().types();
        let int = |value: i64| Value::Integer(Integer::from(value));
        let plain = types
            .record(
                money.clone(),
                vec![("amount", FieldValue::Present(int(1)))],
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap();
        let child = types
            .record(
                taxed.clone(),
                vec![
                    ("amount", FieldValue::Present(int(1))),
                    ("tax", FieldValue::Present(int(2))),
                ],
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap();
        let (bounds, storage) = crate::shared_wire::serde_context();
        let copy = |value: &Value| value.checked_copy(bounds, storage).unwrap();
        let holder = types
            .record(
                pair,
                vec![
                    ("first", FieldValue::Present(copy(&child))),
                    ("second", FieldValue::Present(copy(&plain))),
                ],
                bounds,
                storage,
            )
            .unwrap();
        let option = OptionValue::construct_admitted(
            ValueType::Composite(money.clone()),
            Some(copy(&child)),
            bounds,
            storage,
        )
        .completed()
        .expect("the option admits");
        let collection = filament_exact::form_collection(
            &CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Composite(money),
                Some(CardinalityBound::new(0, 4).unwrap()),
            ),
            vec![copy(&child), plain],
            bounds,
            storage,
        )
        .completed()
        .expect("the collection admits");
        for value in [holder, option, collection] {
            let encoded = encode_element(&value, &limits()).unwrap();
            let document = filament_canonical::read(encoded.get().as_bytes(), u64::MAX).unwrap();
            let decoded = decode_element(
                document.root(),
                ValueWireContext::new(package.checked().scope().types(), limits()),
            )
            .unwrap();
            assert_eq!(
                filament_exact::compare_keys(&decoded, &value, fixture_bounds(), fixture_storage()).unwrap(),
                Some(std::cmp::Ordering::Equal),
                "the decoded value is the encoded one"
            );
            let again = encode_element(&decoded, &limits()).unwrap();
            assert_eq!(
                again.get(),
                encoded.get(),
                "a decode then an encode is stable"
            );
        }
        // The child's own declaration is what the document names.
        let encoded = encode_element(&child, &limits()).unwrap();
        let spelled = crate::id_text::node_text(&taxed, &limits()).unwrap();
        let escaped = serde_json::to_string(&spelled).unwrap();
        assert!(encoded.get().contains(escaped.trim_matches('"')));
    }

    #[trace("FR-056-AC-23")]
    #[test]
    fn existing_wire_kind_strings_remain_unchanged() {
        let encoded = encode_element(&Value::Boolean(true), &limits()).unwrap();
        assert_eq!(encoded.get(), r#"{"kind":"boolean","value":true}"#);
    }
}

/// The limits a text payload is re-admitted and a collection re-formed
/// under. Both are already bounded by the size of the document they were
/// read from, so no limit here cuts them shorter.
#[cfg(test)]
mod carried_quantity_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn carried() -> filament_exact::ValueType {
        let unit = filament_exact::UnitId::Declared(crate::test_support::fixture_key(
            "fixture",
            vec![filament_exact::PathSegment::Text("unit".into())],
            5,
        ));
        let domain = filament_exact::IntegerInterval::construct(
            filament_exact::Integer::from(-2_i64),
            filament_exact::Integer::from(2_i64),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("an interval");
        filament_exact::ValueType::CarriedQuantity(
            filament_exact::StorageBox::admitted(
                filament_exact::CarriedQuantityType::new(
                    unit,
                    filament_exact::QuantityCarrier::Integer {
                        domain,
                        rounding: filament_exact::RoundingMode::Exact,
                    },
                ),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("a carried quantity type"),
        )
    }

    /// FR-497: the strict-reader wire has no form for a carried quantity yet,
    /// so none is written.
    #[trace("FR-497-AC-2")]
    #[test]
    fn a_carried_quantity_has_no_leaf_wire_form() {
        assert!(encode_element(&none(carried()), &limits()).is_err());
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::*;
    use crate::test_clock_reference::clock_reference;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: the cause wire has no form for a clock-place reference
    /// value or type, so neither is written.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_has_no_cause_wire_form() {
        assert!(encode_element(&none(ValueType::ClockReference), &limits()).is_err());
        assert!(encode_element(&clock_reference(), &limits()).is_err());
    }
}
