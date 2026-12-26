// SPDX-License-Identifier: AGPL-3.0-or-later
//! The text of check refusals and the source spelling of value types.

use super::{check_message, signature_source, value_type_source};
use filament_exact::{Integer, IntegerInterval, ValueType};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_foundation::diagnostic::unit_spelling;
use fsl_foundation::{Code, Span};
use fsl_semantics::check::Edge;
use fsl_semantics::check::{
    CheckCause, HybridCause, ProtocolAnchorCause, RefinementCause, RefinementRefusal,
    RefusedProtocolDependency, RowClass, SemanticCheckRefusal,
};
use crate::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;

#[trace("FR-135-AC-2", "FR-136-AC-2")]
#[test]
fn refinement_missing_row_messages_name_the_missing_subject() {
    let refusal = |cause| SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
            refinement: "ClientChargesOnce".to_owned(),
            span: Span { start: 0, end: 1 },
            cause,
        }))),
    };
    let refusals = [
        refusal(RefinementCause::MissingRow {
            class: RowClass::Step,
            name: "Client::Payment::retry".to_owned(),
        }),
        refusal(RefinementCause::MissingRow {
            class: RowClass::Object,
            name: "Spec::Payment".to_owned(),
        }),
        refusal(RefinementCause::Unresolved {
            name: "X".to_owned(),
            held_by: None,
        }),
    ];
    let expected = [
        "the refinement has no step row for `Client::Payment::retry`",
        "the refinement has no object row for `Spec::Payment`",
        "the refinement refers to unresolved name `X`",
    ];
    let messages = refusals
        .iter()
        .map(|refusal| check_message(std::slice::from_ref(refusal)))
        .collect::<Vec<_>>();

    for (message, expected) in messages.iter().zip(expected) {
        assert!(message.contains(expected), "{message}");
        assert!(
            !message.ends_with("in `refinement ClientChargesOnce`"),
            "{message}"
        );
    }
    assert_ne!(messages[0], messages[1]);
    assert_ne!(messages[0], messages[2]);
    assert_ne!(messages[1], messages[2]);
}

/// FR-447: a hybrid checker refusal may belong to a temporal claim, so
/// its message must not identify every cause as a hybrid declaration.
#[trace("FR-447-AC-3")]
#[test]
fn hybrid_claim_refusal_message_does_not_mislabel_its_declaration() {
    let refusal = SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::Hybrid(Box::new(
            HybridCause::UnsupportedClock {
                span: Span { start: 0, end: 12 },
            },
        ))),
    };
    let message = check_message(&[refusal]);
    assert!(message.contains("temporal claim"), "{message}");
    assert!(!message.contains("in a `hybrid` declaration"), "{message}");
}

/// A map and a bounded quantity spell their kind, bounds and unit in a
/// refusal. No FSL criterion governs the spelling of these two types (the
/// source-syntax spelling is a message aid); filament-exact FR-386 and FR-387
/// define the types.
#[test]
fn map_bounded_and_carried_quantity_types_have_a_source_spelling() {
    let (bounds, storage) = (fixture_bounds(), fixture_storage());
    let spelling = fsl_foundation::diagnostic::Spelling::new(bounds, storage);
    let map = |bound| {
        ValueType::map(
            filament_exact::MapType::new(ValueType::String, ValueType::Boolean, bound)
                .expect("a leaf key"),
            bounds,
            storage,
        )
        .expect("a map type")
    };
    assert_eq!(value_type_source(&map(None)), "Map<String, Boolean>");
    let bound = filament_exact::CardinalityBound::new(1, 4).expect("a bound");
    assert_eq!(
        value_type_source(&map(Some(bound))),
        "Map<String, Boolean>[1, 4]"
    );
    let unit = || {
        filament_exact::UnitId::Declared(crate::test_support::fixture_key(
            "fixture",
            vec![filament_exact::PathSegment::Text("unit".into())],
            5,
        ))
    };
    let unit_text = unit_spelling(&unit(), &spelling).expect("a unit spelling");
    let bounded = ValueType::bounded_quantity(
        filament_exact::BoundedQuantityType::construct(unit(), None, None, bounds, storage)
            .expect("an unbounded bounded quantity type"),
        bounds,
        storage,
    )
    .expect("a bounded quantity type");
    assert_eq!(
        value_type_source(&bounded),
        format!("BoundedQuantity[{unit_text}]")
    );
    // FR-497: the rounding mode sits inside the carrier bracket.
    let carried = |carrier| {
        ValueType::carried_quantity(
            filament_exact::CarriedQuantityType::new(unit(), carrier),
            bounds,
            storage,
        )
        .expect("a carried quantity type")
    };
    let decimal = filament_exact::DecimalType::from_bounds(
        filament_exact::Integer::from(-100_i64),
        filament_exact::Integer::from(100_i64),
        2,
        2,
        filament_exact::RoundingMode::Exact,
        bounds,
        storage,
    )
    .expect("within the fixture bounds")
    .expect("a decimal type");
    assert_eq!(
        value_type_source(&carried(filament_exact::QuantityCarrier::Decimal(decimal))),
        format!("Quantity<{unit_text}, Decimal[-100, 100; 2, 2; exact]>")
    );
    let interval = |low: i64, high: i64| {
        filament_exact::IntegerInterval::construct(
            filament_exact::Integer::from(low),
            filament_exact::Integer::from(high),
            bounds,
            storage,
        )
        .expect("an interval")
    };
    assert_eq!(
        value_type_source(&carried(filament_exact::QuantityCarrier::Integer {
            domain: interval(-2, 2),
            rounding: filament_exact::RoundingMode::NearestEven,
        })),
        format!("Quantity<{unit_text}, Int[-2, 2; nearest-even]>")
    );
    // A Rational[..] carrier names no mode (FR-497).
    let rational = filament_exact::RationalDomain::construct(
        interval(-3, 7),
        interval(1, 12),
        bounds,
        storage,
    )
    .expect("a positive denominator");
    assert_eq!(
        value_type_source(&carried(filament_exact::QuantityCarrier::Rational(
            rational
        ))),
        format!("Quantity<{unit_text}, Rational[-3, 7; 1, 12]>")
    );
}

#[trace("TC-1065", "FR-218-AC-31")]
#[test]
fn predicate_join_refusal_messages_name_each_function_failure() {
    let span = Span { start: 0, end: 0 };
    let cases = [
        (
            ProtocolAnchorCause::JoinFunctionMissing {
                parallel: "Workers".to_owned(),
                function: "done".to_owned(),
                span,
            },
            "parallel `Workers` joins on predicate `done`, but no function declaration resolves",
        ),
        (
            ProtocolAnchorCause::JoinFunctionKind {
                parallel: "Workers".to_owned(),
                function: "done".to_owned(),
                kind: "predicate",
                span,
            },
            "parallel `Workers` joins on predicate `done`, which resolves to a `predicate`, not a function",
        ),
        (
            ProtocolAnchorCause::JoinFunctionType {
                parallel: "Workers".to_owned(),
                function: "done".to_owned(),
                expected_parameters: vec![ValueType::Boolean, ValueType::Boolean]
                    .into_boxed_slice(),
                actual_parameters: vec![ValueType::Int(
                    IntegerInterval::construct(
                        Integer::from(0_i64),
                        Integer::from(3_i64),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .unwrap(),
                )]
                .into_boxed_slice(),
                expected_result: Box::new(ValueType::Boolean),
                actual_result: Box::new(ValueType::Integer),
                span,
            },
            "parallel `Workers` joins on predicate `done` with signature (Int[0, 3]) -> Integer; expected (Boolean, Boolean) -> Boolean",
        ),
    ];

    for (cause, expected) in cases {
        let refusal = SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(cause))),
        };
        let message = check_message(&[refusal]);
        assert!(message.ends_with(expected), "{message}");
    }
}

/// FR-509-AC-2: a channel interval with its lower count above its upper
/// count renders both counts and the channel in the refusal message.
#[trace("FR-509-AC-2", "TC-1304")]
#[test]
fn channel_delivery_range_message_names_the_channel_and_both_counts() {
    let refusal = SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
            ProtocolAnchorCause::ChannelDeliveryRange {
                channel: "Pay".to_owned(),
                lower: 4,
                upper: 3,
                span: Span { start: 4, end: 9 },
            },
        ))),
    };
    let message = check_message(&[refusal]);
    assert!(
        message
            .ends_with("channel `Pay` delivers between 4 and 3, the lower count above the upper"),
        "{message}"
    );
}

/// FR-881-AC-1 (TC-2504): the FIFO-key refusal uses the source spelling
/// of its checked type and names its channel.
#[trace("FR-881-AC-1", "TC-2504")]
#[test]
fn fifo_key_instability_message_names_the_type_and_channel() {
    let refusal = SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
            ProtocolAnchorCause::KeyEquality {
                channel: "Q".to_owned(),
                operator: "=".to_owned(),
                key_text: "m.ready".to_owned(),
                key_type: Box::new(ValueType::Integer),
                span: Span { start: 0, end: 1 },
            },
        ))),
    };
    let message = check_message(&[refusal]);
    assert!(
        message.ends_with("key type Integer of channel Q is not FIFO-key-stable (key = m.ready)"),
        "{message}"
    );
}

#[trace("FR-383-AC-28")]
#[test]
fn refused_protocol_dependency_message_includes_typed_target_cause() {
    let refusal = SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
            ProtocolAnchorCause::RefusedDependency {
                function: "Retired".to_owned(),
                refused_dependency: Box::new(RefusedProtocolDependency {
                    declaration: "Retired".to_owned(),
                    code: Code::UnsupportedConstruct,
                    cause: "not-yet-implemented",
                }),
                consequence: true,
                span: Span { start: 4, end: 11 },
            },
        ))),
    };
    let message = check_message(&[refusal]);
    assert!(
        message.ends_with(
            "missing_declaration (missing-name): predicate `Retired` depends on refused \
             protocol `Retired` (unsupported_construct/not-yet-implemented)"
        ),
        "{message}"
    );
}

/// A join signature spells every parameter type in source syntax, not
/// its debug form.
#[test]
fn join_signature_types_are_spelled_in_source_syntax() {
    use filament_exact::{
        CardinalityBound, CollectionKind, CollectionType, FloatType, IeeeWidth, NodeKey,
        RoundingMode, TextProfile, TextType,
    };
    let (bounds, storage) = (fixture_bounds(), fixture_storage());
    let sequence = || {
        ValueType::collection(
            CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Integer,
                Some(CardinalityBound::new(1, 4).unwrap()),
            ),
            bounds,
            storage,
        )
        .expect("a sequence type")
    };
    let composite: NodeKey = crate::test_support::fixture_key(
        "fixture",
        vec![filament_exact::PathSegment::Text("node".into())],
        0xab,
    );
    let composite_text = fsl_foundation::diagnostic::Spelling::new(bounds, storage)
        .key(&composite)
        .expect("a key spelling");
    let cases = [
        (
            ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
            "Float64",
        ),
        (
            ValueType::Float(FloatType::new(
                IeeeWidth::Binary32,
                RoundingMode::NearestEven,
            )),
            "Float32[nearest-even]",
        ),
        (
            ValueType::Text(TextType::new(0, 8, TextProfile::Nfc).unwrap()),
            "Text[0, 8; nfc]",
        ),
        (sequence(), "Sequence<Integer>[1, 4]"),
        (
            ValueType::option(sequence(), bounds, storage).expect("an option type"),
            "Option<Sequence<Integer>[1, 4]>",
        ),
        (
            ValueType::Composite(composite),
            &format!("Composite[{composite_text}]"),
        ),
    ];
    for (value_type, expected) in cases {
        assert_eq!(value_type_source(&value_type), expected);
    }
    assert_eq!(
        signature_source(&[ValueType::Boolean, ValueType::String]),
        "(Boolean, String)"
    );
}

#[cfg(test)]
mod clock_reference_tests {
    use super::value_type_source;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference type is spelled as the
    /// `Reference<Clock>` the source writes.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_type_is_spelled_as_a_clock_reference() {
        assert_eq!(
            value_type_source(&filament_exact::ValueType::ClockReference),
            "Reference<Clock>"
        );
    }
}

#[cfg(test)]
mod deep_type_tests {
    use super::value_type_source;
    use filament_exact::ValueType;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: a type nested 100,000 deep is spelled on a 512 KiB stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn deep_type_spells_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value_type = ValueType::Boolean;
                for _ in 0..100_000 {
                    value_type = ValueType::option(
                        value_type,
                        crate::test_support::fixture_bounds(),
                        crate::test_support::fixture_storage(),
                    )
                    .expect("an option type");
                }
                let spelled = value_type_source(&value_type);
                assert_eq!(spelled.len(), 100_000 * "Option<>".len() + "Boolean".len());
            })
            .expect("the thread starts")
            .join()
            .expect("the spelling does not overflow the stack");
    }
}

/// The two inner message matches end in `_ => message`, so a variant added to a
/// delegation list without an inner arm would lose its detail text silently.
#[test]
fn every_delegated_cause_variant_has_an_arm_in_its_message_writer() {
    let source = include_str!("../messages.rs");
    for (enumeration, helper) in [
        ("ProtocolAnchorCause", "check_message_protocol_obligation"),
        ("TemporalCause", "check_message_timed_model"),
    ] {
        let (before, _) = source
            .split_once(&format!("=> {helper}(message, cause)"))
            .expect("the delegating arm");
        let (_, delegated) = before.rsplit_once("cause @ (").expect("its pattern list");
        let (_, body) = source
            .split_once(&format!("fn {helper}("))
            .expect("the writer");
        let (body, _) = body.split_once("\n}\n").expect("the end of the writer");
        let path = format!("{enumeration}::");
        let named = |text: &str| {
            text.split(path.as_str())
                .skip(1)
                .map(|rest| {
                    rest.chars()
                        .take_while(char::is_ascii_alphanumeric)
                        .collect::<String>()
                })
                .collect::<std::collections::BTreeSet<_>>()
        };
        let (listed, written) = (named(delegated), named(body));
        assert!(!listed.is_empty(), "{helper}: no delegated variant found");
        let missing: Vec<_> = listed.difference(&written).collect();
        assert!(missing.is_empty(), "{helper} has no arm for {missing:?}");
    }
}

/// FR-185-AC-2, FR-218-AC-23: a refused weight, precondition read and join
/// name the parameter, the precondition and the join fault in the author's
/// words, never as the `Debug` text of the refusal's fields.
#[trace("FR-185-AC-2", "FR-218-AC-23")]
#[test]
fn probabilistic_and_join_messages_carry_no_debug_text() {
    use fsl_semantics::check::{JoinFault, PreconditionSite, ProbabilisticCause, WeightOwner};
    let refusal = |cause| SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(cause),
    };
    let span = Span { start: 0, end: 1 };
    let messages = [
        check_message(&[refusal(CheckCause::Probabilistic(Box::new(
            ProbabilisticCause::InvalidWeight {
                owner: WeightOwner::Parameter {
                    operation: "Server::attempt".to_owned(),
                    parameter: "d".to_owned(),
                },
                span,
            },
        )))]),
        check_message(&[refusal(CheckCause::Probabilistic(Box::new(
            ProbabilisticCause::RandomReadInPrecondition {
                operation: "Server::attempt".to_owned(),
                parameter: "d".to_owned(),
                precondition: PreconditionSite::Clause("Ready".to_owned()),
            },
        )))]),
        check_message(&[refusal(CheckCause::ProtocolAnchor(Edge::new(
            ProtocolAnchorCause::JoinList {
                parallel: "Fanout".to_owned(),
                fault: JoinFault::QuorumAboveLabels { labels: 2 },
                span,
            },
        )))]),
    ];
    let expected = [
        "`Server::attempt(d)` has a weight that is not a positive exact rational",
        "precondition `Ready` of `Server::attempt` reads its random parameter `d`",
        "the join of `Fanout` is unsound: its quorum is above its 2 labels",
    ];
    for (message, expected) in messages.iter().zip(expected) {
        assert!(message.contains(expected), "{message}");
        for leak in ["Parameter {", "Clause(", "QuorumAboveLabels", "\"Ready\""] {
            assert!(!message.contains(leak), "{message}");
        }
    }
}
