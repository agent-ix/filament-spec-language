// SPDX-License-Identifier: AGPL-3.0-or-later
/// A step argument is decoded for the types the evaluator decodes, and
/// the conjunct that reads any other is refused at S3.
#[test]
fn only_the_types_the_evaluator_decodes_are_readable_arguments() {
    assert!(decodable_argument(&ValueType::Boolean));
    assert!(decodable_argument(&ValueType::String));
    assert!(decodable_argument(&ValueType::Integer));
    assert!(!decodable_argument(&ValueType::Uuid));
    assert!(decodable_argument(&crate::check::test_exact::option_of(
        ValueType::Boolean
    )));
    assert!(!decodable_argument(&crate::check::test_exact::option_of(
        ValueType::Timestamp
    )));
}

mod stack_safe_decodable_argument_tests {
    use crate::check::test_exact::option_of;
    use crate::small_stack::on_small_stack;
    use filament_checked::model::hyper::decodable_argument;
    use filament_exact::ValueType;
    use ix_trace_rs::trace;

    /// The old recursive `decodable_argument`.
    fn decodable_argument_recursive(value_type: &ValueType) -> bool {
        match value_type {
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::String
            | ValueType::Reference(_) => true,
            ValueType::Option(payload) => decodable_argument_recursive(payload),
            _ => false,
        }
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_decodable_argument_matches_recursive() {
        let mut decodable = 0;
        for leaf in [
            ValueType::Boolean,
            ValueType::Integer,
            ValueType::String,
            ValueType::Uuid,
            ValueType::Bytes,
            ValueType::Timestamp,
        ] {
            let mut value_type = leaf;
            for _ in 0..8 {
                assert_eq!(
                    decodable_argument(&value_type),
                    decodable_argument_recursive(&value_type),
                    "{value_type:?}"
                );
                decodable += usize::from(decodable_argument(&value_type));
                value_type = option_of(value_type);
            }
        }
        assert_eq!(decodable, 3 * 8);
    }

    /// A parameter typed with a 100,000-deep `Option` (reachable from source,
    /// as `check/lowering/tests/depth.rs` shows): the guard reads it on 512 KiB.
    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_decodable_argument_deep() {
        on_small_stack(|| {
            let decodable =
                (0..100_000).fold(ValueType::Integer, |inner, _| option_of(inner));
            assert!(decodable_argument(&decodable));
            let undecodable =
                (0..100_000).fold(ValueType::Uuid, |inner, _| option_of(inner));
            assert!(!decodable_argument(&undecodable));
        });
    }
}
