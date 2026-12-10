// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free evaluator projections shared with downstream evaluator crates.

use ix_trace_rs::implements;

/// The canonical operation text used for a terminal stutter step.
pub const STUTTER_TEXT: &str = "stutter";

/// Whether a checked step argument has a canonical value-text decoder.
pub fn decodable_argument(value_type: &filament_exact::ValueType) -> bool {
    use filament_exact::ValueType;

    let mut current = value_type;
    loop {
        match current {
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::String
            | ValueType::Reference(_) => return true,
            ValueType::Option(payload) => current = payload,
            _ => return false,
        }
    }
}

/// Project an authored channel delivery premise into its source-free
/// evaluator value.
pub fn channel_delivery(
    delivery: filament_semantic_value::protocol::ChannelDelivery,
) -> filament_semantic_value::protocol::ChannelDelivery {
    delivery
}

/// The compiler's copy group restricted to classes without fairness.
///
/// EN-1 can quotient only these classes: a fair variable must retain its own
/// slot throughout a concrete behaviour. This projection stays in the
/// checker-owned evaluator boundary because provider constructors are sealed.
#[implements("FR-174-AC-5")]
pub fn fairness_preserving_copy_group(
    clause: &filament_checked::model::hyper::CheckedHyperClause,
) -> filament_checked::model::hyper::CopyGroup {
    use filament_checked::construct;
    use filament_checked::model::hyper::CopyGenerator;

    let group = clause.copy_group();
    let quantifiers = clause.quantifiers();
    let fair = |name: &str| {
        quantifiers
            .iter()
            .any(|quantifier| quantifier.variable() == name && !quantifier.fairness().is_empty())
    };
    let classes: Vec<Vec<String>> = group
        .classes()
        .iter()
        .filter(|class| !class.iter().any(|name| fair(name)))
        .cloned()
        .collect();
    let kept = |position: usize| {
        quantifiers.get(position).is_some_and(|quantifier| {
            classes
                .iter()
                .any(|class| class.contains(&quantifier.variable().to_owned()))
        })
    };
    let generators: Vec<CopyGenerator> = group
        .generators()
        .iter()
        .filter(|generator| kept(generator.first()))
        .map(|generator| {
            construct::copy_generator(
                generator.first(),
                generator.second(),
                generator.atoms().to_vec(),
            )
        })
        .collect();
    construct::copy_group(classes, generators)
}

/// Project an authored channel overflow premise into its source-free
/// evaluator value.
pub fn channel_overflow(
    overflow: filament_semantic_value::protocol::ChannelOverflow,
) -> filament_semantic_value::protocol::ChannelOverflow {
    overflow
}

/// Project an authored channel capacity premise into its source-free
/// evaluator value.
pub fn channel_capacity(
    capacity: &filament_semantic_value::protocol::ChannelCapacity,
) -> filament_semantic_value::protocol::ChannelCapacity {
    capacity.clone()
}

/// Project an authored access ordering into its source-free evaluator value.
pub fn access_ordering(
    ordering: filament_semantic_value::protocol::AccessOrdering,
) -> filament_semantic_value::protocol::AccessOrdering {
    ordering
}

#[cfg(test)]
mod stack_safe_decodable_argument_tests {
    use super::decodable_argument;
    use crate::small_stack::on_small_stack;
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
                value_type = ValueType::option(value_type);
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
                (0..100_000).fold(ValueType::Integer, |inner, _| ValueType::option(inner));
            assert!(decodable_argument(&decodable));
            let undecodable =
                (0..100_000).fold(ValueType::Uuid, |inner, _| ValueType::option(inner));
            assert!(!decodable_argument(&undecodable));
        });
    }
}
