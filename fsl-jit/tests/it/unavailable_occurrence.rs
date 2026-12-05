// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-144/FR-145: the JIT preserves unavailable-occurrence outcomes.

use filament_exact::{
    from_admitted, CardinalityBound, CollectionKind, CollectionType, Integer, IntegerInterval,
    Value, ValueType,
};
use ix_trace_rs::trace;

use crate::common::{int, interpreted, jitted, package_of, prepare, UNLIMITED};

#[trace("FSpec-FR-144-AC-30")]
#[test]
fn not_equal_inverts_a_deciding_unequal_pair_before_the_marker() {
    let package = package_of(
        "function p using v(s: Sequence<Int[0, 9]>[0, 3], t: Sequence<Int[0, 9]>[0, 3]): Boolean pure { s != t }\n",
    );
    let prepared = prepare(&package, &["p"]);
    let sequence_type = sequence_type(ValueType::Int(
        IntegerInterval::new(Integer::from(0_i64), Integer::from(9_i64))
            .expect("the integer interval is ordered"),
    ));
    let left = from_admitted(
        sequence_type.clone(),
        vec![int(2), Value::UnavailableSequenceOccurrence],
    );
    let right = from_admitted(sequence_type, vec![int(1), int(5)]);
    let arguments = [left, right];
    let expected = interpreted(&package, "p", &arguments, UNLIMITED);
    let actual = jitted(&prepared, "p", &arguments, UNLIMITED);
    assert_eq!(actual.result, expected.result);
    assert_eq!(actual.charges, expected.charges);
    assert!(
        actual.result.contains("Completed(Boolean(true))"),
        "{}",
        actual.result
    );
}

#[trace("FSpec-FR-145-AC-14")]
#[test]
fn flatten_meeting_an_unavailable_occurrence_is_incomplete() {
    let package = package_of(
        "type Inner = Sequence<Int[0, 9]>[0, 3];\n\
         type Outer = Sequence<Inner>[0, 3];\n\
         function p using v(s: Outer): Boolean pure { size(flatten(s)) = 0 }\n",
    );
    let prepared = prepare(&package, &["p"]);
    let inner_type = sequence_type(ValueType::Int(
        IntegerInterval::new(Integer::from(0_i64), Integer::from(9_i64))
            .expect("the integer interval is ordered"),
    ));
    let outer_type = sequence_type(ValueType::collection(inner_type.clone()));
    let inner = from_admitted(inner_type, vec![Value::UnavailableSequenceOccurrence]);
    let outer = from_admitted(outer_type, vec![inner]);
    let arguments = [outer];
    let expected = interpreted(&package, "p", &arguments, UNLIMITED);
    let actual = jitted(&prepared, "p", &arguments, UNLIMITED);
    assert_eq!(actual.result, expected.result);
    assert_eq!(actual.charges, expected.charges);
    assert!(
        actual.result.contains("FamilyEvaluated"),
        "{}",
        actual.result
    );
}

fn sequence_type(element: ValueType) -> CollectionType {
    CollectionType::new(
        CollectionKind::Sequence,
        element,
        Some(CardinalityBound::new(0, 3).expect("the cardinality is ordered")),
    )
}
