// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare hand-computed values with both executions of the same checked unit.

use super::{operations::both, with_routes, Integer, Value};
use filament_exact::CollectionKind;
use ix_trace_rs::trace;

const COLLECTIONS: &str = r#"
type Total = Integer;
function uniqueValues using v(): Set<Integer>[0, 3] pure { set[2, 1, 2] }
function repeatedValues using v(): Bag<Integer>[0, 3] pure { bag[2, 1, 2] }
function orderedValues using v(): OrderedSet<Integer>[0, 3] pure { orderedSet[2, 1, 2] }
function digits using v(): Sequence<Integer>[1, 3] pure { sequence[2, 3] }
function duplicate using v(x: Integer): Sequence<Integer>[2, 2] pure { sequence[x, x] }
function uniqueCount using v(): Integer pure { size(uniqueValues()) }
function bagCount using v(): Integer pure { size(repeatedValues()) }
function folded using v(): Integer pure { fold<Total>(a,x in digits(): a * 10 + x, identity: 1) }
function reduced using v(): Integer pure { reduce<Total>(a,x in digits(): a * 10 + x) }
function flattened using v(): Sequence<Integer>[0, 6] pure { flatMap(x in digits(): duplicate(x)) }
"#;

#[trace("FR-390-AC-11", "FR-940-AC-86")]
#[test]
fn checked_collection_construction_and_binders_reach_both_evaluators() {
    with_routes(COLLECTIONS, |source, bare| {
        for (name, expected) in [
            ("uniqueCount", 2_i64),
            ("bagCount", 3),
            ("folded", 123),
            ("reduced", 23),
        ] {
            both(
                source,
                bare,
                name,
                vec![],
                |value| matches!(value, Value::Integer(n) if *n == Integer::from(expected)),
            );
        }
        for (name, kind, expected) in [
            ("orderedValues", CollectionKind::OrderedSet, &[2_i64, 1][..]),
            ("flattened", CollectionKind::Sequence, &[2, 2, 3, 3]),
        ] {
            both(source, bare, name, vec![], |value| {
                let Value::Collection(values) = value else {
                    return false;
                };
                values.collection_type().kind() == kind
                        && values.elements().len() == expected.len()
                        && values.elements().iter().zip(expected).all(|(element, &wanted)|
                            matches!(element, Value::Integer(n) if *n == Integer::from(wanted)))
            });
        }
    });
}
