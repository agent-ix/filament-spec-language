// SPDX-License-Identifier: AGPL-3.0-or-later
use super::integer_widens;
use crate::check::test_exact::exact;
use filament_exact::{Integer, ValueType};
use ix_trace_rs::trace;

#[trace("FR-065-AC-9", "FR-065-AC-10")]
#[test]
fn integer_widening_is_irreflexive_and_transitive_over_small_intervals() {
    let values: Vec<_> = (-4_i64..=4)
        .flat_map(|lower| {
            (lower..=4).map(move |upper| {
                ValueType::Int(
                    exact()
                        .interval(Integer::from(lower), Integer::from(upper))
                        .expect("an ordered fixture interval"),
                )
            })
        })
        .collect();

    for from in &values {
        assert!(!integer_widens(from, from));
        for middle in &values {
            if integer_widens(from, middle) {
                for to in &values {
                    if integer_widens(middle, to) {
                        assert!(integer_widens(from, to));
                    }
                }
            }
        }
    }
}
