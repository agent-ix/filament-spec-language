// SPDX-License-Identifier: AGPL-3.0-or-later
//! The 19 fixed cases of FR-402 "The corpus", each with the value (or
//! outcome) derived by hand from the spec. No expectation here is read from
//! either evaluator.

use std::collections::BTreeMap;

use super::admission::{boolean_argument, integer_argument};
use super::CaseSpec;

/// The unit header of every corpus unit.
pub(crate) const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";

/// The header line selecting the truncating integer-division law (FR-670).
pub(crate) const TRUNCATING: &str =
    "profile d = \"filament.value.integer-division.truncating/v1\";\n";

/// FR-262-AC-1's `count`.
const COUNT: &str = "function tally using v(n: Int[0, 1000000]): Integer pure decreases(n) { if n = 0 then 0 else tally(n - 1) + 1 }\n";

/// What a fixed case must produce, by hand-derivation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Expected {
    /// `Outcome::Completed` with this integer.
    Integer(&'static str),
    /// `CallFailure::Input(InputRefusal::WrongValueKind { parameter: 0 })`.
    WrongValueKind,
}

fn count_case(id: &str, argument: serde_json::Value) -> CaseSpec {
    CaseSpec {
        case_id: id.to_owned(),
        text: format!("{HEADER}{COUNT}"),
        function: "tally".to_owned(),
        arguments: vec![argument],
        limits: BTreeMap::new(),
    }
}

fn vector(position: usize, expression: &str) -> CaseSpec {
    CaseSpec {
        case_id: format!("tc069/{position:02}"),
        text: format!(
            "{HEADER}{TRUNCATING}function vector using v(): Integer pure {{ {expression} }}\n"
        ),
        function: "vector".to_owned(),
        arguments: Vec::new(),
        limits: BTreeMap::new(),
    }
}

/// TC-069's fourteen signed vectors, in the order FR-402 lists them, with the
/// value each has under the truncating law (the quotient rounds toward zero,
/// the remainder takes the dividend's sign).
pub(crate) const VECTORS: [(&str, &str); 14] = [
    ("7 div 3", "2"),
    ("-7 div 3", "-2"),
    ("7 div -3", "-2"),
    ("-7 div -3", "2"),
    ("7 rem 3", "1"),
    ("-7 rem 3", "-1"),
    ("7 rem -3", "1"),
    ("-7 rem -3", "-1"),
    ("0 div -3", "0"),
    ("0 rem -3", "0"),
    ("4 + 6", "10"),
    ("-4 - 6", "-10"),
    ("-2 * 5", "-10"),
    ("-(-10)", "10"),
];

/// The 19 fixed cases with the outcome each has, in `case_id` order.
pub(crate) fn cases() -> Vec<(CaseSpec, Expected)> {
    let mut cases = vec![
        (
            count_case("fr262/ac1/count-100000", integer_argument(100_000)),
            Expected::Integer("100000"),
        ),
        (
            CaseSpec {
                case_id: "fr262/ac5/literal".to_owned(),
                text: format!("{HEADER}function literal using v(): Integer pure {{ 5 }}\n"),
                function: "literal".to_owned(),
                arguments: Vec::new(),
                limits: BTreeMap::new(),
            },
            Expected::Integer("5"),
        ),
        (
            // `pair(7 div 2, -3)` is `3 - (-3)`: the argument applications
            // run left to right before `pair`'s own call charge.
            CaseSpec {
                case_id: "fr262/ac5/two-arguments".to_owned(),
                text: format!(
                    "{HEADER}{TRUNCATING}function pair using v(a: Integer, b: Integer): Integer pure {{ a - b }}\nfunction root using v(): Integer pure {{ pair(7 div 2, -3) }}\n"
                ),
                function: "root".to_owned(),
                arguments: Vec::new(),
                limits: BTreeMap::new(),
            },
            Expected::Integer("6"),
        ),
        (
            count_case("fr402/count-3", integer_argument(3)),
            Expected::Integer("3"),
        ),
        (
            count_case("fr402/count-3-boolean", boolean_argument(true)),
            Expected::WrongValueKind,
        ),
    ];
    for (position, (expression, value)) in VECTORS.iter().enumerate() {
        cases.push((vector(position + 1, expression), Expected::Integer(value)));
    }
    cases.sort_by(|a, b| a.0.case_id.cmp(&b.0.case_id));
    cases
}
