// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902 step 6): the statistical idle-clock route reads a
//! 100,000-deep formula the checker produced, on a 512 KiB stack.
//!
//! Public entry: `fsl_analyze::statistical::monotone` over the
//! `CheckedFormula` of a temporal clause checked from source: a
//! right-nested chain of `and` and `or` over timed `eventually`s, 100,000
//! levels deep. The walk under test is `direction`, which `monotone` runs.
//! Its cost is linear in the formula, so the depth is 100,000.

use fsl_analyze::statistical::{monotone, Monotone};
use ix_trace_rs::trace;

use crate::stack_safe_support::{deep_unit, on_small_stack};
use crate::timed_world::{document, unit_text, DENSE, PACKAGE};

const DEPTH: usize = 100_000;

/// The timed temporal profile the clause selects.
const TIMED: &str = "profile tt = \"filament.temporal.timed/v1\";\n";

/// `E and (E or (E and (...)))`, `DEPTH` operators deep, each `E` the
/// rising operator `eventually[0 ms, 1 ms] holds(true)`.
fn deep_clause() -> String {
    const RISING: &str = "eventually[0 ms, 1 ms] holds(true)";
    let mut formula = String::new();
    for level in 0..DEPTH {
        formula.push_str(RISING);
        formula.push_str(if level % 2 == 0 { " and (" } else { " or (" });
    }
    formula.push_str(RISING);
    formula.push_str(&")".repeat(DEPTH));
    format!(
        "{DENSE}temporal Deep using tt over (c: M::Call) clock \"model-time\" on origin {{ {formula} }}\n"
    )
}

/// FR-356-AC-9: `monotone` reads a 100,000-deep `and`/`or` chain over
/// rising operators on a 512 KiB stack and finds it rising.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_statistical_idle_deep() {
    let unit = unit_text(PACKAGE, TIMED, &deep_clause());
    let direction = on_small_stack(move || {
        let package = deep_unit(&document(&[], &[]), unit, DEPTH);
        let clauses = package.checked().temporal_clauses();
        monotone(clauses[0].clause().formula())
    });
    assert_eq!(direction, Some(Monotone::Rising));
}
