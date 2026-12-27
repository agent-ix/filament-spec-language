// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-560: recursive and local failures retain each selected entry's first site.

use crate::common::{int, jitted_call, name, package_of, prepare};
use filament_checked::CheckedNode;
use filament_eval::{
    CallFailure, ExecutionBackendChoice, FamilyOutcome, UnsupportedCause, UntranslatableConstruct,
};
use filament_exact::{Integer, Outcome, Value, ValueType};
use fsl_eval::execution::{EntrySelection, PreparedEntries};
use fsl_package::CheckedPackage;
use ix_trace_rs::trace;

fn body<'a>(package: &'a CheckedPackage, function: &str) -> CheckedNode<'a> {
    let functions = package.checker_record().checked().functions();
    let callable = functions.callable(function).unwrap();
    functions
        .function_by_identity(callable.identity())
        .unwrap()
        .body()
}

fn call(package: &CheckedPackage, site: CheckedNode<'_>) -> UnsupportedCause {
    let key = package.checker_record().checked().node_key(site).unwrap();
    UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::Operation(key.clone()),
        location: filament_eval::UntranslatableLocation::Expression(site.location().clone()),
    }
}

fn timestamp(site: CheckedNode<'_>) -> UnsupportedCause {
    UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::ValueType(Box::new(ValueType::Timestamp)),
        location: filament_eval::UntranslatableLocation::Expression(site.location().clone()),
    }
}

fn check(
    package: &CheckedPackage,
    order: &[&str],
    failures: &[(&str, UnsupportedCause, &[Value])],
) {
    let prepared = prepare(package, order);
    assert_eq!(prepared.unsupported().len(), failures.len(), "{order:?}");
    for (function, cause, arguments) in failures {
        let selection = EntrySelection::function(name(function));
        let (_, entry) = prepared
            .unsupported()
            .iter()
            .find(|(s, _)| *s == selection)
            .unwrap();
        assert_eq!(entry.backend, ExecutionBackendChoice::Jit);
        assert_eq!(&entry.cause, cause, "{order:?} {function}");
        assert!(
            matches!(
                jitted_call(&prepared, package, function, arguments),
                Err(CallFailure::Unsupported(actual)) if actual == *entry
            ),
            "{order:?} {function}"
        );
    }
    let seven = jitted_call(&prepared, package, "seven", &[]).unwrap();
    assert!(matches!(
        seven.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n))) if n == Integer::from(7_i64)
    ));
}

#[trace("FR-560-AC-3")]
#[test]
fn recursive_callers_cannot_enter_an_unsupported_member() {
    let package = package_of(
        "function even using v(n: Int[0, 1000000]): Boolean pure decreases(n) {\
         if n > 0 then odd(n - 1) else stamped()\
         }\
         function odd using v(n: Int[0, 1000000]): Boolean pure decreases(n) {\
         if n = 0 then true else even(n - 1)\
         }\
         function stamped using v(): Boolean pure { Timestamp(0) = Timestamp(1) }\
         function seven using v(): Integer pure { 7 }",
    );
    for order in [
        ["even", "odd", "stamped", "seven"],
        ["odd", "even", "stamped", "seven"],
    ] {
        check(
            &package,
            &order,
            &[
                (
                    "even",
                    call(&package, body(&package, "even").children()[2]),
                    &[int(0)],
                ),
                (
                    "odd",
                    call(&package, body(&package, "odd").children()[2]),
                    &[int(1)],
                ),
                ("stamped", timestamp(body(&package, "stamped")), &[]),
            ],
        );
    }
}

#[trace("FR-560-AC-3")]
#[test]
fn first_outside_includes_calls_in_clause_node_order() {
    for (expression, call_first) in [
        (
            "if stamped() then true else Timestamp(0) = Timestamp(1)",
            true,
        ),
        (
            "if Timestamp(0) = Timestamp(1) then true else stamped()",
            false,
        ),
    ] {
        let package = package_of(&format!(
            "function stamped using v(): Boolean pure {{ Timestamp(0) = Timestamp(1) }}\
             function caller using v(): Boolean pure {{ {expression} }}\
             function seven using v(): Integer pure {{ 7 }}",
        ));
        let condition = body(&package, "caller").children()[0];
        let first = || {
            if call_first {
                call(&package, condition)
            } else {
                timestamp(condition)
            }
        };
        for order in [
            ["caller", "stamped", "seven"],
            ["stamped", "caller", "seven"],
        ] {
            check(
                &package,
                &order,
                &[
                    ("caller", first(), &[]),
                    ("stamped", timestamp(body(&package, "stamped")), &[]),
                ],
            );
        }
    }
}

#[trace("FR-560-AC-3")]
#[test]
fn indirect_members_of_a_failed_recursive_group_lose_their_entries() {
    let package = package_of(
        "function outer using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n > 0 then middle(n - 1) else stamped()\
         }\
         function middle using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n = 0 then true else inner(n - 1)\
         }\
         function inner using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n = 0 then true else outer(n - 1)\
         }\
         function stamped using v(): Boolean pure { Timestamp(0) = Timestamp(1) }\
         function seven using v(): Integer pure { 7 }",
    );
    let site = |name| call(&package, body(&package, name).children()[2]);
    for order in [
        ["outer", "middle", "inner", "stamped", "seven"],
        ["middle", "inner", "outer", "stamped", "seven"],
        ["inner", "outer", "middle", "stamped", "seven"],
    ] {
        check(
            &package,
            &order,
            &[
                ("outer", site("outer"), &[int(0)]),
                ("middle", site("middle"), &[int(2)]),
                ("inner", site("inner"), &[int(1)]),
                ("stamped", timestamp(body(&package, "stamped")), &[]),
            ],
        );
    }
}

#[trace("FR-560-AC-3")]
#[test]
fn independent_recursive_failures_select_the_first_peer_call_in_either_order() {
    for later in ["Timestamp(0) = Timestamp(1)", "stamped()"] {
        let package = package_of(&format!(
            "function even using v(n: Int[0, 1000000]): Boolean pure decreases(n) {{\
             if n > 0 then odd(n - 1) else Timestamp(0) = Timestamp(1)\
             }}\
             function odd using v(n: Int[0, 1000000]): Boolean pure decreases(n) {{\
             if n > 0 then even(n - 1) else {later}\
             }}\
             function stamped using v(): Boolean pure {{ Timestamp(0) = Timestamp(1) }}\
             function seven using v(): Integer pure {{ 7 }}",
        ));
        let peer = |name| call(&package, body(&package, name).children()[1]);
        for order in [
            ["even", "odd", "stamped", "seven"],
            ["odd", "even", "stamped", "seven"],
        ] {
            check(
                &package,
                &order,
                &[
                    ("even", peer("even"), &[int(1)]),
                    ("odd", peer("odd"), &[int(1)]),
                    ("stamped", timestamp(body(&package, "stamped")), &[]),
                ],
            );
        }
    }
}

#[trace("FR-560-AC-3")]
#[test]
fn the_first_independent_peer_can_fail_through_another_member() {
    let package = package_of(
        "function outer using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n > 0 then middle(n - 1) else Timestamp(0) = Timestamp(1)\
         }\
         function middle using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n = 0 then true else inner(n - 1)\
         }\
         function inner using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n > 0 then outer(n - 1) else Timestamp(0) = Timestamp(1)\
         }\
         function seven using v(): Integer pure { 7 }",
    );
    let site = |name, index: usize| call(&package, body(&package, name).children()[index]);
    for order in [
        ["outer", "middle", "inner", "seven"],
        ["middle", "inner", "outer", "seven"],
        ["inner", "outer", "middle", "seven"],
    ] {
        check(
            &package,
            &order,
            &[
                ("outer", site("outer", 1), &[int(2)]),
                ("middle", site("middle", 2), &[int(1)]),
                ("inner", site("inner", 1), &[int(1)]),
            ],
        );
    }
}

#[trace("FR-560-AC-3")]
#[test]
fn a_cycle_back_to_the_caller_does_not_hide_a_later_independent_peer() {
    let package = package_of(
        "function outer using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n > 0 then (if middle(n - 1) then true else inner(n - 1)) else Timestamp(0) = Timestamp(1)\
         }\
         function middle using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n = 0 then true else outer(n - 1)\
         }\
         function inner using v(n: Int[0, 9]): Boolean pure decreases(n) {\
         if n > 0 then outer(n - 1) else Timestamp(0) = Timestamp(1)\
         }\
         function seven using v(): Integer pure { 7 }",
    );
    let outer = body(&package, "outer").children()[1].children()[2];
    let middle = body(&package, "middle").children()[2];
    let inner = body(&package, "inner").children()[1];
    for order in [
        ["outer", "middle", "inner", "seven"],
        ["middle", "inner", "outer", "seven"],
        ["inner", "outer", "middle", "seven"],
    ] {
        check(
            &package,
            &order,
            &[
                ("outer", call(&package, outer), &[int(1)]),
                ("middle", call(&package, middle), &[int(1)]),
                ("inner", call(&package, inner), &[int(1)]),
            ],
        );
    }
}
