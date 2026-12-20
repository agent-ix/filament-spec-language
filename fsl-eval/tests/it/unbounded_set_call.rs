// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-845 (FR-335-AC-5): S6a evaluates a function over an unbounded set of
//! any size, stopping only on the caller's bounds.

use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{
    construct_collection, form_collection, CancelCause, CollectionKind, CollectionType, Deferred,
    Integer, LimitKind, Needed, Outcome, Stop, Value, ValueLimits, ValueType,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::{kernel, route};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function f using v(s: Set<Int[0, 9999]>): Integer pure { size(s) + 1 }\n\
    function g using v(): Integer pure { f(set[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) }\n";

fn package() -> CheckedPackage {
    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        UNIT.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the unit assembles");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

fn element() -> ValueType {
    ValueType::Int(kernel::built(kernel::interval(
        Integer::from(0_i64),
        Integer::from(9999_i64),
    )))
}

/// The unbounded `Set<Int[0, 9999]>` holding `0..count`, formed under
/// `bounds`.
fn set_of(count: i64, bounds: &filament_exact::Bounds) -> Outcome<Value> {
    let collection = CollectionType::new(CollectionKind::Set, element(), None);
    let members = (0..count)
        .map(|n| Value::Integer(Integer::from(n)))
        .collect();
    form_collection(&collection, members, bounds, &kernel::storage())
}

/// The kernel outcome of `name` called with `arguments` under `bounds`, or the
/// call failure that stopped it before evaluation.
fn call_result(
    package: &CheckedPackage,
    name: &str,
    arguments: Vec<Value>,
    bounds: &filament_exact::Bounds,
) -> Result<Outcome<Value>, CallFailure> {
    package
        .call(
            &QualifiedName::unqualified(name, &kernel::bounds(), &kernel::storage())
                .expect("a function name is an identifier"),
            arguments,
            &ObjectEnvironment::default(),
            &mut route::root(bounds),
        )
        .map(|evaluation| match evaluation.outcome {
            FamilyOutcome::Evaluated(outcome) => outcome,
            other => panic!("a kernel outcome, not {other:?}"),
        })
}

fn call(
    package: &CheckedPackage,
    name: &str,
    arguments: Vec<Value>,
    bounds: &filament_exact::Bounds,
) -> Outcome<Value> {
    call_result(package, name, arguments, bounds).expect("the call runs")
}

fn occurrences(bound: u64) -> filament_exact::Bounds {
    route::bounds_of(ValueLimits {
        value_occurrences: bound,
        ..route::LIMITS
    })
}

/// `fsl-eval` has no request writer, so the AC-1 item is not read here: the
/// observable results are `f`'s outcomes, and the evaluation takes no
/// request item as input.
///
/// A 1,000-member set is below no declared bound and `f` returns 1,001;
/// forming it under a value-occurrence bound of 999 stops naming that bound
/// and the 1,000 occurrences it needs, and a deadline stop returns its cause
/// and no value.
#[trace("TC-845", "FR-335-AC-5")]
#[trace("FSpec-TC-246", "FSpec-FR-144-AC-12")]
#[test]
fn an_unbounded_set_of_any_size_evaluates_and_stops_only_on_the_bounds() {
    let package = package();
    let Outcome::Completed(set) = set_of(1_000, &route::bounds()) else {
        panic!("the set forms under roomy bounds");
    };
    let completed = call(&package, "f", vec![set], &route::bounds());
    assert!(
        matches!(&completed, Outcome::Completed(Value::Integer(n)) if *n == Integer::from(1_001_i64)),
        "{completed:?}"
    );

    let short = set_of(1_000, &occurrences(999));
    assert!(
        matches!(
            short,
            Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::ValueOccurrences,
                bound: 999,
                needed: Needed::Exact(1_000) | Needed::AtLeast(1_000),
            })
        ),
        "a 999-occurrence bound cannot form 1,000 members: {short:?}"
    );

    let Outcome::Completed(set) = set_of(1_000, &route::bounds()) else {
        panic!("the set forms under roomy bounds");
    };
    let deadline = call_result(
        &package,
        "f",
        vec![set],
        &route::cancelled(CancelCause::Deadline),
    );
    assert!(
        matches!(deadline, Err(CallFailure::Cancelled(CancelCause::Deadline))),
        "a deadline stop returns its cause and no value: {deadline:?}"
    );

    // A set built inside `g` is bounded by the caller's bounds, so `g` itself
    // stops when the occurrence bound is too small, and completes with the
    // same count under roomy bounds.
    let completed = call(&package, "g", Vec::new(), &route::bounds());
    assert!(
        matches!(&completed, Outcome::Completed(Value::Integer(n)) if *n == Integer::from(13_i64)),
        "{completed:?}"
    );
    let scarce = call(&package, "g", Vec::new(), &occurrences(6));
    assert!(
        matches!(
            scarce,
            Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::ValueOccurrences,
                bound: 6,
                ..
            })
        ),
        "a 6-occurrence bound cannot build the 12-member set inside g: {scarce:?}"
    );
}

/// `construct_collection` under a cancelled handle stops before its first
/// element for a set and before its bound for a sequence.
#[trace("TC-845", "FR-335-AC-5")]
#[test]
fn construct_collection_stops_on_a_cancelled_handle() {
    let cancelled = route::cancelled(CancelCause::Requested);
    let set = CollectionType::new(CollectionKind::Set, element(), None);
    let one: Vec<Deferred<'_>> = vec![Box::new(|_| {
        Outcome::Completed(Value::Integer(Integer::from(1_i64)))
    })];
    let stopped = construct_collection(&set, one, &cancelled, &kernel::storage());
    assert!(
        matches!(stopped, Outcome::Stopped(Stop::Cancelled { .. })),
        "{stopped:?}"
    );

    let sequence = CollectionType::new(CollectionKind::Sequence, element(), None);
    let stopped = construct_collection(&sequence, Vec::new(), &cancelled, &kernel::storage());
    assert!(
        matches!(stopped, Outcome::Stopped(Stop::Cancelled { .. })),
        "{stopped:?}"
    );
}
