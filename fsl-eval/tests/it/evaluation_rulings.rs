// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluation rulings: a quantifier over a concrete value of an unbounded
//! collection type is decided by visiting that value (FR-335-AC-6, FSpec
//! FR-346-AC-7), a deep recursion is bounded only by the live-occurrence
//! bound (NFR-130-AC-3), and a retained result stays within its storage
//! owner's bound (NFR-130-AC-1).

use filament_eval::{FamilyOutcome, SessionLimits};
use filament_exact::{
    form_collection, CancelCause, CollectionKind, CollectionType, Integer, LimitKind, Needed,
    Outcome, PhysicalStop, Stop, Value, ValueType,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::{kernel, route};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(s: Set<Int[0, 9999]>): Boolean pure { forall(x in s : x < 500) }\n\
    function e using v(s: Set<Int[0, 9999]>): Boolean pure { exists(x in s : x = 7) }\n\
    function d using v(n: Int[0, 1000000]): Integer pure decreases(n) { if n > 0 then d(n - 1) else 0 }\n\
    function c using v(): Sequence<Integer>[0, 16] pure { sequence[1, 2, 3, 4, 5, 6, 7, 8] }\n";

fn package() -> CheckedPackage {
    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        fsl_foundation::SourceIdentity::new("a", "evaluation-rulings"),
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

/// The unbounded `Set<Int[0, 9999]>` holding `0..count`.
fn set_of(count: i64) -> Value {
    let element = ValueType::Int(kernel::built(kernel::interval(
        Integer::from(0_i64),
        Integer::from(9999_i64),
    )));
    let collection = CollectionType::new(CollectionKind::Set, element, None);
    let members = (0..count)
        .map(|n| Value::Integer(Integer::from(n)))
        .collect();
    match form_collection(&collection, members, &kernel::bounds(), &kernel::storage()) {
        Outcome::Completed(set) => set,
        other => panic!("the set forms under roomy bounds: {other:?}"),
    }
}

fn name(function: &str) -> QualifiedName {
    QualifiedName::unqualified(function, &kernel::bounds(), &kernel::storage())
        .expect("a function name is an identifier")
}

/// `name` called with `arguments` under `bounds` and owners of `bytes` each.
fn call_in(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    bounds: &filament_exact::Bounds,
    bytes: u64,
) -> Outcome<Value> {
    let evaluation = package
        .call(
            &name(function),
            arguments,
            &ObjectEnvironment::default(),
            &mut route::root_with_storage(bounds, bytes),
        )
        .expect("the call runs");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("a kernel outcome, not {other:?}"),
    }
}

fn call(package: &CheckedPackage, function: &str, arguments: Vec<Value>) -> Outcome<Value> {
    call_in(
        package,
        function,
        arguments,
        &route::bounds(),
        route::STORAGE_BYTES,
    )
}

fn boolean(outcome: &Outcome<Value>) -> Option<bool> {
    match outcome {
        Outcome::Completed(Value::Boolean(value)) => Some(*value),
        _ => None,
    }
}

/// FR-335-AC-6: `forall` and `exists` over a concrete value of an unbounded
/// set type are decided by visiting the value's occurrences, and a cancelled
/// handle stops the call with its cause before any visit.
#[trace("TC-1909", "FR-335-AC-6")]
#[trace("FSpec-TC-1402", "FSpec-FR-346-AC-7")]
#[test]
fn a_quantifier_over_a_concrete_unbounded_value_visits_it() {
    let package = package();
    assert_eq!(
        boolean(&call(&package, "p", vec![set_of(1_000)])),
        Some(false)
    );
    assert_eq!(boolean(&call(&package, "p", vec![set_of(100)])), Some(true));
    assert_eq!(boolean(&call(&package, "e", vec![set_of(100)])), Some(true));
    let bounds = route::cancelled(CancelCause::Requested);
    let stopped = package.call(
        &name("p"),
        vec![set_of(100)],
        &ObjectEnvironment::default(),
        &mut route::root(&bounds),
    );
    assert!(
        matches!(
            stopped,
            Err(filament_eval::CallFailure::Cancelled(
                CancelCause::Requested
            ))
        ),
        "a cancelled handle stops the call before its visits: {stopped:?}"
    );
}

/// `d(n)` under `live_occurrences`, with its peak live occurrences.
fn recurse(package: &CheckedPackage, n: i64, live_occurrences: u64) -> (Outcome<Value>, u64) {
    let bounds = route::bounds();
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        route::bounds(),
        route::builder(route::STORAGE_BYTES),
    )
    .expect("the supplied-value run starts");
    let evaluation = fsl_eval::value::call_checked_package_with_session_limits(
        package,
        &name("d"),
        vec![Value::Integer(Integer::from(n))],
        &ObjectEnvironment::default(),
        &mut route::root(&bounds),
        &mut run,
        SessionLimits {
            live_occurrences,
            held: 0,
            held_frames: 0,
        },
    )
    .expect("the checked package call runs");
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("a kernel outcome, not {:?}", evaluation.outcome);
    };
    (outcome, evaluation.peak_live_occurrences)
}

/// NFR-130-AC-3: a recursion 200,000 calls deep completes under a
/// live-occurrence bound at its peak, and one below the peak stops with the
/// live-occurrence record before pushing the next frame; no outcome names a
/// recursion-depth limit.
#[trace("TC-1930", "NFR-130-AC-3")]
#[test]
fn a_deep_recursion_stops_only_on_the_live_occurrence_bound() {
    let package = package();
    let (outcome, peak) = recurse(&package, 200_000, u64::MAX);
    assert!(
        matches!(&outcome, Outcome::Completed(Value::Integer(zero)) if *zero == Integer::from(0_i64)),
        "{outcome:?}"
    );
    assert!(
        peak >= 200_000,
        "at least one live occurrence per frame: {peak}"
    );
    let (at_peak, _) = recurse(&package, 200_000, peak);
    assert!(
        matches!(&at_peak, Outcome::Completed(Value::Integer(zero)) if *zero == Integer::from(0_i64)),
        "{at_peak:?}"
    );
    let (short, _) = recurse(&package, 200_000, peak - 1);
    let Outcome::Stopped(Stop::ValueLimit {
        limit: LimitKind::LiveOccurrences,
        bound,
        needed,
    }) = short
    else {
        panic!("one below the peak stops on the live-occurrence bound: {short:?}");
    };
    assert_eq!(bound, peak - 1);
    assert!(
        matches!(needed, Needed::Exact(amount) | Needed::AtLeast(amount) if amount > bound),
        "{needed:?}"
    );
}

/// NFR-130-AC-1: a retained collection result completes at the smallest
/// storage bound that holds it, and one byte below stops with the owner's
/// storage-limit record, its bound and the needed amount, and no partial
/// result.
#[trace("TC-1931", "NFR-130-AC-1")]
#[test]
fn a_retained_result_completes_at_its_storage_bound_and_stops_one_byte_below() {
    let package = package();
    let bounds = route::bounds();
    let full = call(&package, "c", Vec::new());
    assert!(
        matches!(full, Outcome::Completed(Value::Collection(_))),
        "{full:?}"
    );
    let completes = |bytes: u64| {
        matches!(
            call_in(&package, "c", Vec::new(), &bounds, bytes),
            Outcome::Completed(_)
        )
    };
    let (mut short, mut enough) = (0_u64, route::STORAGE_BYTES);
    assert!(
        !completes(short),
        "a zero-byte owner holds no retained result"
    );
    while enough - short > 1 {
        let middle = short + (enough - short) / 2;
        if completes(middle) {
            enough = middle;
        } else {
            short = middle;
        }
    }
    let at_bound = call_in(&package, "c", Vec::new(), &bounds, enough);
    let (Outcome::Completed(at_bound), Outcome::Completed(full)) = (&at_bound, &full) else {
        panic!("both runs complete: {at_bound:?}, {full:?}");
    };
    assert!(
        matches!(
            filament_exact::member_equal(at_bound, full, &kernel::bounds(), &kernel::storage()),
            Outcome::Completed(true)
        ),
        "the run at the bound returns the same collection"
    );
    let below = call_in(&package, "c", Vec::new(), &bounds, enough - 1);
    let Outcome::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
        bound, requested, ..
    })) = below
    else {
        panic!("one byte below the bound stops on storage: {below:?}");
    };
    assert_eq!(bound, enough - 1);
    assert!(
        matches!(requested, Needed::Exact(amount) | Needed::AtLeast(amount) if amount > 0),
        "{requested:?}"
    );
}
