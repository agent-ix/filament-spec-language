// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-262-AC-1 (TC-734): call depth is bounded by the run's storage and its
//! cancellation only, and 100,000-deep values and value types evaluate,
//! compare, clone and drop on a 512 KiB stack.
//!
//! Every case runs on a thread spawned with a 512 KiB stack, so a recursive
//! walk anywhere in the path overflows the test instead of passing quietly.

use crate::support::route;
use crate::RouteCopy as _;
use filament_eval::{
    CallFailure, Evaluation, ExecutionBackendChoice, FamilyOutcome, SessionLimits,
};
use filament_exact::{FieldValue, Integer, Outcome, Value, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::execution::{ExecuteLimits, ExecuteRequest, ExecuteSelection, SuppliedBackends};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;
use std::hash::{DefaultHasher, Hash, Hasher};

const DEPTH: u64 = 100_000;

/// The storage owners of the long-list case. Its charge is linear in
/// [`DEPTH`] and passes the route's default owners.
const LIST_BYTES: u64 = 1 << 30;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("spawns")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

fn package_of(declarations: &str) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{declarations}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "deep-values"),
        "deep-values.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("assembly");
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

fn call(
    package: &CheckedPackage,
    function: &str,
    argument: u64,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> FamilyOutcome<Value> {
    package
        .call(
            &QualifiedName::unqualified(
                function,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("an identifier"),
            vec![Value::Integer(Integer::from(argument))],
            &ObjectEnvironment::default(),
            ctx,
        )
        .expect("the call is admitted")
        .outcome
}

const TALLY: &str = "function tally using v(n: Int[0, 1000000]): Integer pure decreases(n) \
                     { if n = 0 then 0 else tally(n - 1) + 1 }";

fn assert_completed_with(outcome: &FamilyOutcome<Value>, expected: i64) {
    assert!(
        matches!(outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n)))
            if *n == Integer::from(expected)),
        "{outcome:?}"
    );
}

#[trace("TC-734", "FR-262-AC-1")]
#[test]
pub(super) fn a_100_000_deep_recursive_call_completes_and_stops_when_cancelled() {
    on_small_stack(|| {
        let package = package_of(TALLY);
        let bounds = route::bounds();
        let outcome = call(&package, "tally", DEPTH, &mut route::root(&bounds));
        assert_completed_with(&outcome, 100_000);

        // A cancelled handle is a typed stop with its cause, not a crash.
        let cancelled = route::cancelled(filament_exact::CancelCause::Deadline);
        let result = package.call(
            &QualifiedName::unqualified(
                "tally",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("an identifier"),
            vec![Value::Integer(Integer::from(DEPTH))],
            &ObjectEnvironment::default(),
            &mut route::root(&cancelled),
        );
        assert!(
            matches!(
                result,
                Err(CallFailure::Cancelled(
                    filament_exact::CancelCause::Deadline
                ))
            ),
            "{result:?}"
        );
    });
}

#[trace("TC-734", "FR-262-AC-1")]
#[test]
pub(super) fn a_call_that_exceeds_its_storage_returns_the_typed_stop_not_a_crash() {
    on_small_stack(|| {
        let package = package_of(TALLY);
        let bounds = route::bounds();
        let outcome = call(
            &package,
            "tally",
            DEPTH,
            &mut route::root_with_storage(&bounds, 1_000),
        );
        assert!(
            matches!(
                outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Physical(_)))
            ),
            "a 100,000-deep call on 1,000 bytes must stop: {outcome:?}"
        );
    });
}

/// TC-1121 FR-403-AC-7's recursive-count vector through the no_std entry on
/// the required 512 KiB stack.
pub(super) fn no_std_recursive_count_on_small_stack() -> Result<Evaluation, CallFailure> {
    on_small_stack(|| {
        let package = package_of(TALLY);
        let cancel = filament_exact::Cancel::new();
        let request = ExecuteRequest {
            selection: ExecuteSelection::Function {
                name: QualifiedName::unqualified(
                    "tally",
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("function name"),
                arguments: vec![Value::Integer(Integer::from(DEPTH))],
                environment: ObjectEnvironment::default(),
            },
            backend: ExecutionBackendChoice::Interpreter,
        };
        let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
        let mut meter = route::root(&meter_bounds);
        let limits = ExecuteLimits {
            prepare: fsl_eval::execution::PrepareLimits::default(),
            session: SessionLimits::default(),
        };
        let mut run = filament_semantic_value::supplied_stop::SuppliedRun::new(
            filament_semantic_value::supplied_stop::SuppliedLimits::default(),
            filament_exact::Bounds::new(route::LIMITS, cancel.clone()),
            route::builder(route::STORAGE_BYTES),
        )
        .expect("supplied run initializes");
        let evaluation = fsl_eval::execution::execute(
            &package,
            &request,
            &SuppliedBackends::default(),
            &limits,
            &mut meter,
            &mut run,
            &cancel,
        )
        .map(|executed| executed.evaluation)?;
        assert_completed_with(&evaluation.outcome, DEPTH as i64);
        Ok(evaluation)
    })
}

const CHAIN: &str = "record Link { head: Int[0,9]; tail: Option<Link>; } \
    function chain using v(n: Int[0,100000]): Option<Link> pure decreases(n) \
    { if n = 0 then none else Some(Link { head: 7, tail: chain(n - 1) }) }";

fn chain_length(value: &Value) -> u64 {
    let mut cursor = value;
    let mut length = 0;
    loop {
        let Value::Option(option) = cursor else {
            panic!("a chain is an option")
        };
        let Some(Value::Composite(link)) = option.payload() else {
            assert!(option.payload().is_none(), "a present link is a record");
            return length;
        };
        assert!(
            matches!(&link.slots()[0], FieldValue::Present(Value::Integer(head))
            if *head == Integer::from(7_i64))
        );
        let FieldValue::Present(tail) = &link.slots()[1] else {
            panic!("the optional-valued tail has a value")
        };
        cursor = tail;
        length += 1;
    }
}

#[test]
pub(super) fn a_100_000_long_list_evaluates_compares_clones_and_drops() {
    on_small_stack(|| {
        let package = package_of(CHAIN);
        let bounds = route::bounds();
        let storage = route::builder(LIST_BYTES);
        let deep_root = |bounds| route::root_with_storage(bounds, LIST_BYTES);
        let value = match call(&package, "chain", DEPTH, &mut deep_root(&bounds)) {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
            other => panic!("step 1: the list evaluates: {other:?}"),
        };
        assert_eq!(chain_length(&value), DEPTH);
        let cloned = value.route_copy();
        assert!(matches!(
            filament_exact::planned_equality(&value, &cloned, &bounds, &storage),
            Outcome::Completed(true)
        ));
        // A list one link shorter is not equal: the comparison is not
        // trivially true.
        let FamilyOutcome::Evaluated(Outcome::Completed(shorter)) =
            call(&package, "chain", DEPTH - 1, &mut deep_root(&bounds))
        else {
            panic!("the shorter list evaluates");
        };
        assert!(matches!(
            filament_exact::planned_equality(&value, &shorter, &bounds, &storage),
            Outcome::Completed(false)
        ));
        drop(cloned);
        drop(shorter);
        drop(value);
    });
}

#[test]
pub(super) fn a_100_000_deep_value_type_clones_compares_hashes_formats_and_drops() {
    on_small_stack(|| {
        let bounds = route::bounds();
        let storage = route::builder(route::STORAGE_BYTES);
        let nest = |base: ValueType| {
            let mut value_type = base;
            for _ in 0..DEPTH {
                value_type = ValueType::option(value_type, &bounds, &storage)
                    .expect("the route bounds admit one more option level");
            }
            value_type
        };
        let value_type = nest(ValueType::Boolean);
        let cloned = value_type
            .checked_copy(&bounds, &storage)
            .expect("the route bounds admit the copy");
        assert_eq!(value_type, cloned);
        assert_ne!(
            value_type,
            nest(ValueType::Integer),
            "the leaf decides equality"
        );
        let hash = |item: &ValueType| {
            let mut hasher = DefaultHasher::new();
            item.hash(&mut hasher);
            hasher.finish()
        };
        assert_eq!(hash(&value_type), hash(&cloned));
        let debug = format!("{value_type:?}");
        // The kernel's `Debug` names the outermost kind and never walks the
        // shared type graph.
        assert_eq!(debug, "ValueType(\"Option\")");
        drop(cloned);
        drop(value_type);
    });
}
