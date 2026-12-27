// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-277-AC-4, FR-277-AC-5 (TC-830, TC-906): the supplied-value
//! admission phase of the public checked call. Cancellation, invalid input,
//! value limits and storage stops retain their phase context before evaluation.

use crate::support::route;
use crate::RouteCopy as _;
use filament_semantic_value::checking::CheckMode;

use filament_eval::CallFailure;
use filament_eval::FamilyOutcome;
use filament_exact::{form, Cancel, CancelCause, Integer, Outcome, Value, ValueType};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::supplied_membership::{
    InvalidMembershipCause, MembershipPart, PathStep,
};
use filament_semantic_value::supplied_stop::{
    AttemptedCount, SuppliedCause, SuppliedEvent, SuppliedFailure, SuppliedLimitKind,
    SuppliedLimits, SuppliedLocus, SuppliedPhase, SuppliedRun, SuppliedStop, SuppliedStorageUnit,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

const UNIT: &str = "function seq using v(xs: Sequence<Boolean>[0, 64]): Boolean pure { false }\n\
     function money using v(d: Decimal[0, 100; 0, 2; exact]): Boolean pure { false }\n\
     function digits using v(xs: Sequence<Int[0, 9]>[0, 8]): Boolean pure { false }\n\
     function moneys using v(xs: Sequence<Decimal[0, 100; 0, 2; exact]>[0, 8]): Boolean pure { false }\n\
     function wide_lower using v(xs: Sequence<Decimal[-100000, 100; 0, 2; exact]>[0, 8]): Boolean pure { false }\n\
     function wide_upper using v(xs: Sequence<Decimal[0, 100000; 0, 2; exact]>[0, 8]): Boolean pure { false }\n";

fn package() -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{UNIT}"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the assembler builds the package declarations");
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

fn name(function: &str) -> QualifiedName {
    QualifiedName::unqualified(
        function,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("an identifier")
}

/// A `Sequence<Boolean>` of `count` elements, typed as `function`'s
/// parameter `index`.
fn booleans(package: &CheckedPackage, function: &str, index: usize, count: usize) -> Value {
    let callable = package
        .checked()
        .functions()
        .callable(function)
        .expect("declared");
    let ValueType::Collection(declared) = &callable.parameters()[index].1 else {
        panic!("a collection parameter");
    };
    match form(
        declared,
        (0..count).map(|_| Value::Boolean(true)).collect(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    ) {
        Outcome::Completed(value) => value,
        other => panic!("the sequence forms: {other:?}"),
    }
}

/// One `call_supplied` of `function` under `limits` and `cancel`.
fn call(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    limits: SuppliedLimits,
    cancel: Cancel,
) -> (Result<filament_eval::Evaluation, CallFailure>, SuppliedRun) {
    call_in(
        package,
        function,
        arguments,
        limits,
        filament_exact::Bounds::new(route::LIMITS, cancel),
    )
}

/// [`call`] whose supplied run holds `run_bounds`: the kernel value limits
/// that bound the run's own comparisons.
fn call_in(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    limits: SuppliedLimits,
    run_bounds: filament_exact::Bounds,
) -> (Result<filament_eval::Evaluation, CallFailure>, SuppliedRun) {
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let mut run = SuppliedRun::new(limits, run_bounds, route::builder(route::STORAGE_BYTES))
        .expect("the run");
    let result = package.call_supplied(
        &name(function),
        arguments,
        &ObjectEnvironment::default(),
        &mut ctx,
        &mut run,
    );
    (result, run)
}

fn stop_of(failure: Result<filament_eval::Evaluation, CallFailure>) -> SuppliedStop {
    match failure {
        Err(CallFailure::Supplied(stop)) => *stop,
        other => panic!("a supplied-phase stop, got {other:?}"),
    }
}

/// The run's full record of its first stop: the phase context that
/// accompanies the invalid-input and cancellation failures, which keep
/// their own arms of the checked call's error.
fn recorded(run: &SuppliedRun) -> &SuppliedStop {
    match run.failure() {
        Some(SuppliedFailure::Stop(stop)) => stop,
        other => panic!("a recorded supplied-phase stop, got {other:?}"),
    }
}

/// FR-277-AC-5: the original handle reaches the first helper: a handle
/// cancelled before admission stops it with its original cause, as a
/// cancellation and not as a limit, in each cause.
#[trace("TC-830", "FR-277-AC-5")]
#[test]
fn a_handle_cancelled_before_admission_stops_it_with_its_original_cause() {
    let package = package();
    let argument = booleans(&package, "seq", 0, 2);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let (result, run) = call(
            &package,
            "seq",
            vec![argument.route_copy()],
            SuppliedLimits::default(),
            cancel,
        );
        assert!(
            matches!(result, Err(CallFailure::Cancelled(original)) if original == cause),
            "the existing cancelled failure with its original cause: {result:?}"
        );
        let stop = recorded(&run);
        assert_eq!(stop.cause, SuppliedCause::Cancelled(cause));
        assert!(stop.limit().is_none(), "a cancellation is not a limit");
        assert_eq!(stop.context.phase, SuppliedPhase::Admission);
        assert_eq!(stop.context.parameter, Some(0));
        assert_eq!(stop.context.event, Some(SuppliedEvent::ValueVisit));
    }
}

/// FR-277-AC-4: a value that is not a member of its parameter's type
/// retains the original `WrongValueKind` refusal and parameter, with the
/// phase context; it is neither a limit nor a failed predicate.
#[trace("TC-830", "FR-277-AC-4")]
#[test]
fn invalid_input_keeps_its_refusal_and_gains_the_phase_context() {
    let package = package();
    let (result, run) = call(
        &package,
        "seq",
        vec![Value::Boolean(true)],
        SuppliedLimits::default(),
        Cancel::new(),
    );
    assert!(
        matches!(
            result,
            Err(CallFailure::Input(InputRefusal::WrongValueKind {
                parameter: 0
            }))
        ),
        "the existing input refusal: {result:?}"
    );
    let stop = recorded(&run);
    assert_eq!(
        stop.cause,
        SuppliedCause::Input {
            refusal: InputRefusal::WrongValueKind { parameter: 0 },
            membership: Some(InvalidMembershipCause::Kind),
        }
    );
    assert_eq!(stop.context.phase, SuppliedPhase::Admission);
    assert_eq!(stop.context.parameter, Some(0));
    assert_eq!(stop.context.event, Some(SuppliedEvent::ValueVisit));
}

/// FR-277-AC-4: the public `call` admits a sequence under the default limits.
#[trace("TC-830", "FR-277-AC-4")]
#[test]
fn the_plain_call_admits_the_sequence_under_default_limits() {
    let package = package();
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let evaluation = package
        .call(
            &name("seq"),
            vec![booleans(&package, "seq", 0, 3)],
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .expect("the default limits admit it");
    assert!(matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
    ));
}

/// A Decimal argument admits under the default numeric magnitude and stops
/// before evaluation when the bound is too small for an operand.
#[test]
fn a_decimal_argument_is_admitted_through_the_bounded_caller() {
    let package = package();
    let call = |limits: SuppliedLimits, coefficient: i64| {
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let mut run = SuppliedRun::new(
            limits,
            route::bounds(),
            route::builder(route::STORAGE_BYTES),
        )
        .expect("the run");
        package.call_supplied(
            &name("money"),
            vec![Value::Decimal(crate::support::kernel::decimal(
                Integer::from(coefficient),
                2,
            ))],
            &ObjectEnvironment::default(),
            &mut ctx,
            &mut run,
        )
    };
    let admitted = call(SuppliedLimits::default(), 150);
    assert!(matches!(
        admitted.expect("a decimal is admitted").outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
    ));
    let starved = call(
        SuppliedLimits::default().with_numeric_magnitude_bits(1),
        150,
    );
    let Err(CallFailure::Supplied(stop)) = starved else {
        panic!("the magnitude bound stops admission: {starved:?}");
    };
    let limit = stop.limit().expect("a limit");
    assert_eq!(limit.limit_kind, SuppliedLimitKind::NumericMagnitudeBits);
    assert_eq!(limit.limit, 1);
    assert!(limit.next_charge > 1);
    assert_eq!(limit.counter, AttemptedCount::Count(limit.next_charge));
    assert_eq!(stop.context.event, Some(SuppliedEvent::ValueVisit));
    // A value outside the declared domain is the ordinary input refusal.
    let outside = call(SuppliedLimits::default(), 1_000_000);
    assert!(matches!(
        outside,
        Err(CallFailure::Input(InputRefusal::WrongValueKind {
            parameter: 0
        }))
    ));
}

/// FR-277-AC-4: a numeric magnitude stop locates the collection element
/// whose membership check exceeded the bound. The exact bound admits it.
#[trace("TC-830", "FR-277-AC-4", "FR-486-AC-6")]
#[test]
fn a_denied_event_names_its_rooted_locus() {
    let package = package();
    let callable = package
        .checked()
        .functions()
        .callable("digits")
        .expect("declared");
    let ValueType::Collection(declared) = &callable.parameters()[0].1 else {
        panic!("a collection parameter");
    };
    let Outcome::Completed(argument) = form(
        declared,
        (0..8)
            .map(|_| Value::Integer(Integer::from(3_i64)))
            .collect(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    ) else {
        panic!("the sequence forms");
    };
    let call = |limits: SuppliedLimits| {
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let mut run = SuppliedRun::new(
            limits,
            route::bounds(),
            route::builder(route::STORAGE_BYTES),
        )
        .expect("the run");
        package.call_supplied(
            &name("digits"),
            vec![argument.route_copy()],
            &ObjectEnvironment::default(),
            &mut ctx,
            &mut run,
        )
    };
    // The endpoint 9 has 4 bits. The element type chain is compared under
    // the run's kernel bounds. The supplied limit bounds each value-in-domain
    // comparison, which stops on the declared upper endpoint.
    let stop = stop_of(call(SuppliedLimits::default().with_numeric_magnitude_bits(3)));
    assert_eq!(stop.context.phase, SuppliedPhase::Admission);
    let limit = stop.limit().expect("a limit");
    assert_eq!(limit.limit_kind, SuppliedLimitKind::NumericMagnitudeBits);
    assert_eq!(limit.limit, 3);
    assert_eq!(limit.next_charge, 4);
    assert_eq!(limit.operand.map(|operand| operand.as_str()), Some("upper"));
    assert_eq!(
        stop.context.locus,
        Some(SuppliedLocus::Membership {
            argument: 0,
            steps_from_leaf: vec![PathStep::CollectionElement(0)],
            part: MembershipPart::Value,
        })
    );
    call(SuppliedLimits::default().with_numeric_magnitude_bits(4))
        .expect("four bits admit every operand");
}

/// FR-277-AC-4 (TC-906), IR-798: a Decimal retained type link is bounded on
/// each of its four coefficient endpoints by the run's kernel magnitude
/// bound. The stop is the typed magnitude `limit` cause with the measured
/// bits and the bound, on the type-comparison event before the call; a
/// bound equal to the measured bits admits.
#[trace("TC-906", "FR-277-AC-4")]
#[test]
fn a_decimal_type_link_over_the_run_bound_stops_on_the_type_comparison() {
    let run_bounds = |bits: u64| {
        filament_exact::Bounds::new(
            filament_exact::ValueLimits {
                integer_bits: bits,
                ..route::LIMITS
            },
            Cancel::new(),
        )
    };
    let package = package();
    let empty = |function: &str| {
        let callable = package
            .checked()
            .functions()
            .callable(function)
            .expect("declared");
        let ValueType::Collection(declared) = &callable.parameters()[0].1 else {
            panic!("a collection parameter");
        };
        match form(
            declared,
            Vec::new(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        ) {
            Outcome::Completed(value) => value,
            other => panic!("the sequence forms: {other:?}"),
        }
    };
    // (function called, function whose type the value carries, endpoint,
    // bound, measured bits). 100 has 7 bits; 100000 has 17.
    let cases = [
        ("moneys", "moneys", "expected upper", 6_u64, 7_u64),
        ("wide_lower", "wide_lower", "expected lower", 16, 17),
        ("moneys", "wide_lower", "actual lower", 16, 17),
        ("moneys", "wide_upper", "actual upper", 16, 17),
    ];
    for (function, carried, endpoint, bits, measured) in cases {
        let (result, _) = call_in(
            &package,
            function,
            vec![empty(carried)],
            SuppliedLimits::default(),
            run_bounds(bits),
        );
        let Err(CallFailure::Supplied(stop)) = result else {
            panic!("{endpoint}: a bound of {bits} bits denies: {result:?}");
        };
        let limit = stop.limit().expect("a limit");
        assert_eq!(
            limit.limit_kind,
            SuppliedLimitKind::Value(filament_exact::LimitKind::IntegerBits)
        );
        assert_eq!(limit.limit, bits, "{endpoint}");
        assert_eq!(limit.next_charge, measured, "{endpoint}");
        assert_eq!(stop.context.event, Some(SuppliedEvent::TypeComparison));
    }
    // A bound at the measured bits admits every endpoint.
    for (function, carried) in [("moneys", "moneys"), ("wide_lower", "wide_lower")] {
        let (result, _) = call_in(
            &package,
            function,
            vec![empty(carried)],
            SuppliedLimits::default(),
            run_bounds(17),
        );
        result.unwrap_or_else(|failure| panic!("{function}: 17 bits admit: {failure:?}"));
    }
}

/// One `call_supplied` of `seq` over three booleans whose supplied run holds
/// `bytes` of storage.
fn seq_with_storage(
    package: &CheckedPackage,
    bytes: u64,
) -> Result<filament_eval::Evaluation, CallFailure> {
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        route::bounds(),
        route::builder(bytes),
    )
    .expect("the run");
    package.call_supplied(
        &name("seq"),
        vec![booleans(package, "seq", 0, 3)],
        &ObjectEnvironment::default(),
        &mut ctx,
        &mut run,
    )
}

/// FR-277-AC-5 (TC-906, TC-907): a short storage budget for admission is the
/// typed `Storage` (Allocation) stop, distinct from Capacity, invalid input, a
/// limit and a cancellation; the same input then admits with sufficient
/// storage.
#[trace("TC-906", "FR-277-AC-5")]
#[test]
fn a_denied_reservation_is_a_typed_allocation_stop_and_the_retry_admits() {
    let package = package();
    let result = seq_with_storage(&package, 0);
    let stop = stop_of(result);
    let SuppliedCause::Storage(storage) = &stop.cause else {
        panic!("a typed Allocation stop, got {:?}", stop.cause);
    };
    assert!(storage.requested > 0);
    assert!(matches!(storage.unit, SuppliedStorageUnit::Bytes));
    assert_eq!(stop.context.phase, SuppliedPhase::Admission);
    assert_eq!(stop.context.parameter, Some(0));
    assert!(stop.limit().is_none());

    let retry = seq_with_storage(&package, route::STORAGE_BYTES);
    retry.expect("a sufficient permit admits the same input");
}
