// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-137 (FR-049-AC-7, NFR-009-AC-3): caller-owned bounds across the
//! checked-term entry points `CheckedPackageEvaluation::{call, evaluate}`.
//!
//! Every fixture is source compiled through S1 and S2 and checked by S3, then
//! called under an execution context. A value bound below the fixture's need
//! stops with that bound's typed record and no completed value; a storage
//! bound stops with the physical record of the owner it ran on; a cancelled
//! handle stops with its cause. A retry under sufficient bounds returns the
//! same result and leaves the inputs unchanged.

use filament_eval::{CallFailure, Evaluation, FamilyOutcome};
use filament_exact::{
    admit_text, CancelCause, Integer, LimitKind, Needed, Outcome, PhysicalStop, Stop, Text,
    TextPayload, TextProfile, TextType, Value, ValueLimits,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::supplied_stop::SuppliedCause;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::Expression;
use fsl_foundation::{QualifiedName, QualifiedNameError};
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::kernel::same_outcome as same;
use crate::support::{kernel, route};

/// The eight value-size limits of the bounds.
const SIZE_LIMITS: [LimitKind; 8] = [
    LimitKind::IntegerBits,
    LimitKind::DecimalDigits,
    LimitKind::ScaleExpansion,
    LimitKind::TextInputBytes,
    LimitKind::TextScalars,
    LimitKind::NormalizedScalars,
    LimitKind::UnitEdges,
    LimitKind::ValueOccurrences,
];

const SEQUENCE_ELEMENTS: [i64; 3] = [1, 2, 3];

const UNIT: &str = "dimension Time;\n\
 unit s : Time = rational(1, 1);\n\
 unit ms : Time = rational(1, 1000) * s;\n\
 unit us : Time = rational(1, 1000) * ms;\n\
 type Total = Integer;\n\
 record Chain { head: Int[0, 9]; tail: Chain?; }\n\
 function integer_sum using v(): Integer pure { 1099511627776 + 3 }\n\
 function decimal_sum using v(): Decimal[0, 2000000; 0, 3; exact] pure { decimal(123, 0) + decimal(5, 3) }\n\
 function text_order using v(a: Text[0, 16; nfd], b: Text[0, 16; nfd]): Boolean pure { a < b }\n\
 function unit_chain using v(): Boolean pure { convert<Quantity<s>>(5 us) = 5 s }\n\
 function two_elements using v(): Sequence<Integer>[0, 16] pure { sequence[1, 2] }\n\
 function three_elements using v(): Sequence<Integer>[0, 16] pure { sequence[@sequence-elements@] }\n\
 function nothing using v(): Boolean pure { true }\n\
 function link0 using v(x: Integer): Boolean pure { true }\n\
 function link1 using v(x: Integer): Boolean pure { link0(x) }\n\
 function link2 using v(x: Integer): Boolean pure { link1(x) }\n\
 function walk using v(xs: Sequence<Int[0, 9]>[0, 2000000]): Integer pure { sum<Total>(x in xs: x) }\n\
 function head_above using v(l: Chain): Boolean pure { l.head > 5 }\n";

/// Compile `declarations` as one complete-V1 unit into a checked package.
fn package_of(declarations: &str) -> CheckedPackage {
    let parser_context = fsl_cst::ParserContext::new();
    let elements = SEQUENCE_ELEMENTS
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let declarations = declarations.replace("@sequence-elements@", &elements);
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{declarations}"
    );
    let parsed = fsl_cst::parse(
        &parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default()
            .with_tokens(1 << 24)
            .with_nodes(1 << 24)
            .with_source_bytes(1 << 26),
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
                CheckingLimits::default()
                    .with_nodes(1 << 30)
                    .with_input_bytes(1 << 30),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the unit checks"),
    )
}

fn name(function: &str) -> QualifiedName {
    QualifiedName::unqualified(function, &kernel::bounds(), &kernel::storage()).unwrap_or_else(
        |error| match error {
            QualifiedNameError::Stopped(stop) => std::panic::panic_any(stop),
            invalid => panic!("fixture name {function:?} is invalid: {invalid}"),
        },
    )
}

fn int(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

/// A `Text[0, 16; nfd]` value holding `payload`.
fn text(payload: &str) -> Value {
    let (bounds, storage) = (kernel::bounds(), kernel::storage());
    let payload = kernel::built(TextPayload::construct(payload, None, &bounds, &storage));
    let text: Text = admit_text(
        &payload,
        &TextType::new(0, 16, TextProfile::Nfd).expect("a text type"),
        &bounds,
        &storage,
    )
    .completed()
    .expect("the text admits");
    Value::Text(text)
}

/// The route limits with `kind` set to `bound` and the others sufficient.
fn only(kind: LimitKind, bound: u64) -> ValueLimits {
    let mut limits = route::LIMITS;
    match kind {
        LimitKind::IntegerBits => limits.integer_bits = bound,
        LimitKind::DecimalDigits => limits.decimal_digits = bound,
        LimitKind::ScaleExpansion => limits.scale_expansion = bound,
        LimitKind::TextInputBytes => limits.text_input_bytes = bound,
        LimitKind::TextScalars => limits.text_scalars = bound,
        LimitKind::NormalizedScalars => limits.normalized_scalars = bound,
        LimitKind::UnitEdges => limits.unit_edges = bound,
        LimitKind::ValueOccurrences => limits.value_occurrences = bound,
        // The session-level limit is not a value limit of the bounds.
        LimitKind::LiveOccurrences => {}
    }
    limits
}

fn kernel_outcome(evaluation: Evaluation) -> Outcome<Value> {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected FamilyOutcome::Evaluated(_), got {other:?}"),
    }
}

/// The outcome of `function` called with `arguments` under `bounds` and
/// storage owners of `storage_bytes` each, or the call failure that stopped
/// it before evaluation.
fn call_under(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    bounds: &filament_exact::Bounds,
    storage_bytes: u64,
) -> Result<Outcome<Value>, CallFailure> {
    let mut ctx = route::root_with_storage(bounds, storage_bytes);
    package
        .call(
            &name(function),
            arguments,
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .map(kernel_outcome)
}

/// `function` called with `arguments` under `limits`.
fn call(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    limits: ValueLimits,
) -> Outcome<Value> {
    call_under(
        package,
        function,
        arguments,
        &route::bounds_of(limits),
        route::STORAGE_BYTES,
    )
    .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

/// One fixture per value-size limit: the function and its arguments.
struct Case {
    limit: LimitKind,
    function: &'static str,
    arguments: fn() -> Vec<Value>,
}

fn cases() -> Vec<Case> {
    let text_arguments: fn() -> Vec<Value> = || vec![text("\u{e9}\u{e9}"), text("")];
    let none: fn() -> Vec<Value> = Vec::new;
    vec![
        Case {
            limit: LimitKind::IntegerBits,
            function: "integer_sum",
            arguments: none,
        },
        Case {
            limit: LimitKind::DecimalDigits,
            function: "decimal_sum",
            arguments: none,
        },
        Case {
            limit: LimitKind::ScaleExpansion,
            function: "decimal_sum",
            arguments: none,
        },
        Case {
            limit: LimitKind::TextInputBytes,
            function: "text_order",
            arguments: text_arguments,
        },
        Case {
            limit: LimitKind::TextScalars,
            function: "text_order",
            arguments: text_arguments,
        },
        Case {
            limit: LimitKind::NormalizedScalars,
            function: "text_order",
            arguments: text_arguments,
        },
        Case {
            limit: LimitKind::UnitEdges,
            function: "unit_chain",
            arguments: none,
        },
        Case {
            limit: LimitKind::ValueOccurrences,
            function: "three_elements",
            arguments: none,
        },
    ]
}

/// The value-limit record of `outcome` for `limit` at `bound`; any other
/// outcome, a completed value included, fails the test.
fn value_limit_stop(
    stopped: &Result<Outcome<Value>, CallFailure>,
    limit: LimitKind,
    bound: u64,
) -> Needed {
    match stopped {
        Ok(Outcome::Stopped(Stop::ValueLimit {
            limit: stopped,
            bound: at,
            needed,
        })) if *stopped == limit && *at == bound => *needed,
        other => panic!("{limit:?} at {bound}: expected its value-limit stop, got {other:?}"),
    }
}

/// TC-137 / FR-049-AC-7: each value-size limit set to zero stops its fixture
/// with that limit's typed record and no completed value; the needed amount
/// is above the bound, and the same call under sufficient bounds completes
/// with the result of the first sufficient run. The text fixtures take their
/// texts as arguments, so a zero text limit stops their admission with the
/// supplied-limit record before evaluation.
#[trace("TC-137", "FR-049-AC-7")]
#[test]
fn every_value_limit_stops_its_fixture_and_a_sufficient_retry_completes() {
    let package = package_of(UNIT);
    let cases = cases();
    assert_eq!(
        cases.iter().map(|case| case.limit).collect::<Vec<_>>(),
        SIZE_LIMITS,
        "one fixture for each value-size limit"
    );
    for case in &cases {
        let full = call(&package, case.function, (case.arguments)(), route::LIMITS);
        assert!(
            matches!(full, Outcome::Completed(_)),
            "{:?}: sufficient bounds complete: {full:?}",
            case.limit
        );
        let zero = call_under(
            &package,
            case.function,
            (case.arguments)(),
            &route::bounds_of(only(case.limit, 0)),
            route::STORAGE_BYTES,
        );
        let admitted_text = matches!(
            case.limit,
            LimitKind::TextInputBytes | LimitKind::TextScalars | LimitKind::NormalizedScalars
        );
        if admitted_text {
            assert!(
                matches!(
                    &zero,
                    Err(CallFailure::Supplied(stop))
                        if matches!(stop.cause, SuppliedCause::Limit(_))
                ),
                "{:?}: the supplied text stops at admission: {zero:?}",
                case.limit
            );
        } else {
            let needed = value_limit_stop(&zero, case.limit, 0);
            assert!(
                matches!(needed, Needed::Exact(amount) | Needed::AtLeast(amount) if amount > 0),
                "{:?}: the needed amount is above the bound: {needed:?}",
                case.limit
            );
        }
        let retry = call(&package, case.function, (case.arguments)(), route::LIMITS);
        assert!(
            same(&retry, &full),
            "{:?}: the retry returns the same result",
            case.limit
        );
    }
}

/// TC-137 / FR-049-AC-7: a fixture that needs no value size completes with
/// every value limit at zero but the value-occurrence bound at one: the
/// kernel counts the result occurrence itself.
#[trace("TC-137", "FR-049-AC-7")]
#[test]
fn a_fixture_with_no_value_size_completes_with_every_value_limit_at_zero() {
    let package = package_of(UNIT);
    let full = call(&package, "nothing", Vec::new(), route::LIMITS);
    for limit in SIZE_LIMITS {
        let bound = u64::from(limit == LimitKind::ValueOccurrences);
        let at_zero = call(&package, "nothing", Vec::new(), only(limit, bound));
        assert!(same(&at_zero, &full), "{limit:?}: completes: {at_zero:?}");
    }
}

/// A checked Boolean constant needs no value size: every value limit at zero
/// admits the whole evaluation.
#[trace("TC-137", "FR-049-AC-7")]
#[test]
fn a_checked_constant_completes_with_every_value_limit_at_zero() {
    let package = package_of(UNIT);
    let expression = package
        .checker_record()
        .check_expression(
            Vec::new(),
            &Expression::boolean(true),
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("the constant checks");
    let zero = ValueLimits {
        integer_bits: 0,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        // The kernel counts the result occurrence itself.
        value_occurrences: 1,
    };
    let bounds = route::bounds_of(zero);
    let mut ctx = route::root(&bounds);
    let evaluation = package
        .evaluate(
            &expression,
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    assert!(matches!(
        kernel_outcome(evaluation),
        Outcome::Completed(Value::Boolean(true))
    ));
}

/// A checked expression calling `link0(1)`, evaluated through
/// `CheckedPackageEvaluation::evaluate` under `bounds` and owners of
/// `storage_bytes`.
fn evaluate_link0(
    package: &CheckedPackage,
    bounds: &filament_exact::Bounds,
    storage_bytes: u64,
) -> Result<Evaluation, CallFailure> {
    let expression = package
        .checker_record()
        .check_expression(
            Vec::new(),
            &Expression::call("link0".to_owned(), vec![Expression::integer(1_i64)]),
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("the expression checks");
    let mut ctx = route::root_with_storage(bounds, storage_bytes);
    package.evaluate(
        &expression,
        Vec::new(),
        &ObjectEnvironment::default(),
        &mut ctx,
    )
}

/// TC-137 C1 / FR-049-AC-7: a cancelled handle stops `call` and `evaluate`
/// with its cause and no completed value; a fresh handle completes.
#[trace("TC-137", "FR-049-AC-7")]
#[test]
fn a_cancelled_call_and_evaluate_stop_with_the_cause_and_a_fresh_retry_completes() {
    let package = package_of(UNIT);
    let cancelled = route::cancelled(CancelCause::Requested);
    // A handle cancelled before the call stops it before admission: the call
    // failure carries the cause, and no value.
    let called = call_under(
        &package,
        "link2",
        vec![int(1)],
        &cancelled,
        route::STORAGE_BYTES,
    );
    assert!(
        matches!(called, Err(CallFailure::Cancelled(CancelCause::Requested))),
        "no completed value under a cancelled handle: {called:?}"
    );
    // `evaluate` sees a handle cancelled before it at admission too, though
    // the argument-free `link0(1)` has nothing to admit.
    let evaluated = evaluate_link0(&package, &cancelled, route::STORAGE_BYTES);
    assert!(
        matches!(
            evaluated,
            Err(CallFailure::Cancelled(CancelCause::Requested))
        ),
        "no completed value under a cancelled handle: {evaluated:?}"
    );

    let retry = call(&package, "link2", vec![int(1)], route::LIMITS);
    assert!(matches!(retry, Outcome::Completed(Value::Boolean(true))));
    let evaluation = evaluate_link0(&package, &route::bounds(), route::STORAGE_BYTES)
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    assert!(matches!(
        kernel_outcome(evaluation),
        Outcome::Completed(Value::Boolean(true))
    ));
}

/// TC-137 C2 / NFR-009-AC-3: a storage owner too small for the retained
/// result is the physical record of that owner, distinct from a value-limit
/// stop, with the needed amount exact and not saturated; the same call under
/// a sufficient owner completes.
#[trace("TC-137", "NFR-009-AC-3")]
#[test]
fn a_storage_bound_is_the_owners_physical_record_not_a_value_limit() {
    let package = package_of(UNIT);
    let stopped = call_under(&package, "three_elements", Vec::new(), &route::bounds(), 0);
    let Ok(Outcome::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
        bound, requested, ..
    }))) = stopped
    else {
        panic!("a zero-byte owner stops with its physical record: {stopped:?}");
    };
    assert_eq!(bound, 0);
    assert!(
        matches!(requested, Needed::Exact(amount) | Needed::AtLeast(amount) if amount > 0),
        "the requested bytes are a representable amount above the bound: {requested:?}"
    );
    let retry = call(&package, "three_elements", Vec::new(), route::LIMITS);
    assert!(matches!(retry, Outcome::Completed(Value::Collection(_))));
}

/// Run `body` against `package` on a thread with a 512 KiB stack.
fn on_small_stack<T: Send>(body: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn_scoped(scope, body)
            .expect("spawn a 512 KiB thread")
            .join()
            .expect("the evaluation does not overflow a 512 KiB stack")
    })
}

/// `links` predicates, `q0` returning true and each later one calling the
/// one before.
fn predicate_chain(links: usize) -> String {
    let mut source = String::from("function q0 using v(x: Integer): Boolean pure { true }\n");
    for link in 1..links {
        source.push_str(&format!(
            "function q{link} using v(x: Integer): Boolean pure {{ q{}(x) }}\n",
            link - 1
        ));
    }
    source
}

/// TC-137: a 10,000-call nested predicate chain completes on a 512 KiB
/// stack, and a cancelled handle stops it with its cause.
#[trace("TC-137")]
#[test]
fn a_ten_thousand_call_predicate_chain_completes_on_a_512_kib_stack() {
    const LINKS: usize = 10_000;
    let package = package_of(&predicate_chain(LINKS));
    let last = format!("q{}", LINKS - 1);
    on_small_stack(|| {
        let full = call(&package, &last, vec![int(1)], route::LIMITS);
        assert!(
            matches!(full, Outcome::Completed(Value::Boolean(true))),
            "{full:?}"
        );
        let stopped = call_under(
            &package,
            &last,
            vec![int(1)],
            &route::cancelled(CancelCause::Requested),
            route::STORAGE_BYTES,
        );
        assert!(
            matches!(stopped, Err(CallFailure::Cancelled(CancelCause::Requested))),
            "{stopped:?}"
        );
    });
}

/// TC-137: a 100,000-record-deep input, built, evaluated and dropped on a
/// 512 KiB stack, completes with its value and the same result on a retry.
#[trace("TC-137")]
#[test]
fn a_hundred_thousand_record_deep_input_completes_on_a_512_kib_stack() {
    const DEPTH: usize = 100_000;
    let package = package_of(UNIT);
    on_small_stack(|| {
        let (bounds, storage) = (kernel::bounds(), kernel::storage());
        let types = package.checked().scope().types();
        let declaration = types
            .composites()
            .find(|composite| composite.name() == "Chain")
            .expect("the unit declares Chain")
            .key();
        let link = |tail: filament_exact::FieldValue| {
            types
                .record(
                    declaration.clone(),
                    vec![
                        ("head", filament_exact::FieldValue::Present(int(1))),
                        ("tail", tail),
                    ],
                    &bounds,
                    &storage,
                )
                .expect("a well-typed link")
        };
        let mut deep = link(filament_exact::FieldValue::Absent);
        for _ in 1..DEPTH {
            deep = link(filament_exact::FieldValue::Present(deep));
        }
        let copy = deep
            .checked_copy(&bounds, &storage)
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let first = call(&package, "head_above", vec![copy], route::LIMITS);
        assert!(
            matches!(first, Outcome::Completed(Value::Boolean(false))),
            "{first:?}"
        );
        let retry = call(&package, "head_above", vec![deep], route::LIMITS);
        assert!(same(&retry, &first), "{retry:?}");
    });
}
