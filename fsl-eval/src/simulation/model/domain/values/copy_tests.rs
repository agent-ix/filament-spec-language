// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real native scalar data through the original Domain copy stage. These
//! component controls do not claim a complete H execution or Clone recovery.

use filament_eval::FamilyOutcome;
use filament_exact::{
    Cancel, CancelCause, Integer, Meter, Outcome, Quantity, Rational, UnitId, Value,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use fsl_foundation::Setting;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, V2ReadLimits};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use super::text_tests::{CopyAdmission, LIMITS};
use super::Values;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use crate::simulation::EncodingRefusal;
use crate::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;

pub(super) fn with_native_routes(use_value: impl FnMut(&str, Value)) {
    with_named_native_routes(&["wide", "small", "zero", "ratio", "authored"], use_value);
}

pub(super) fn with_native_text_routes(use_value: impl FnMut(&str, Value)) {
    with_named_native_routes(&["spelling"], use_value);
}

fn with_named_native_routes(names: &[&str], mut use_value: impl FnMut(&str, Value)) {
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function wide using v(): Integer pure { 18446744073709551616 * 18446744073709551616 }
function small using v(): Integer pure { 7 }
function zero using v(): Integer pure { 0 }
function ratio using v(): Rational[0, 20; 1, 10] pure { rational(7, 3) }
function authored using v(): Decimal[0, 10000; 0, 2; exact] pure { decimal(1200, 2) }
function spelling using v(): Text[0, 8; unicode-scalars] pure { Text("\u0061") }
"#;
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "domain-copy-work"),
        "domain-copy-work.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("authored native source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("actual source forms");
    let source = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "domain-copy-work".to_owned(),
            unit,
            SelectedModels::default(),
            Vec::new(),
        )
        .expect("native declarations")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("original scalar functions check"),
    );
    let read = fsl_package::read_evaluation_package(
        &source,
        fsl_semantics::library::LibraryName::new("domain-copy-work").expect("native library"),
        &fsl_semantics::model::intake::ModelPackageInput::default(),
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("actual checked emission strictly reads");
    let identities = read
        .emission()
        .identity_rows(
            read.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("original joined native identities");
    let equality = read
        .emission()
        .equality_witness(
            read.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("original equality supply");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("strict admitted Bare supply");
    let objects = ObjectEnvironment::default();
    for &name in names {
        let name = QualifiedName::unqualified(name).expect("actual function name");
        let original = source
            .call(&name, Vec::new(), &objects, &mut Meter::new(LIMITS))
            .expect("actual checked source call");
        let supplied = bare
            .call(&name, Vec::new(), &objects, &mut Meter::new(LIMITS))
            .expect("actual strict Bare call");
        for (route, evaluation) in [("source", original), ("bare", supplied)] {
            let FamilyOutcome::Evaluated(Outcome::Completed(value)) = evaluation.outcome else {
                panic!("original scalar producer must complete on {route}")
            };
            use_value(route, value);
        }
    }
}

fn copy(
    input: &Value,
    retained: u64,
    work: u64,
    cancelled: bool,
    cancel_after_failure: bool,
) -> (
    Result<Value, ModelKeyExpansionError>,
    DiagnosticUsage,
    Option<BudgetStop>,
) {
    let request = Cancel::new();
    let _polls = request.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        filament_exact::ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &request,
    );
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let mut admission = CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: None,
        cancel_at_permission: false,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical: false,
    };
    let result = owner.with_invocation_meter(|meter| {
        let mut values = Values {
            meter,
            budget: &mut admission,
            record: &|_| panic!("copy invokes no scalar evaluator"),
            stopped: None,
        };
        let copied = values.copied_value(input);
        if cancel_after_failure && copied.is_none() {
            owner.cancel(CancelCause::Requested);
            assert!(values.copied_value(input).is_none());
        }
        values.required(copied)
    });
    assert_eq!(request.charges(), 0, "verdict token stays untouched");
    assert_eq!(request.tripped(), None);
    (result, owner.usage(), admission.stopped)
}

fn integer_work(value: &Integer) -> u64 {
    let limbs = value.copy_footprint().limbs;
    // The unchanged original footprint inspection plus actual native copy
    // bound: public owned heap length or at most four inline u32 limbs.
    // The separate final term is the shared logical magnitude-scan work.
    1 + u64::try_from(if limbs == 0 { 4 } else { limbs }).expect("native copy length")
        + u64::try_from(limbs.max(1)).expect("actual logical magnitude scan")
}

fn expected(input: &Value) -> (u64, u64) {
    let integer_bytes = |value: &Integer| value.magnitude_bits().div_ceil(64) * 8;
    match input {
        Value::Integer(value) => (integer_bytes(value), 1 + integer_work(value)),
        Value::Rational(value) => (
            integer_bytes(value.numerator()) + integer_bytes(value.denominator()),
            2 + integer_work(value.numerator()) + integer_work(value.denominator()),
        ),
        Value::Decimal(value) => (
            integer_bytes(value.representation().coefficient())
                + integer_bytes(value.normalized().coefficient()),
            2 + integer_work(value.representation().coefficient())
                + integer_work(value.normalized().coefficient()),
        ),
        Value::Quantity(value) => {
            assert!(matches!(value.unit(), UnitId::Compound(terms) if terms.is_empty()));
            (
                integer_bytes(value.magnitude().numerator())
                    + integer_bytes(value.magnitude().denominator()),
                4 + integer_work(value.magnitude().numerator())
                    + integer_work(value.magnitude().denominator()),
            )
        }
        Value::Text(value) => {
            let bytes = super::text_tests::owned_text_bytes(value);
            (bytes, 3 + bytes)
        }
        _ => panic!("closed original scalar fixtures"),
    }
}

fn assert_original(input: &Value, copied: &Value) {
    match (input, copied) {
        (Value::Integer(left), Value::Integer(right)) => {
            assert_eq!(left, right);
            assert_eq!(left.copy_footprint(), right.copy_footprint());
        }
        (Value::Rational(left), Value::Rational(right)) => {
            assert_eq!(left.numerator(), right.numerator());
            assert_eq!(left.denominator(), right.denominator());
        }
        (Value::Decimal(left), Value::Decimal(right)) => {
            assert_eq!(left.representation(), right.representation());
            assert_eq!(left.normalized(), right.normalized());
        }
        (Value::Quantity(left), Value::Quantity(right)) => {
            assert_eq!(left.unit(), right.unit());
            assert_eq!(left.magnitude().numerator(), right.magnitude().numerator());
            assert_eq!(
                left.magnitude().denominator(),
                right.magnitude().denominator()
            );
        }
        (Value::Text(left), Value::Text(right)) => {
            assert_eq!(left.text_type(), right.text_type());
            assert_eq!(left.payload(), right.payload());
            assert_eq!(left.retained_storage(), right.retained_storage());
            assert_ne!(
                left.payload().as_str().as_ptr(),
                right.payload().as_str().as_ptr()
            );
        }
        _ => panic!("native copy must preserve its original kind"),
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn source_and_strict_bare_scalar_copy_keep_original_parts_and_exact_stage_costs() {
    with_native_routes(|route, input| assert_original_scalar_copy(route, &input));
}

#[trace("FR-226-AC-13")]
pub(super) fn assert_original_scalar_copy(route: &str, input: &Value) {
    let (bytes, work) = expected(input);
    let (copied, actual, stopped) = copy(input, bytes, work, false, false);
    assert!(stopped.is_none(), "{route}: {stopped:?}");
    assert_eq!(
        actual.retained_bytes, bytes,
        "no second root/header or copied LEN"
    );
    assert_eq!(
        actual.work_units, work,
        "{route}: original scalar copy work"
    );
    assert_original(input, &copied.expect("exact actual stage grants fit"));
    if let Value::Decimal(decimal) = input {
        assert_eq!(
            decimal.representation().coefficient(),
            &Integer::from(1200_i64)
        );
        assert_eq!(decimal.representation().scale(), 2);
        assert_eq!(decimal.normalized().coefficient(), &Integer::from(12_i64));
        assert_eq!(decimal.normalized().scale(), 0);
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn original_scalar_copy_zero_exact_bounds_and_late_cancel_preserve_first_denial() {
    with_native_routes(|_, input| assert_original_scalar_copy_bounds(&input));
}

#[trace("FR-226-AC-13")]
pub(super) fn assert_original_scalar_copy_bounds(input: &Value) {
    let (bytes, work) = expected(input);
    for bound in [0, work - 1, work, work + 1] {
        let (result, actual, stop) = copy(input, bytes, bound, false, true);
        if bound >= work {
            assert!(stop.is_none());
            assert_eq!(actual.work_units, work);
            assert_original(input, &result.expect("exact work fits"));
        } else {
            assert!(matches!(
                result,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
            ));
            assert!(matches!(stop, Some(BudgetStop::Accounting(original))
                if original.limit_kind == filament_exact::LimitKind::WorkUnits && original.limit == bound));
            assert!(actual.work_units <= bound);
        }
    }
    let bounds = if bytes == 0 {
        vec![0, 1]
    } else {
        vec![0, bytes - 1, bytes, bytes + 1]
    };
    for bound in bounds {
        let (result, actual, stop) = copy(input, bound, work, false, true);
        if bound >= bytes {
            assert!(stop.is_none());
            assert_eq!(actual.retained_bytes, bytes);
            assert_original(input, &result.expect("exact existing owned fields fit"));
        } else {
            assert!(matches!(
                result,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
            ));
            assert!(
                matches!(stop, Some(BudgetStop::Limit(original)) if original.setting() == Setting::AnalysisRetainedBytes)
            );
            assert!(actual.retained_bytes <= bound);
        }
    }
    let (result, usage, stop) = copy(input, bytes, work, true, false);
    assert!(matches!(
        result,
        Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
    ));
    assert!(matches!(
        stop,
        Some(BudgetStop::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(usage.retained_bytes, 0);
    assert_eq!(usage.work_units, 0);
}

#[trace("FR-226-AC-13")]
#[test]
fn native_quantity_and_reserved_text_copy_keep_the_same_raw_stage_ownership() {
    let quantity = Value::Quantity(Quantity::new(
        Rational::new(Integer::from(7_i64), Integer::from(3_i64)).expect("native rational"),
        UnitId::compound(Vec::new()),
    ));
    let mut originals = vec![quantity];
    for profile in [
        filament_exact::TextProfile::UnicodeScalars,
        filament_exact::TextProfile::Nfc,
    ] {
        for reserved in [false, true] {
            originals.push(Value::Text(super::text_tests::native_text(
                profile, reserved,
            )));
        }
    }
    for input in originals {
        let (bytes, work) = expected(&input);
        let (actual, usage, stop) = copy(&input, bytes, work, false, false);
        assert!(stop.is_none());
        assert_eq!((usage.retained_bytes, usage.work_units), (bytes, work));
        assert_original(&input, &actual.expect("same native copy"));
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn original_heap_integer_copy_keeps_real_allocation_request_before_late_cancel() {
    let mut reached = 0;
    with_native_routes(|_, input| {
        let Value::Integer(integer) = &input else {
            return;
        };
        let requested = integer.copy_footprint().bytes;
        if requested == 0 {
            return;
        }
        reached += 1;
        assert_eq!(integer.magnitude_bits(), 129, "actual wide native producer");
        assert_eq!(requested, 20, "original native u32 copy allocation");
        let (bytes, work) = expected(&input);
        assert_eq!(bytes, 24, "logical64-bit ownership, no physical20 debit");
        let owner = DiagnosticBudget::new(
            bytes,
            filament_exact::ScalarLimits {
                work_units: work,
                ..LIMITS
            },
            &Cancel::new(),
        );
        let mut admission = CopyAdmission {
            owner: &owner,
            stopped: None,
            arm_after_permission: Some(requested),
            cancel_at_permission: false,
            physical_requests: 0,
            physical_bytes: 0,
            fail_physical: false,
        };
        let (result, failed) = owner.with_invocation_meter(|meter| {
            let mut values = Values {
                meter,
                budget: &mut admission,
                record: &|_| panic!("native copy invokes no scalar evaluator"),
                stopped: None,
            };
            let output = values.copied_value(&input);
            // Disarm before meter teardown or any later diagnostic call.
            let failed =
                fsv_failing_allocator::disarm().expect("the original SDK allocator failed");
            owner.cancel(CancelCause::Requested);
            (values.required(output), failed)
        });
        assert!(
            admission.stopped.is_none(),
            "physical failure is not owner denial"
        );
        assert!(
            admission.arm_after_permission.is_none(),
            "actual last physical permission was reached"
        );
        assert_eq!(failed, requested);
        assert!(
            matches!(result, Err(ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation {requested: original}))) if original == requested)
        );
        assert_eq!(owner.usage().retained_bytes, bytes);
        assert_eq!(owner.usage().work_units, work);
    });
    assert_eq!(
        reached, 2,
        "both actual source and strict Bare heap copies execute"
    );
}

#[trace("FR-226-AC-13")]
#[test]
fn native_integer_copy_distinguishes_logical_magnitude_from_physical_limb_bytes() {
    let mut reached = 0;
    with_native_routes(|route, input| {
        let Value::Integer(integer) = &input else {
            return;
        };
        let (logical, physical) = match integer.magnitude_bits() {
            1 => (8, 0),
            3 => (8, 0),
            129 => (24, 20),
            _ => panic!("closed real native integer fixtures"),
        };
        reached += 1;
        assert_eq!(
            integer.copy_footprint().bytes,
            physical,
            "{route}: actual original native owned u32 copy"
        );
        let (bytes, work) = expected(&input);
        assert_eq!(
            bytes, logical,
            "{route}: actual stored64-bit logical magnitude"
        );
        let (result, usage, stop) = copy(&input, bytes, work, false, false);
        assert!(stop.is_none());
        assert_eq!(
            usage.retained_bytes, logical,
            "physical capacity is not another retained LEN charge"
        );
        assert_eq!(usage.work_units, work);
        assert_original(&input, &result.expect("native original exact copy"));
    });
    assert_eq!(
        reached, 6,
        "zero/inline/heap through BOTH actual source and strict Bare"
    );
}

#[trace("FR-226-AC-13")]
#[test]
fn actual_final_integer_permission_keeps_prior_logical_and_work_prefix() {
    let mut heap = 0;
    let mut inline = 0;
    with_native_routes(|_, input| {
        let Value::Integer(integer) = &input else {
            return;
        };
        let requested = integer.copy_footprint().bytes;
        let (bytes, work) = expected(&input);
        let owner = DiagnosticBudget::new(
            bytes,
            filament_exact::ScalarLimits {
                work_units: work,
                ..LIMITS
            },
            &Cancel::new(),
        );
        let mut admission = CopyAdmission {
            owner: &owner,
            stopped: None,
            arm_after_permission: None,
            cancel_at_permission: true,
            physical_requests: 0,
            physical_bytes: 0,
            fail_physical: false,
        };
        let result = owner.with_invocation_meter(|meter| {
            let mut values = Values {
                meter,
                budget: &mut admission,
                record: &|_| panic!("copy invokes no scalar evaluator"),
                stopped: None,
            };
            let copied = values.copied_value(&input);
            values.required(copied)
        });
        assert_eq!(owner.usage().retained_bytes, bytes);
        assert_eq!(owner.usage().work_units, work);
        if requested == 0 {
            inline += 1;
            assert!(
                admission.cancel_at_permission,
                "native inline copy has no physical reservation edge"
            );
            assert!(admission.stopped.is_none());
            assert_original(
                &input,
                &result.expect("no invented zero-capacity request/poll"),
            );
        } else {
            heap += 1;
            assert!(
                !admission.cancel_at_permission,
                "real final physical edge reached after all earlier grants"
            );
            assert!(matches!(
                admission.stopped,
                Some(BudgetStop::Cancelled(CancelCause::Requested))
            ));
            assert!(matches!(
                result,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
            ));
            assert_eq!(
                bytes, 24,
                "logical ownership remains24; denied physical20 is not consumption"
            );
        }
    });
    assert_eq!(
        (heap, inline),
        (2, 4),
        "real source/Bare heap and inline routes execute"
    );
}
