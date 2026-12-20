// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-090: public owned observations over real checked source functions.

use filament_eval::FamilyOutcome;
use filament_exact::{
    CancelCause, IeeeValue, Integer, LimitKind, Outcome, Stop, Value, ValueLimits,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_eval::value::{
    ApplicationObservation, ApplicationObservationOptions, CheckedPackageEvaluation,
};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::{admit_ieee_profile, DefinitionRole};
use ix_trace_rs::trace;

use crate::support::{kernel, route};

fn options() -> ApplicationObservationOptions {
    ApplicationObservationOptions {
        function_case_limit: u64::MAX,
    }
}

fn package(source: &str) -> CheckedPackage {
    package_with(source, |_| Default::default())
}

fn package_with(
    source: &str,
    models: impl FnOnce(&fsl_forms::ParsedUnit) -> fsl_semantics::model::intake::SelectedModels,
) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{source}");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "observation.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default().with_work_units(1 << 40),
    )
    .expect("source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("source forms");
    let selected = models(&unit);
    let mut declarations = kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        selected,
        Vec::new(),
    )
    .expect("source assembles");
    declarations.ieee_profile = Some(
        admit_ieee_profile(&[DefinitionRole::IeeeProfile.reference()], &[]).expect("IEEE profile"),
    );
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default()
                    .with_nodes(1 << 30)
                    .with_input_bytes(1 << 30),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("source checks"),
    )
}

fn name(text: &str) -> QualifiedName {
    QualifiedName::unqualified(text, &kernel::bounds(), &kernel::storage()).expect("function name")
}

fn observe(
    package: &CheckedPackage,
    function: &str,
    args: Vec<Value>,
    bounds: &filament_exact::Bounds,
    options: ApplicationObservationOptions,
) -> ApplicationObservation {
    package.call_observing_applications(
        &name(function),
        args,
        &ObjectEnvironment::default(),
        &mut route::root(bounds),
        options,
    )
}

fn int(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

fn sum_package() -> CheckedPackage {
    package("function f using v(a: Integer, b: Integer): Integer pure { a + b }")
}

#[trace("TC-1338", "FR-090-AC-23")]
#[test]
fn completed_call_preserves_actual_outcome_and_losses() {
    let package = sum_package();
    let report = observe(
        &package,
        "f",
        vec![int(3), int(5)],
        &route::bounds(),
        options(),
    );
    assert!(
        matches!(report.outcome(), Some(FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))) if value == &Integer::from(8_i64))
    );
    let actual = report.evaluation.as_ref().expect("evaluation");
    assert!(std::ptr::eq(
        report.outcome().expect("outcome"),
        &actual.outcome
    ));
    assert_eq!(report.losses(), Some(actual.losses.as_slice()));
    assert!(actual.stop.is_none(), "a completed call has no stop record");
    assert_eq!(report.observed.len(), 1);
    assert!(
        matches!(report.into_evaluation().expect("owned result").outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) if value == Integer::from(8_i64))
    );
}

/// A stopped call keeps the kernel's stop as its outcome, with the stop
/// record of where it stopped, and reports no completed application. A
/// handle cancelled before the call ends it at argument admission, before
/// any dispatch, with the cancel's own cause.
#[trace("TC-1338", "FR-090-AC-23")]
#[test]
fn a_stopped_call_keeps_its_stop_and_record() {
    let package = sum_package();
    let cancelled = observe(
        &package,
        "f",
        vec![int(3), int(5)],
        &route::cancelled(CancelCause::Requested),
        options(),
    );
    assert!(
        matches!(
            cancelled.evaluation,
            Err(filament_eval::CallFailure::Cancelled(
                CancelCause::Requested
            ))
        ),
        "{:?}",
        cancelled.evaluation
    );
    assert!(cancelled.observed.is_empty());

    // `3 + 5` needs four magnitude bits; both operands fit in three.
    let report = observe(
        &package,
        "f",
        vec![int(3), int(5)],
        &route::bounds_of(ValueLimits {
            integer_bits: 3,
            ..route::LIMITS
        }),
        options(),
    );
    assert!(
        matches!(
            report.outcome(),
            Some(FamilyOutcome::Evaluated(Outcome::Stopped(
                Stop::ValueLimit {
                    limit: LimitKind::IntegerBits,
                    bound: 3,
                    ..
                }
            )))
        ),
        "{:?}",
        report.evaluation
    );
    let evaluation = report.evaluation.as_ref().expect("stopped evaluation");
    assert!(evaluation.stop.is_some(), "a stop carries its stop record");
    assert!(
        report.observed.is_empty(),
        "a stopped operation is not a completed application"
    );
}

#[trace("TC-1338", "FR-090-AC-23")]
#[test]
fn opaque_ieee_conversion_retains_losses_and_typed_refusal() {
    let arguments = || vec![Value::Float(IeeeValue::binary64(0x47ef_ffff_f000_0000))];
    for mode in ["toward-zero", "exact"] {
        let package = package(&format!("function f using v(a: Float64[nearest-even]): Float32[{mode}] pure {{ convert<Float32[{mode}]>(a) }}"));
        let report = observe(&package, "f", arguments(), &route::bounds(), options());
        if mode == "exact" {
            assert!(
                matches!(
                    report.outcome(),
                    Some(FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                        _
                    ))))
                ),
                "{:?}",
                report.evaluation
            );
        } else {
            assert!(matches!(
                report.outcome(),
                Some(FamilyOutcome::Evaluated(Outcome::Completed(_)))
            ));
            assert!(!report.losses().expect("actual losses").is_empty());
        }
        let ordinary = package
            .call(
                &name("f"),
                arguments(),
                &ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .expect("ordinary evaluation");
        assert_eq!(
            crate::support::family_text(report.outcome().expect("actual outcome")),
            crate::support::family_text(&ordinary.outcome)
        );
        assert_eq!(report.losses(), Some(ordinary.losses.as_slice()));
    }
}

/// The function-case limit counts every evaluated body, the root call
/// included; reaching it stops the call, and the completed applications
/// are the values in execution order.
#[trace("TC-1338", "FR-090-AC-23")]
#[test]
fn nested_calls_preserve_completed_values_and_the_function_case_limit() {
    let package = package("function double using v(x: Integer): Integer pure { x + x }\nfunction f using v(x: Integer): Integer pure { 100 + double(x) }");
    for function_case_limit in [0, 1, 2] {
        let report = observe(
            &package,
            "f",
            vec![int(3)],
            &route::bounds(),
            ApplicationObservationOptions {
                function_case_limit,
            },
        );
        assert!(!report.unavailable_imported_call);
        assert_eq!(report.function_case_limit_reached, function_case_limit < 2);
        assert_eq!(report.function_evaluations, function_case_limit);
        if function_case_limit == 2 {
            assert!(
                matches!(report.outcome(), Some(FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))) if value == &Integer::from(106_i64))
            );
            assert_eq!(
                report
                    .observed
                    .iter()
                    .map(|(_, value)| match value {
                        Value::Integer(value) => kernel::integer_text(value),
                        other => panic!("integer result: {other:?}"),
                    })
                    .collect::<Vec<_>>(),
                ["6", "6", "106"]
            );
        } else {
            assert!(
                matches!(
                    report.outcome(),
                    Some(FamilyOutcome::Evaluated(Outcome::Stopped(
                        Stop::ValueLimit { .. }
                    )))
                ),
                "{:?}",
                report.evaluation
            );
            assert!(report.observed.is_empty());
        }
    }
}

/// A stop inside a nested body is located at the authored operation that
/// stopped, not at the call site, and leaves no completed application of
/// the halted operation.
#[trace("TC-1338", "FR-090-AC-23")]
#[test]
fn a_nested_stop_is_located_at_the_authored_operation() {
    // `double`'s addition is its body root; it is the only operation whose
    // result, 6, needs three integer bits.
    let package = package("function double using v(x: Integer): Integer pure { x + x }\nfunction f using v(x: Integer): Integer pure { x + double(x) }");
    let double_add = Location::root(Origin::Body {
        function: "double".to_owned(),
        index: 0,
    });
    let completed = observe(&package, "f", vec![int(3)], &route::bounds(), options());
    assert!(
        matches!(completed.outcome(), Some(FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))) if value == &Integer::from(9_i64))
    );
    assert!(completed
        .observed
        .iter()
        .any(|(location, _)| location == &double_add));

    let narrow = route::bounds_of(ValueLimits {
        integer_bits: 2,
        ..route::LIMITS
    });
    let report = observe(&package, "f", vec![int(3)], &narrow, options());
    let evaluation = report.evaluation.as_ref().expect("stopped evaluation");
    assert!(
        matches!(
            &evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                ..
            }))
        ),
        "{evaluation:?}"
    );
    assert_eq!(evaluation.location.as_ref(), Some(&double_add));
    assert!(
        report
            .observed
            .iter()
            .all(|(location, _)| location != &double_add),
        "the halted addition produces no completed-application evidence"
    );
}

#[trace("TC-1338", "FR-090-AC-23")]
#[test]
fn family_refusal_is_owned_without_projecting_its_cause() {
    use crate::tc235_k2 as k2;
    use filament_checked::key::DeclarationKey;
    use filament_eval::FamilyResult;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::meaning;
    use serde_json::json;

    let document = k2::domain_document(
        vec![k2::declaration(
            "Obj",
            "thing",
            json!({
                "identityFields": [k2::id("Obj/n")],
                "fields": [k2::field("Obj", "n", "ix://filament/native/Integer")],
            }),
        )],
        vec![k2::construct("thing", meaning::OBJECT_TYPE)],
    );
    let bytes = serde_json::to_vec(&document).expect("model document");
    let packages =
        fsl_model_intake::package_input([bytes.as_slice()], &kernel::bounds(), &kernel::storage())
            .expect("model input");
    let mut reference = None;
    let package = package_with(
        "profile m = \"filament.model.complete/v1\";\nmodel M = \"test/orders\";\nfunction f using m(a: M::Obj): Integer pure { deref(a).n }",
        |unit| {
            let selected = kernel::admit_unit(
                &unit.selections().models,
                &packages,
                ModelNormalizationLimits::default(),
            )
            .expect("model selection");
            let view = &selected[0].view;
            let object_type = view
                .type_identities()
                .get(&DeclarationKey {
                    package: k2::PACKAGE.to_owned(),
                    node: k2::id("Obj"),
                })
                .expect("selected object type")
                .clone();
            reference = Some(kernel::object_reference(
                view.object_universe()
                    .identity(&kernel::bounds(), &kernel::storage())
                    .expect("universe identity"),
                object_type,
                kernel::object_id("missing").expect("object id"),
            ));
            selected
        },
    );
    let objects = ObjectEnvironment::default().with_unresolved_references();
    let report = package.call_observing_applications(
        &name("f"),
        vec![Value::Reference(
            reference.expect("reference to the selected model"),
        )],
        &objects,
        &mut route::root(&route::bounds()),
        options(),
    );
    let Some(FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause))) = report.outcome()
    else {
        panic!("family refusal: {:?}", report.evaluation);
    };
    assert_eq!(
        cause.catalog_code(),
        filament_semantic_value::catalog::CatalogCode::new(
            "unknown_required_feature",
            "unsupported-feature"
        )
    );
    assert_eq!(
        cause
            .catalog_fields()
            .expect("typed refusal fields")
            .get("construct")
            .map(String::as_str),
        Some("dereference")
    );
    assert!(report.observed.is_empty());
    assert!(matches!(
        report.into_evaluation().expect("actual result").outcome,
        FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))
    ));
}
