// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal finite-body controls using the real checked native declaration.

use crate::exec_fixture::Root;
use crate::spine::{self, ParseRequest, SpineLimits};
use crate::{DependencyInput, SourceIdentity};
use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{
    Cancel, CancelCause, Integer, Outcome, Value,
};
use fsl_semantics::model::{intake::ModelPackageInput, object_environment::ObjectEnvironment};
use ix_trace_rs::trace;

fn checked(functions: &str, body: &str) -> spine::CheckedUnit {
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
         record Obs {{ inp: Int[0,3]; res: Int[0,3]; }}\n{functions}\n\
         hyper Det using ep over t in Obs bounded 3 forall trace a {{ {body} }}\n"
    );
    let source = SourceIdentity::new("test", "independent-finite-body");
    let cancel = Cancel::new();
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "finite-body.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("native finite-body source parses")
    .into_value();
    let packages = ModelPackageInput::new();
    let models = spine::select(&parsed, &packages, limits.model, &cancel)
        .expect("the record domain needs no model system")
        .into_value();
    fsl_replay_spine::spine::source_fixture::fixture_check(
        (&parsed).into(),
        crate::spine::UnitCheckOptions::new(
            "finite-body".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            &cancel,
        ),
    )
    .expect("native function and finite clause check")
    .into_value()
}

fn arguments(value: i64) -> Vec<Value> {
    vec![
        Value::Integer(Integer::from(value)),
        Value::Integer(Integer::zero()),
    ]
}

fn boolean(result: Result<filament_eval::Evaluation, CallFailure>, expected: bool) {
    assert!(
        matches!(result.expect("checked body returns a native outcome").outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) if value==expected)
    );
}

#[trace("FR-898-AC-6", "FR-403-AC-12")]
#[test]
fn finite_body_calls_the_actual_checked_helper() {
    let checked = checked(
        "function helper using v(x: Int[0,3]): Boolean pure { false }",
        "helper(a.inp)",
    );
    let package = checked.package();
    let expression = package
        .checker_record()
        .finite_hyper_expression("Det")
        .expect("actual checked body");
    let original_limits = expression.effective_limits();
    let root = Root::new();
    boolean(
        super::evaluate(
            package,
            &expression,
            arguments(3),
            &ObjectEnvironment::default(),
            &root.exec(),
        ),
        false,
    );
    assert_eq!(expression.effective_limits(), original_limits);
}

#[trace("FR-898-AC-6")]
#[test]
fn finite_body_recursion_evaluates_each_position_on_the_one_context() {
    let checked=checked(
        "function down using v(n: Int[0,3]): Boolean pure decreases(n) { if n = 0 then false else down(n - 1) }",
        "down(a.inp)",
    );
    let package = checked.package();
    let expression = package
        .checker_record()
        .finite_hyper_expression("Det")
        .expect("actual recursive body");
    let objects = ObjectEnvironment::default();
    let root = Root::new();
    let exec = root.exec();
    for _ in 0..2 {
        boolean(
            super::evaluate(package, &expression, arguments(3), &objects, &exec),
            false,
        );
    }
}

#[trace("FR-898-AC-6")]
#[test]
fn finite_body_cancellation_keeps_the_original_cause() {
    let checked = checked("", "false");
    let package = checked.package();
    let expression = package
        .checker_record()
        .finite_hyper_expression("Det")
        .expect("actual literal body");
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let root = Root::with_cancel(&cancel);
    let result = super::evaluate(
        package,
        &expression,
        arguments(0),
        &ObjectEnvironment::default(),
        &root.exec(),
    );
    assert!(matches!(
        result,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));
}

#[trace("FR-049-AC-1")]
#[test]
fn finite_body_foreign_graph_refuses_before_any_evaluation() {
    let first = checked("", "false");
    let second = checked("", "false");
    let expression = first
        .package()
        .checker_record()
        .finite_hyper_expression("Det")
        .expect("actual literal body");
    let root = Root::new();
    let result = super::evaluate(
        second.package(),
        &expression,
        arguments(0),
        &ObjectEnvironment::default(),
        &root.exec(),
    );
    assert!(matches!(result, Err(CallFailure::Admission(payload))
        if matches!(payload.as_ref(),filament_eval::CallAdmissionFailure::Refused(record)
            if record.record.catalog == filament_semantic_value::catalog::CatalogCode::new("invalid_runtime_input","foreign-checked-expression"))));
}
