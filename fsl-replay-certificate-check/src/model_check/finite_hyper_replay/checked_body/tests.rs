// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal finite-body controls using the real checked native declaration.

use crate::exec_fixture::Root;
use crate::spine::{self, ParseRequest, SpineLimits};
use crate::{DependencyInput, SourceIdentity};
use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{Cancel, CancelCause, LimitKind, Needed, Outcome, Stop, Value, ValueLimits};
use fsl_replay_base::test_support::prelude::*;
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
    let root = Root::new();
    let context = root.ctx();
    let packages = ModelPackageInput::new();
    let models = spine::select(
        &parsed,
        &packages,
        limits.model,
        context.bounds(),
        context.builder(),
    )
    .expect("the record domain needs no model system")
    .into_value();
    fsl_replay_spine::spine::source_fixture::fixture_check(
        (&parsed).into(),
        crate::spine::UnitCheckOptions::new(
            "finite-body".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            context.bounds(),
            context.builder(),
        ),
    )
    .expect("native function and finite clause check")
    .into_value()
}

fn arguments(value: i64) -> Vec<Value> {
    vec![
        Value::Integer(fixture_integer_value(i128::from(value))),
        Value::Integer(fixture_integer_value(0)),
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
    let root = Root::new();
    let mut context = root.ctx();
    let expression = package
        .checker_record()
        .finite_hyper_expression("Det", context.bounds(), context.builder())
        .expect("expression lookup is bounded")
        .expect("actual checked body");
    let original_limits = expression.effective_limits();
    boolean(
        super::evaluate(
            package,
            &expression,
            arguments(3),
            &ObjectEnvironment::default(),
            context.exec_mut(),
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
    let root = Root::new();
    let mut context = root.ctx();
    let expression = package
        .checker_record()
        .finite_hyper_expression("Det", context.bounds(), context.builder())
        .expect("expression lookup is bounded")
        .expect("actual recursive body");
    let objects = ObjectEnvironment::default();
    for _ in 0..2 {
        boolean(
            super::evaluate(
                package,
                &expression,
                arguments(3),
                &objects,
                context.exec_mut(),
            ),
            false,
        );
    }
}

#[trace("FR-898-AC-6")]
#[test]
fn finite_body_cancellation_keeps_the_original_cause() {
    let checked = checked("", "false");
    let package = checked.package();
    let cancel = Cancel::new();
    let root = Root::with_cancel(&cancel);
    let mut context = root.ctx();
    let expression = package
        .checker_record()
        .finite_hyper_expression("Det", context.bounds(), context.builder())
        .expect("expression lookup is bounded")
        .expect("actual literal body");
    // The lookup polls, so the handle trips only once the body is in hand.
    cancel.cancel(CancelCause::Requested);
    let result = super::evaluate(
        package,
        &expression,
        arguments(0),
        &ObjectEnvironment::default(),
        context.exec_mut(),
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
    let root = Root::new();
    let mut context = root.ctx();
    let expression = first
        .package()
        .checker_record()
        .finite_hyper_expression("Det", context.bounds(), context.builder())
        .expect("expression lookup is bounded")
        .expect("actual literal body");
    let result = super::evaluate(
        second.package(),
        &expression,
        arguments(0),
        &ObjectEnvironment::default(),
        context.exec_mut(),
    );
    assert!(matches!(result, Err(CallFailure::Admission(payload))
        if matches!(payload.as_ref(),filament_eval::CallAdmissionFailure::Refused(record)
            if record.record.catalog == filament_semantic_value::catalog::CatalogCode::new("invalid_runtime_input","foreign-checked-expression"))));
}

#[trace("FR-093-AC-78")]
#[test]
fn finite_body_bytes_concat_propagates_the_original_result_bound_stop() {
    let checked = checked("", "length(concat(Bytes(\"00\"), Bytes(\"ff\"))) = 2");
    let package = checked.package();
    let full_root = Root::new();
    let mut full_context = full_root.ctx();
    let full_expression = package
        .checker_record()
        .finite_hyper_expression("Det", full_context.bounds(), full_context.builder())
        .expect("expression lookup is bounded")
        .expect("actual checked body");
    boolean(
        super::evaluate(
            package,
            &full_expression,
            arguments(0),
            &ObjectEnvironment::default(),
            full_context.exec_mut(),
        ),
        true,
    );

    let cancel = Cancel::new();
    let root = Root::with_limits(
        ValueLimits {
            text_input_bytes: 1,
            ..crate::exec_fixture::LIMITS
        },
        &cancel,
    );
    let mut context = root.ctx();
    let expression = package
        .checker_record()
        .finite_hyper_expression("Det", context.bounds(), context.builder())
        .expect("expression lookup is bounded")
        .expect("actual checked body");
    let result = super::evaluate(
        package,
        &expression,
        arguments(0),
        &ObjectEnvironment::default(),
        context.exec_mut(),
    );
    assert!(matches!(
        result,
        Err(CallFailure::Storage {
            stop: Stop::ValueLimit {
                limit: LimitKind::TextInputBytes,
                bound: 1,
                needed: Needed::Exact(2),
            },
            ..
        })
    ));
}
