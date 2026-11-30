// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker owns admission of authored enum type names against its package scope.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_forms::{BuiltinType, Expression, FunctionDeclaration, TypeForm};
use fsl_foundation::{Code, Span};
use fsl_semantics::check::{fixture_source, CheckCause, PackageDeclarations};
use ix_trace_rs::trace;

#[test]
#[trace("TC-481", "FR-091-AC-28")]
fn an_absent_enum_type_name_is_a_typed_missing_name() {
    let span = Span { start: 0, end: 0 };
    let function = FunctionDeclaration::new(
        "reads_status",
        vec![("status".to_owned(), TypeForm::name("AbsentStatus", span))],
        TypeForm::builtin(BuiltinType::Boolean, span),
        None,
        Expression::boolean(true),
    );
    let declarations = {
        let mut package_declarations = PackageDeclarations::new(
            fixture_source(),
            crate::TEST_PACKAGE_NAME,
            IdentityLimits::default(),
        );
        package_declarations.functions = vec![function];
        package_declarations
    };

    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("an undeclared enum type name must be refused");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert!(matches!(
        refusals[0].cause.as_ref(),
        CheckCause::MissingName(name) if name == "AbsentStatus"
    ));
    assert_eq!(refusals[0].cause.code(), Code::MissingDeclaration);
}
