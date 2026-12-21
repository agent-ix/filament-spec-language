// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2169: an expected bounded integer option types and evaluates `Some(3)`.

use filament_eval::FamilyOutcome;
use filament_exact::{Integer, Outcome, Value, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::kernel::{self, bounds, storage};
use crate::support::route;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function f using v(): Option<Int[0, 9]> pure { Some(3) }\n";

fn package() -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "option-values"),
        "option-values.native",
        SOURCE.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let checked = kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the declarations assemble")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("Some(3) is checked against the expected option payload");
    CheckedPackage::link(checked)
}

#[trace("TC-1823", "FR-680-AC-4", "FSpec-FR-143-AC-21")]
#[test]
fn some_literal_evaluates_to_a_present_bounded_option() {
    let package = package();
    let name = QualifiedName::unqualified("f", &bounds(), &storage()).expect("a function name");
    let evaluation =
        route::with_ctx(|ctx| package.call(&name, Vec::new(), &ObjectEnvironment::default(), ctx))
            .expect("the call is admitted");
    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Option(option))) = evaluation.outcome
    else {
        panic!(
            "Some(3) evaluates to a completed option: {:?}",
            evaluation.outcome
        );
    };
    let expected_payload = ValueType::Int(kernel::built(kernel::interval(
        Integer::from(0_i64),
        Integer::from(9_i64),
    )));
    assert_eq!(option.payload_type(), &expected_payload);
    assert!(matches!(
        option.payload(),
        Some(Value::Integer(value)) if value == &Integer::from(3_i64)
    ));
}
