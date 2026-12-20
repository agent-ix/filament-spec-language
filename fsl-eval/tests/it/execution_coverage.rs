// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-560: checked function constructs are tested against typed backend coverage.

use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::execution::coverage::{entry_within_coverage, first_outside};
use fsl_eval::execution::{
    BackendCoverage, CoverageOperation, CoverageOperator, CoverageValueType, EntrySelection,
};
use fsl_forms::build_unit;
use fsl_foundation::QualifiedName;
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::intake::SelectedModels;
use ix_trace_rs::trace;
use std::collections::BTreeSet;

fn package() -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = SourceIdentity::new("fsl-eval", "coverage.native");
    let bytes = b"language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function inc using v(x: Int[0, 9]): Int[0, 10] pure { let y = x in y + 1 }\n\
        function calls_inc using v(x: Int[0, 9]): Int[0, 10] pure { inc(x) }\n";
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        source,
        "coverage.native",
        bytes,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("forms build");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "coverage".to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("declarations assemble");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("package checks"),
    )
}

fn coverage(with_let: bool) -> BackendCoverage {
    let expression_forms = ["literal", "name", "operator", "if"]
        .into_iter()
        .chain(with_let.then_some("let"))
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    BackendCoverage {
        expression_forms,
        value_types: [CoverageValueType::Integer].into_iter().collect(),
        operations: [
            CoverageOperation {
                operator: CoverageOperator::Add,
                operand_types: vec![CoverageValueType::Integer, CoverageValueType::Integer],
                result_type: CoverageValueType::Integer,
            },
            // `y + 1` is narrowed to the declared result range.
            CoverageOperation {
                operator: CoverageOperator::Other("coerce".to_owned()),
                operand_types: vec![CoverageValueType::Integer],
                result_type: CoverageValueType::Integer,
            },
        ]
        .into_iter()
        .collect(),
    }
}

fn within(package: &CheckedPackage, function: &str, coverage: &BackendCoverage) -> bool {
    let name = QualifiedName::unqualified(function, crate::shared_bounds(), &crate::builder())
        .expect("a function name");
    entry_within_coverage(
        package,
        &EntrySelection::function(name),
        coverage,
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("coverage traversal succeeds")
}

/// A parameter/let read is the ADR-012 `name` form and is never silently
/// treated as an uncovered-free local node.
#[trace("TC-1381", "FR-560-AC-8")]
#[test]
fn local_reads_require_name_form_coverage() {
    let package = package();
    let mut covered = coverage(true);
    covered.expression_forms.remove("name");
    let outside = first_outside(
        &package,
        "inc",
        &covered,
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("coverage traversal succeeds")
    .expect("the local read is outside coverage");
    assert_eq!(
        outside.construct,
        filament_eval::UntranslatableConstruct::ExpressionForm("name".into())
    );
    assert!(!within(&package, "inc", &covered));
}

/// The coverage walk finds a `let` even when its nested local reads and
/// operation are covered.
#[trace("TC-1381", "FR-560-AC-8")]
#[test]
fn let_is_a_covered_form_only_when_explicitly_listed() {
    let package = package();
    let outside = first_outside(
        &package,
        "inc",
        &coverage(false),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("coverage traversal succeeds")
    .expect("let is outside coverage");
    assert_eq!(
        outside.construct,
        filament_eval::UntranslatableConstruct::ExpressionForm("let".into())
    );
    assert!(within(&package, "inc", &coverage(true)));
}

/// An entry is within coverage only when every function it calls is too, even
/// though none of its own constructs is outside.
#[trace("TC-1381", "FR-560-AC-3")]
#[test]
fn a_call_to_an_uncovered_function_is_outside_coverage() {
    let package = package();
    let mut without_let = coverage(false);
    without_let.expression_forms.insert("call".to_owned());
    assert!(first_outside(
        &package,
        "calls_inc",
        &without_let,
        crate::shared_bounds(),
        &crate::builder()
    )
    .expect("coverage traversal succeeds")
    .is_none());
    assert!(!within(&package, "calls_inc", &without_let));

    let mut with_let = coverage(true);
    with_let.expression_forms.insert("call".to_owned());
    assert!(within(&package, "calls_inc", &with_let));
}
