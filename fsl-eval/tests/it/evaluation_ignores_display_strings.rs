// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-062-AC-6, second sentence: a family's `evaluate` reads no
//! display string. Renaming every declared name in a package (functions,
//! parameters, type aliases) changes no evaluation result, because a name
//! that is not part of the semantics is never consulted by the evaluator.

use filament_exact::{CancelCause, Value};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::native_scalars::family_text;
use crate::support::kernel::{self, bounds, storage};
use crate::support::route;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n";

/// The unit with its declared names supplied: alias, inner function,
/// parameter and outer function.
fn unit(alias: &str, inner: &str, parameter: &str, outer: &str) -> String {
    format!(
        "{HEADER}type {alias} = Int[0, 9];\n\
         function {inner} using v({parameter}: {alias}): Int[0, 10] pure {{ {parameter} + 1 }}\n\
         function {outer} using v({parameter}: {alias}): Int[0, 11] pure \
         {{ {inner}({parameter}) + 1 }}\n"
    )
}

/// Calls `entry` with `argument` under `handle`, returning what evaluation
/// produced that does not embed source offsets: the outcome (or the call's
/// failure) and the loss count.
fn run(
    source: &str,
    entry: &str,
    argument: i64,
    handle: &filament_exact::Bounds,
) -> (String, usize) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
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
    .expect("the assembler builds the package declarations");
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    );
    let entry = QualifiedName::unqualified(entry, &bounds(), &storage()).expect("an identifier");
    let mut ctx = route::root(handle);
    let call = package.call(
        &entry,
        vec![Value::Integer(argument.into())],
        &ObjectEnvironment::default(),
        &mut ctx,
    );
    match call {
        Ok(evaluation) => (family_text(&evaluation.outcome), evaluation.losses.len()),
        Err(failure) => (format!("{failure:?}"), 0),
    }
}

/// The same package under two complete sets of declared names evaluates to
/// the same outcome and loss count, for a completed run and for a run whose
/// caller cancelled first. If `evaluate` consulted a name (a function's
/// display name, a slot name, an alias name) to decide anything, one of the
/// renamed runs would diverge from its original.
#[trace("TC-160", "FR-062-AC-6")]
#[test]
fn renaming_declared_names_leaves_evaluation_unchanged() {
    let original = unit("Digit", "inc", "x", "twice");
    let renamed = unit("Nibble", "bump", "operand", "double_step");
    assert_ne!(original, renamed);

    let live = route::bounds();
    let cancelled = route::cancelled(CancelCause::Requested);
    for (argument, handle) in [(3_i64, &live), (3, &cancelled)] {
        let before = run(&original, "twice", argument, handle);
        let after = run(&renamed, "double_step", argument, handle);
        assert_eq!(
            before, after,
            "argument {argument}: renaming changed evaluation"
        );
    }
    // The fixture is not vacuous: the live run completes with its value and
    // the cancelled run does not.
    let completed = run(&original, "twice", 3, &live).0;
    assert_eq!(completed, "Evaluated(Completed(Integer(5)))");
    let stopped = run(&original, "twice", 3, &cancelled).0;
    assert!(stopped.contains("Cancelled"), "{stopped}");
}
