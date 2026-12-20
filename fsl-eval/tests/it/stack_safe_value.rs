// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-5 (TC-902): value entry points take 100,000-deep inputs on a
//! 512 KiB stack.
//!
//! Every case runs on a thread spawned with a 512 KiB stack, so a recursive
//! walk anywhere in the path overflows the test instead of passing quietly.
//! Deep inputs are built in code, never parsed.

use filament_exact::{CollectionKind, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::execution::{BackendCoverage, CoverageValueType};
use fsl_eval::hyper::{
    evaluate_finite_hyper, FiniteHyperOutcome, FiniteQuantifier, FiniteTrace, FiniteTraceClosure,
    FiniteTracePopulation, FiniteTupleOutcome,
};
use fsl_forms::build_unit;
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_semantics::model::intake::SelectedModels;
use ix_trace_rs::trace;

use crate::support::kernel::{self, bounds, storage};

const DEPTH: usize = 100_000;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("spawns")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// FR-898 over a 100,000-quantifier prefix and a closed population of one
/// trace (so the one tuple is the only one): a true body proves the
/// clause, and a false body refutes it with the tuple naming the trace once
/// per quantifier.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn finite_hyper_settles_a_100000_quantifier_prefix() {
    on_small_stack(|| {
        let population = FiniteTracePopulation::new(
            "population",
            "Record",
            FiniteTraceClosure::Closed,
            vec![FiniteTrace {
                identity: "t".to_owned(),
                records: vec![0_u8],
            }],
        )
        .expect("a valid population");
        let quantifiers: Vec<(FiniteQuantifier, String)> = (0..DEPTH)
            .map(|at| {
                let kind = if at % 2 == 0 {
                    FiniteQuantifier::Forall
                } else {
                    FiniteQuantifier::Exists
                };
                (kind, format!("v{at}"))
            })
            .collect();
        let mut calls = 0;
        let proved = evaluate_finite_hyper(&population, 1, &quantifiers, |tuple| {
            calls += 1;
            assert_eq!(tuple.len(), DEPTH);
            FiniteTupleOutcome::True
        });
        assert_eq!(proved, FiniteHyperOutcome::Proved);
        assert_eq!(calls, 1);

        let FiniteHyperOutcome::Refuted { false_tuples } =
            evaluate_finite_hyper(&population, 1, &quantifiers, |_| {
                FiniteTupleOutcome::False { position: 3 }
            })
        else {
            panic!("a false body over a closed population refutes the clause");
        };
        assert_eq!(false_tuples.len(), 1);
        assert_eq!(false_tuples[0].position, 3);
        assert_eq!(false_tuples[0].traces.len(), DEPTH);
        assert!(false_tuples[0].traces.iter().all(|trace| trace == "t"));
    });
}

fn package() -> CheckedPackage {
    let context = fsl_cst::ParserContext::new();
    let source = SourceIdentity::new("fsl-eval", "stack_safe_value.native");
    let bytes = b"language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function one using v(x: Int[0, 9]): Int[0, 9] pure { x }\n";
    let parsed = fsl_cst::parse(
        &context,
        source,
        "stack_safe_value.native",
        bytes,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("forms build");
    let declarations = kernel::assemble(
        parsed.source().reference().clone(),
        "stack_safe_value".to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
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

/// FR-560 typed coverage of a 100,000-deep collection type: listed when the
/// collection and its innermost element type are listed, and not listed
/// when the innermost element type is missing.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn coverage_lists_a_100000_deep_collection_type() {
    on_small_stack(|| {
        let package = package();
        let mut deep = ValueType::Integer;
        for _ in 0..DEPTH {
            deep = kernel::collection_type(CollectionKind::Sequence, deep, None);
        }
        let listed = BackendCoverage {
            value_types: [CoverageValueType::Collection, CoverageValueType::Integer]
                .into_iter()
                .collect(),
            ..BackendCoverage::default()
        };
        assert!(listed
            .lists_type(package.checked(), &deep, &bounds(), &storage())
            .expect("the roomy limits stop nothing"));
        let unlisted = BackendCoverage {
            value_types: [CoverageValueType::Collection].into_iter().collect(),
            ..BackendCoverage::default()
        };
        assert!(!unlisted
            .lists_type(package.checked(), &deep, &bounds(), &storage())
            .expect("the roomy limits stop nothing"));
    });
}
