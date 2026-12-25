// SPDX-License-Identifier: AGPL-3.0-or-later
//! The steps of projecting one deep function body, at a depth and at twice it.
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::sync::Arc;

use filament_exact::{Bounds, Cancel};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_semantics::check::PackageDeclarations;
use ix_trace_rs::trace;

use super::{BareWalker, FunctionSelector, PreparationCaller};
use crate::term_scan::deep::limits;

/// The bytes-route package of `declarations`, emitted and read back.
fn with_package<R>(declarations: &str, check: impl FnOnce(&crate::BarePackage<'_>) -> R) -> R {
    let (bounds, storage) = limits();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {declarations}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = PackageDeclarations::assemble(
        raw,
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .expect("the package checks");
    let emission = fsl_package_write::emit(
        &crate::CheckedPackage::link(graph),
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 26)),
    )
    .expect("the package emits");
    let admitted = match filament_contract_model::CheckedPackageV2::read(
        emission.package().bytes(),
        fsl_package_base::V2ReadLimits::bounded(1 << 26).for_ir(),
        emission.evidence(),
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(admitted) => admitted,
        failure => panic!("the emitted package admits: {failure:?}"),
    };
    let identities = crate::source_read::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("the identity rows join");
    let package = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the supply joins");
    check(&package)
}

/// The polls of the paid projection of the function `f` that `source` declares.
fn projection_steps(source: &str) -> u64 {
    with_package(source, |package| {
        let steps = Arc::new(AtomicU64::new(0));
        let observed = Arc::clone(&steps);
        let (plain, storage) = limits();
        let bounds = Bounds::new(
            *plain.limits(),
            Cancel::observing(move || {
                observed.fetch_add(1, AtomicOrdering::Relaxed);
            }),
        );
        let (_, identities) = package.witness().expect("the identity witness joined");
        let walker = BareWalker::new(
            package.package(),
            identities,
            package.equality_decisions(),
            package.exact_type_projections(),
            package.dependency_views(),
            &bounds,
            &storage,
        )
        .expect("the package indexes");
        let function = walker
            .selected_function(FunctionSelector::Name("f"))
            .expect("the unit declares f");
        let Ok(key) = walker.key(&function.node_id) else {
            panic!("the function has a structural key")
        };
        let caller = PreparationCaller::borrowing(&bounds, &storage);
        let before = steps.load(AtomicOrdering::Relaxed);
        walker
            .project_clause_function_with(&key, &caller)
            .expect("the function projects");
        steps.load(AtomicOrdering::Relaxed) - before
    })
}

fn function(body: &str) -> String {
    format!("function f using v(x: Integer): Integer pure {{ {body} }}\n")
}

/// `x + 1 + 1 + ... + 1`.
fn sum(terms: usize) -> String {
    function(&format!("x{}", " + 1".repeat(terms)))
}

/// `let b0 = x + 1 in let b1 = b0 + 1 in ... in bN`.
fn lets(binders: usize) -> String {
    let mut body = "let b0 = x + 1 in ".to_owned();
    for binder in 1..binders {
        body.push_str(&format!("let b{binder} = b{} + 1 in ", binder - 1));
    }
    function(&format!("{body}b{}", binders - 1))
}

/// `if x > 0 then 0 else if x > 1 then 1 else ... x`.
fn else_ifs(levels: usize) -> String {
    let body: String = (0..levels)
        .map(|level| format!("if x > {level} then {level} else "))
        .collect();
    function(&format!("{body}x"))
}

/// The body rows of a function are read once each, whatever its depth.
#[trace("FR-531-AC-41")]
#[test]
fn projecting_a_twice_as_deep_body_takes_about_twice_the_steps() {
    for (shape, source) in [("sum", sum as fn(usize) -> String), ("else if", else_ifs)] {
        let (once, twice) = (
            projection_steps(&source(200)),
            projection_steps(&source(400)),
        );
        assert!(once > 0);
        assert!(twice < once * 5 / 2, "{shape}: {once} steps became {twice}");
    }
}

/// Finding each binder still walks the scope its `let` opens, so the steps of
/// nested `let`s are not asserted linear; the projection holds one slot per
/// binder and every body row is located.
#[trace("FR-226-AC-13")]
#[test]
fn nested_lets_take_one_slot_each() {
    const BINDERS: usize = 200;
    with_package(&lets(BINDERS), |package| {
        let (bounds, storage) = limits();
        let (_, identities) = package.witness().expect("the identity witness joined");
        let walker = BareWalker::new(
            package.package(),
            identities,
            package.equality_decisions(),
            package.exact_type_projections(),
            package.dependency_views(),
            &bounds,
            &storage,
        )
        .expect("the package indexes");
        let Ok(Some(projection)) = walker.project_function(FunctionSelector::Name("f")) else {
            panic!("the function projects")
        };
        // The parameter `x` takes the first slot.
        assert_eq!(projection.frame_slots(), BINDERS + 1);
    });
}
