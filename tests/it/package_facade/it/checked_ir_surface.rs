// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1111, NFR-015-AC-5: the `fsl-package` surface that exists with `std`
//! disabled. This file builds in both configurations; the `std`-only exports
//! are checked as compile-fail cases in `fsl_package`'s crate docs.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_package::{
    export_bindings, BoundItem, CheckedPackage, ExportRefusal, ResolvedDependency, UnboundElement,
};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::trace;

fn empty_graph() -> SourceCheckedGraph {
    let source = fsl_foundation::Source::read(
        fsl_foundation::SourceIdentity::new("a", "u"),
        "u".to_owned(),
        b"",
        0,
    )
    .expect("an empty source reads")
    .reference()
    .clone();
    let mut declarations = PackageDeclarations::new(
        source,
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = filament_semantic_value::declaration::TypeEnvironment::bounded(
        [
            filament_semantic_value::declaration::CompositeDeclaration::new(
                fsl_replay_base::test_support::fixture_key(
                    "pkg",
                    vec![filament_exact::PathSegment::Text(
                        "FixturePlaceholder".to_owned(),
                    )],
                    0,
                ),
                "FixturePlaceholder",
                filament_semantic_value::declaration::CompositeShape::Record(vec![]),
            ),
        ],
        [],
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("an empty package checks")
}

#[trace("TC-1111", "NFR-015-AC-5")]
#[test]
fn link_builds_a_package_with_no_dependencies_or_selections() {
    let package = CheckedPackage::link(empty_graph());
    assert!(package.dependencies().is_empty());
    assert!(package.dependency_selections().is_empty());
    assert!(package.abstraction().is_none());
    let _: &SourceCheckedGraph = package.checker_record();
    let _shared: std::sync::Arc<SourceCheckedGraph> = package.shared_graph();
    let _: Option<&ResolvedDependency> = package.dependency_selections().values().next();
}

#[trace("TC-1111", "NFR-015-AC-5")]
#[test]
fn bind_abstraction_with_no_bindings_gives_the_package_a_relation() {
    let mut package = CheckedPackage::link(empty_graph());
    package
        .bind_abstraction(
            &[],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("no bindings check against an empty package");
    assert!(package.abstraction().is_some());
    package
        .bind_abstraction_at(
            &[],
            Vec::new(),
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("no bindings check against an empty package");
    assert!(package.abstraction().is_some());
}

#[trace("TC-1111", "NFR-015-AC-5")]
#[test]
fn export_surface_resolves_without_std() {
    let package = CheckedPackage::link(empty_graph());
    let none: Vec<Result<BoundItem, ExportRefusal>> = export_bindings(
        &package,
        &[],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    assert!(none.is_empty());
    let _: Option<UnboundElement> = None; // the type resolves
}
