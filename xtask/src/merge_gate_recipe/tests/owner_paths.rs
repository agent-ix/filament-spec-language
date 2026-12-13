// SPDX-License-Identifier: AGPL-3.0-or-later
//! Changed-owner and deleted-path recipes retain their selected footprints.

use super::*;

fn assert_library_owner(recipe: &Recipe, package: &str, filter: &str) {
    assert!(
        recipe.selectors.iter().any(|selector| {
            selector.package == package
                && selector.target == TestTarget::Library
                && selector.filter.as_deref() == Some(filter)
        }),
        "{package}::{filter} must be selected"
    );
}

fn assert_footprints(path: &str, recipe: &Recipe, packages: &[&str]) {
    let relevant = recipe_relevant_paths(workspace_root(), &[path.to_owned()], recipe)
        .expect("expand the actual selected recipe");
    assert!(relevant.contains(path), "retain changed path {path}");
    for package in packages {
        assert!(
            relevant.contains(*package),
            "{path} must retain selected footprint {package}"
        );
    }
}

fn assert_package_consumers(recipe: &Recipe) {
    for (package, filter) in [
        ("fsl-eval", "checked_route_owner"),
        ("fsl-replay", "emit_admit_agreement"),
        ("fsl-analyze", "analyze_package_selection"),
        ("fsl-command", "run_requirement_items"),
        ("fsl-probability-check", "roundtrip"),
        ("fsl-command", "run_items"),
    ] {
        let targets = integration_targets_for_filter(workspace_root(), package, filter)
            .expect("the original package consumer has registered tests");
        assert!(
            !targets.is_empty(),
            "{package} {filter} must select a target"
        );
        for target in targets {
            let expected = integration_selector(package, &target, filter);
            assert!(
                recipe.selectors.contains(&expected),
                "retain {package} {target} {filter}"
            );
        }
    }
    assert!(
        recipe.selectors.iter().any(|selector| {
            selector.package == "fsl-package-write"
                && selector.filter.as_deref() == Some(LARGE_EMIT_FILTER)
                && selector.timed
                && selector.exact
                && !selector.include_ignored
        }),
        "the original exact projection control stays on its writer owner"
    );
}

#[test]
#[trace("NFR-142-AC-5")]
fn reader_successor_and_deleted_reader_keep_package_footprints() {
    for (path, filter) in [
        ("fsl-package-read/src/read/mod.rs", "read::"),
        (
            "fsl-package-read/src/read/schedulability_root.rs",
            "read::schedulability_root::",
        ),
        ("fsl-package/src/checked_v2.rs", "read::"),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert_library_owner(&recipe, "fsl-package-read", filter);
        assert_package_consumers(&recipe);
        assert_footprints(path, &recipe, &["fsl-package-read", "fsl-package-write"]);
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn live_and_deleted_emitters_keep_serial_controls_and_writer_footprints() {
    for path in [
        "fsl-package-write/src/emit.rs",
        "fsl-package-write/src/emit/protocol_locations.rs",
        "fsl-package/src/emit.rs",
        "fsl-package/src/emit/protocol_locations.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        let emitter = recipe
            .selectors
            .iter()
            .find(|selector| {
                selector.package == "fsl-package-write"
                    && selector.target == TestTarget::Library
                    && selector.filter.as_deref() == Some("emit")
            })
            .expect("the actual writer holds the ordinary emitter scope");
        assert_eq!(emitter.threads, Some(1));
        assert_eq!(emitter.skip, EMIT_SKIP.map(str::to_owned));
        assert!(
            recipe.selectors.iter().any(|selector| {
                selector.package == "fsl-package-write"
                    && selector.filter.as_deref() == Some(LARGE_FAMILIES_FILTER)
                    && selector.include_ignored
                    && selector.exact
                    && selector.timed
            }),
            "the explicitly ignored control remains separate from ordinary emission"
        );
        assert_footprints(path, &recipe, &["fsl-package-write", "fsl-replay-engine"]);
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn live_and_deleted_projections_keep_reader_and_consumer_footprints() {
    for (path, filter) in [
        (
            "fsl-package-read/src/reader_protocol_projection.rs",
            "reader_protocol_projection::",
        ),
        (
            "fsl-package-read/src/reader_protocol_projection/preparation/type_copy.rs",
            "reader_protocol_projection::preparation::type_copy::",
        ),
        (
            "fsl-package/src/reader_protocol_projection.rs",
            "reader_protocol_projection::",
        ),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert_library_owner(&recipe, "fsl-package-read", filter);
        assert_package_consumers(&recipe);
        assert_footprints(path, &recipe, &["fsl-package-read", "fsl-package-write"]);
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn moved_monitor_and_hyper_keep_actual_owner_and_consumer_footprints() {
    for (path, owner, local, downstream) in [
        (
            "fsl-monitor/src/monitor.rs",
            "fsl-monitor",
            "monitor::",
            "monitor_",
        ),
        (
            "fsl-monitor/src/monitor_plan.rs",
            "fsl-monitor",
            "monitor_plan::",
            "monitor_",
        ),
        (
            "fsl-engine-explicit/src/model_check/hyper.rs",
            "fsl-engine-explicit",
            "model_check::hyper::",
            "hyper",
        ),
        (
            "fsl-engine-explicit/src/model_check/hyper/single.rs",
            "fsl-engine-explicit",
            "model_check::hyper::single::",
            "hyper",
        ),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert_library_owner(&recipe, owner, local);
        assert_selects_owner(&recipe, "fsl-analyze", downstream);
        assert_footprints(path, &recipe, &[owner, "fsl-analyze"]);
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn deleted_analyzer_paths_keep_their_original_consumer_footprints() {
    for (path, downstream) in [
        ("fsl-analyze/src/monitor/deleted.rs", "monitor_"),
        ("fsl-analyze/src/model_check/hyper/deleted.rs", "hyper"),
        ("fsl-analyze/src/probabilistic/deleted.rs", "probabilistic"),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert_selects_owner(&recipe, "fsl-analyze", downstream);
        assert_footprints(path, &recipe, &["fsl-analyze"]);
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn live_and_deleted_zone_paths_keep_both_exact_horizon_footprints() {
    for path in [
        "fsl-engine-zone/src/zone_check.rs",
        "fsl-engine-zone/src/zone_check/divergence.rs",
        "fsl-analyze/src/zone_check.rs",
        "fsl-analyze/src/zone_check/divergence.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        for filter in ["timed_", "timed_within_200", "timed_within_201"] {
            assert_selects_owner(&recipe, "fsl-analyze", filter);
        }
        assert_footprints(path, &recipe, &["fsl-analyze"]);
    }
    let deleted = "fsl-analyze/src/zone_check/divergence.rs";
    assert!(
        !workspace_root().join(deleted).exists(),
        "exercise the absent-path route"
    );
    let recipe = plan(workspace_root(), &[deleted]);
    assert_selects_owner(&recipe, "fsl-analyze", "monitor_");
    assert_selects_owner(&recipe, "fsl-analyze", "hyper");
    assert_selects_owner(&recipe, "fsl-analyze", "probabilistic");
}

#[test]
#[trace("NFR-142-AC-5")]
fn split_certificate_owners_keep_every_checker_and_package_footprint() {
    let modules = probability_check_modules();
    for (path, owner, local) in [
        (
            "fsl-replay-base/src/certificate/product/vocabulary.rs",
            "fsl-replay-base",
            "certificate::product::vocabulary::",
        ),
        (
            "fsl-replay-engine/src/certificate.rs",
            "fsl-replay-engine",
            "certificate::",
        ),
        (
            "fsl-replay-certificate-check/src/certificate.rs",
            "fsl-replay-certificate-check",
            "certificate::",
        ),
        (
            "fsl-replay-base/src/probability_certificate/document/vocabulary.rs",
            "fsl-replay-base",
            "probability_certificate::document::vocabulary::",
        ),
        (
            "fsl-replay-engine/src/probability_certificate.rs",
            "fsl-replay-engine",
            "probability_certificate::",
        ),
        (
            "fsl-replay-certificate-check/src/probability_certificate.rs",
            "fsl-replay-certificate-check",
            "probability_certificate::",
        ),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert_library_owner(&recipe, owner, local);
        assert!(
            runs_modules(&recipe, &modules),
            "{path} must select every independent checker module"
        );
        assert_selects_owner(&recipe, "fsl-command", "dependency_handoff");
        assert_footprints(path, &recipe, &[owner, "tools/fsl-probability-check"]);
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn deleted_certificate_paths_keep_independent_checker_footprints() {
    let modules = probability_check_modules();
    for path in [
        "fsl-replay/src/certificate.rs",
        "fsl-replay/src/certificate/closed_form/check.rs",
        "fsl-replay/src/probability_certificate.rs",
        "fsl-replay/src/probability_certificate/document/conditional_wire.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(
            runs_modules(&recipe, &modules),
            "{path} must retain independent checker coverage"
        );
        assert_selects_owner(&recipe, "fsl-command", "dependency_handoff");
        assert_footprints(
            path,
            &recipe,
            &["fsl-replay", "tools/fsl-probability-check"],
        );
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn live_base_checked_limits_keep_exact_writer_control_and_footprints() {
    let path = "fsl-package-base/src/checked.rs";
    assert!(
        workspace_root().join(path).is_file(),
        "exercise the live limit owner"
    );
    let recipe = plan(workspace_root(), &[path]);
    assert_library_owner(&recipe, "fsl-package-base", "checked::");
    assert_package_consumers(&recipe);
    assert_footprints(path, &recipe, &["fsl-package-base", "fsl-package-write"]);
}

#[test]
#[trace("NFR-142-AC-5")]
fn deleted_probability_json_keeps_catalog_sweep_and_fallback_footprints() {
    let workspace = tempfile::tempdir().expect("fixture workspace");
    write_files(
        workspace.path(),
        &[
            (
                "fsl-engine-probabilistic/src/lib.rs",
                "mod retained { #[test] fn ordinary_control() {} }",
            ),
            ("fsl-conformance/tests/it/main.rs", "mod catalog_coverage;"),
            (
                "fsl-conformance/tests/it/catalog_coverage.rs",
                "#[test] fn retained_catalog_source() {}",
            ),
        ],
    );
    let path =
        "fsl-engine-probabilistic/src/exact_probabilistic/product_key/canonical_vectors.json";
    assert!(
        !workspace.path().join(path).exists(),
        "exercise deleted data"
    );
    let recipe = plan(workspace.path(), &[path]);
    assert_library_owner(&recipe, "fsl-engine-probabilistic", "retained::");
    assert!(
        recipe.selectors.contains(&integration_selector(
            "fsl-conformance",
            "it",
            "catalog_coverage",
        )),
        "the existing catalog sweep must survive deleted data"
    );
    assert!(
        !recipe.selectors.iter().any(|selector| {
            selector
                .filter
                .as_deref()
                .is_some_and(|filter| filter.contains("canonical_vectors"))
        }),
        "data must not synthesize a Rust module selector"
    );
    let relevant = recipe_relevant_paths(workspace.path(), &[path.to_owned()], &recipe)
        .expect("expand the retained fallback and sweep");
    for retained in [
        path,
        "fsl-engine-probabilistic",
        "fsl-conformance",
        "fsl-conformance/tests/it/catalog_coverage.rs",
    ] {
        assert!(relevant.contains(retained), "retain {retained}");
    }
}
