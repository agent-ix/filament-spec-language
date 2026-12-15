// SPDX-License-Identifier: AGPL-3.0-or-later
//! The integration-test binaries of the crates whose tests are split by area:
//! each binary name with the crate root that defines it, and the shared
//! resolution of named filters against those roots.

pub(super) const EVAL_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-eval/tests/it/main.rs"),
    ("it_qualification", "fsl-eval/tests/it/qualification.rs"),
    ("it_temporal", "fsl-eval/tests/it/temporal.rs"),
    ("it_model", "fsl-eval/tests/it/model.rs"),
    ("it_protocol", "fsl-eval/tests/it/protocol.rs"),
];
pub(super) const SEMANTICS_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-semantics/tests/it/main.rs"),
    ("it_temporal", "fsl-semantics/tests/it/temporal.rs"),
    ("it_model", "fsl-semantics/tests/it/model.rs"),
    (
        "it_model_dispatch",
        "fsl-semantics/tests/it/model_dispatch.rs",
    ),
];
pub(super) const ANALYZE_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-analyze/tests/it/main.rs"),
    ("it_package", "fsl-analyze/tests/it/package_binary.rs"),
    ("it_oracle", "fsl-analyze/tests/it/oracle_binary.rs"),
    (
        "it_monitor_protocol",
        "fsl-analyze/tests/it/monitor_protocol.rs",
    ),
    ("it_probabilistic", "fsl-analyze/tests/it/probabilistic.rs"),
    (
        "it_probabilistic_product",
        "fsl-analyze/tests/it/probabilistic_product.rs",
    ),
    (
        "it_statistical",
        "fsl-analyze/tests/it/statistical_binary.rs",
    ),
    ("it_hyper", "fsl-analyze/tests/it/hyper_binary.rs"),
    (
        "it_model_check",
        "fsl-analyze/tests/it/model_check_binary.rs",
    ),
    (
        "it_state_graph",
        "fsl-analyze/tests/it/state_graph_binary.rs",
    ),
    ("it_timed", "fsl-analyze/tests/it/timed_binary.rs"),
    ("it_zone", "fsl-analyze/tests/it/zone_binary.rs"),
    ("it_protocol", "fsl-analyze/tests/it/protocol_binary.rs"),
    ("it_refinement", "fsl-analyze/tests/it/refinement.rs"),
    (
        "it_refinement_cx1",
        "fsl-analyze/tests/it_refinement_cx1.rs",
    ),
];
pub(super) const ROOT_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "tests/it/main.rs"),
    ("it_request", "tests/it/request_binary.rs"),
    ("it_handoff", "tests/it/handoff_binary.rs"),
];
pub(super) const COMMAND_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-command/tests/it/main.rs"),
    ("it_run", "fsl-command/tests/it/run_binary.rs"),
    ("it_export", "fsl-command/tests/it/export_binary.rs"),
    (
        "replay_leaf_facade",
        "fsl-command/tests/it/replay_leaf_facade_main.rs",
    ),
];
pub(super) const REPLAY_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-replay/tests/it/main.rs"),
    (
        "frame_preparation",
        "fsl-replay/tests/it/frame_preparation_main.rs",
    ),
];

use super::{
    add_integration_target, add_target_filter, integration_roots, modules_in_root, root_walk,
    Error, Path, Recipe, Result, TestSelector, TestTarget,
};
#[cfg(test)]
use super::{fs, PoisonError, TargetRoot, WORKSPACE_TARGETS};
use ix_trace_rs::implements;
use std::collections::BTreeSet;

pub(super) fn add_integration(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    filter: impl Into<String>,
) -> Result<()> {
    let filter = filter.into();
    let targets = integration_targets_for_filter(workspace_root, package, &filter)?;
    for target in targets {
        add_integration_target(recipe, package, &target, filter.clone());
    }
    Ok(())
}

pub(super) fn add_exact_integration(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    filter: &str,
) -> Result<()> {
    let targets = integration_targets_for_exact_filter(workspace_root, package, filter)?;
    for target in targets {
        add_target_filter(
            recipe,
            TestSelector {
                package: package.to_owned(),
                target: TestTarget::Integration(target),
                filter: Some(filter.to_owned()),
                exact: true,
                skip: Vec::new(),
                timed: false,
                include_ignored: false,
                threads: Some(4),
                no_match_is_note: false,
                features: Vec::new(),
            },
        );
    }
    Ok(())
}

#[implements("FR-356-AC-10")]
pub(super) fn integration_targets_for_filter(
    workspace_root: &Path,
    package: &str,
    filter: &str,
) -> Result<Vec<String>> {
    let mut targets = BTreeSet::new();
    for (target, root) in integration_roots(package) {
        if !workspace_root.join(&root).is_file() {
            continue;
        }
        let root_tests_match = root_walk(workspace_root, &root)?
            .tests
            .iter()
            .any(|test| !test.contains("::") && test.contains(filter));
        if root_tests_match
            || modules_in_root(workspace_root, package, &target, &root)?
                .into_iter()
                .any(|(_, tests)| tests.iter().any(|test| test.contains(filter)))
        {
            targets.insert(target);
        }
    }
    if targets.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "test filter {filter:?} matches no test in any {package} integration target; refusing to print a recipe that would run nothing"
        )));
    }
    Ok(targets.into_iter().collect())
}

#[implements("FR-356-AC-10")]
pub(super) fn integration_targets_for_exact_filter(
    workspace_root: &Path,
    package: &str,
    filter: &str,
) -> Result<Vec<String>> {
    let mut targets = BTreeSet::new();
    for (target, root) in integration_roots(package) {
        if !workspace_root.join(&root).is_file() {
            continue;
        }
        if modules_in_root(workspace_root, package, &target, &root)?
            .into_iter()
            .any(|(_, tests)| tests.iter().any(|test| test == filter))
        {
            targets.insert(target);
        }
    }
    if targets.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "exact test filter {filter:?} matches no test in any {package} integration target; refusing to print a recipe that would run nothing"
        )));
    }
    Ok(targets.into_iter().collect())
}

/// The package directory of a fixture target rooted at `root`.
#[cfg(test)]
pub(super) fn fixture_manifest_dir(root: &str) -> String {
    ["/src/", "/tests/"]
        .into_iter()
        .find_map(|marker| root.split_once(marker).map(|(directory, _)| directory))
        .unwrap_or_default()
        .to_owned()
}

/// Records `targets` as the test targets of the fixture workspace `root`,
/// unless they are already recorded.
#[cfg(test)]
pub(super) fn seed_targets(root: &Path, targets: Vec<TargetRoot>) {
    WORKSPACE_TARGETS
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .entry(root.to_path_buf())
        .or_insert_with(|| targets.into());
}

/// Records, for a fixture workspace with no Cargo manifest, the targets
/// Cargo would build from its files: each package's existing integration
/// roots and library root.
#[cfg(test)]
pub(super) fn seed_fixture_targets(root: &Path) {
    let mut packages = vec![
        "filament-spec-language".to_owned(),
        "fsl-probability-check".to_owned(),
        "xtask".to_owned(),
    ];
    for entry in fs::read_dir(root).expect("a fixture workspace") {
        let name = entry.expect("an entry").file_name();
        if let Some(name) = name.to_str().filter(|name| name.starts_with("fsl-")) {
            packages.push(name.to_owned());
        }
    }
    let mut targets = Vec::new();
    for package in packages {
        for (target, test_root) in integration_roots(&package) {
            if root.join(&test_root).is_file() {
                targets.push(TargetRoot {
                    package: package.clone(),
                    target: TestTarget::Integration(target),
                    manifest_dir: fixture_manifest_dir(&test_root),
                    root: test_root,
                });
            }
        }
        let library = match package.as_str() {
            "filament-spec-language" => "src/lib.rs".to_owned(),
            "fsl-probability-check" => "tools/fsl-probability-check/src/lib.rs".to_owned(),
            _ => format!("{package}/src/lib.rs"),
        };
        if root.join(&library).is_file() {
            targets.push(TargetRoot {
                package,
                target: TestTarget::Library,
                manifest_dir: fixture_manifest_dir(&library),
                root: library,
            });
        }
    }
    seed_targets(root, targets);
}

#[cfg(test)]
mod tests {
    use super::super::tests::{plan, workspace_root, FakeRunner};
    use super::super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("NFR-142-AC-5")]
    fn split_package_consumers_keep_their_physical_test_files_in_the_overlap_set() {
        for (changed, selected_file) in [
            (
                "fsl-foundation/src/lib.rs",
                "tests/it/package_facade/it/source_object_identity_rows_public.rs",
            ),
            (
                "fsl-cst/src/lib.rs",
                "tests/it/package_facade/it/checked_ir_surface.rs",
            ),
        ] {
            let recipe = plan(workspace_root(), &[changed]);
            let relevant = recipe_relevant_paths(workspace_root(), &[changed.to_owned()], &recipe)
                .expect("selected consumer files");
            assert!(
                relevant.contains(selected_file),
                "{changed}: {selected_file}"
            );
            assert!(relevant.contains("tests"), "root package footprint");
        }
        for changed in [
            "fsl-package-base/src/checked.rs",
            "fsl-package-read/src/reader_protocol_projection.rs",
            "fsl-package-write/src/emit.rs",
            "fsl-package-write/src/emit/identity_rows.rs",
        ] {
            let recipe = plan(workspace_root(), &[changed]);
            let relevant = recipe_relevant_paths(workspace_root(), &[changed.to_owned()], &recipe)
                .expect("split package footprint");
            assert!(
                relevant.contains("fsl-package-write"),
                "{changed}: emitting control owner"
            );
            assert!(
                relevant.contains("fsl-replay-engine"),
                "{changed}: replay control owner"
            );
            assert!(
                !recipe.selectors.iter().any(|selector| {
                    selector.package == "fsl-package"
                        && selector
                            .filter
                            .as_deref()
                            .is_some_and(|filter| filter.contains("emit"))
                }),
                "{changed}: emission tests belong to their writing crate"
            );
        }
    }

    #[test]
    #[trace("NFR-142-AC-9")]
    fn explicit_ignored_controls_preserve_selection_through_preflight() {
        let mut recipe = Recipe::default();
        let input = LARGE_INPUTS
            .iter()
            .find(|input| input.filter == LARGE_FAMILIES_FILTER)
            .expect("explicit qualification control");
        add_large_input(&mut recipe, input);
        let selector = recipe.selectors.iter().next().expect("one control");
        let command = selector.command(false);
        assert!(command
            .iter()
            .any(|argument| argument == "--include-ignored"));
        assert!(selector
            .list_arguments(false)
            .iter()
            .any(|argument| argument == "--include-ignored"));
        let mut runner = FakeRunner::new();
        runner.ignored_only = true;
        assert_eq!(
            preflight(
                workspace_root(),
                selector,
                Path::new("/fixture/explicit-qualification"),
                &runner
            )
            .expect("explicit ignored control is runnable"),
            1
        );
        assert_eq!(
            selector.command(false),
            command,
            "preflight preserves the recipe argv"
        );
        let mut ordinary = selector.clone();
        ordinary.include_ignored = false;
        assert_eq!(
            preflight(
                workspace_root(),
                &ordinary,
                Path::new("/fixture/explicit-qualification"),
                &runner
            )
            .expect("ordinary ignored-only control is not runnable"),
            0
        );
        let mut empty = FakeRunner::new();
        empty.no_tests = true;
        assert_eq!(
            preflight(
                workspace_root(),
                selector,
                Path::new("/fixture/explicit-qualification"),
                &empty
            )
            .expect("explicit intent never permits an empty selection"),
            0
        );
    }
}
