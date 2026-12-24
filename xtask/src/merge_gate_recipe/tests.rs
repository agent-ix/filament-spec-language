// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;
use std::cell::RefCell;

mod owner_paths;

pub(super) fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
}

fn tool_workspace() -> &'static Path {
    Path::new("/stable-tool-workspace")
}

fn pr_workspace() -> &'static Path {
    Path::new("/selected-pr-workspace")
}

pub(super) struct FakeRunner {
    calls: RefCell<Vec<(String, Vec<String>)>>,
    pub(super) no_tests: bool,
    pub(super) ignored_only: bool,
    changed_ignore: bool,
    fetch_fails: bool,
    merge_fails: bool,
    changed_build_inputs: bool,
    main_changes: String,
    pr_changes: String,
    dirty_tool: bool,
    dirty_target: bool,
}

impl FakeRunner {
    pub(super) fn new() -> Self {
        Self {
            calls: RefCell::new(Vec::new()),
            no_tests: false,
            ignored_only: false,
            changed_ignore: false,
            fetch_fails: false,
            merge_fails: false,
            changed_build_inputs: false,
            main_changes: String::new(),
            pr_changes: String::new(),
            dirty_tool: false,
            dirty_target: false,
        }
    }
}

impl CommandRunner for FakeRunner {
    fn run(
        &self,
        _cwd: &Path,
        program: &OsStr,
        arguments: &[OsString],
    ) -> std::io::Result<ProcessOutput> {
        let args = arguments
            .iter()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect::<Vec<_>>();
        let is_git = program == OsStr::new("git");
        self.calls
            .borrow_mut()
            .push((program.to_string_lossy().into_owned(), args.clone()));
        let fail = (is_git && args.first().is_some_and(|arg| arg == "fetch") && self.fetch_fails)
            || (is_git && args.first().is_some_and(|arg| arg == "merge-base") && self.merge_fails);
        if !is_git && args.first().is_some_and(|arg| arg == "metadata") {
            return Ok(ProcessOutput {
                success: true,
                stdout: b"{\"packages\":[]}".to_vec(),
                stderr: Vec::new(),
            });
        }
        if !is_git && args.contains(&"--no-run".to_owned()) {
            let package = args
                .windows(2)
                .find(|pair| pair[0] == "-p")
                .map(|pair| pair[1].as_str())
                .unwrap_or("fixture-package");
            let mut targets = vec![("lib", "library")];
            if package == "fsl-analyze" {
                targets.extend(ANALYZE_IT_ROOTS.iter().map(|(name, _)| ("test", *name)));
            } else {
                targets.push(("test", "it"));
            }
            let stdout = targets
                .into_iter()
                .map(|(kind, name)| {
                    format!(
                        "{{\"reason\":\"compiler-artifact\",\"target\":{{\"name\":\"{name}\",\"kind\":[\"{kind}\"],\"test\":true}},\"executable\":\"/fixture/{package}-{name}\"}}\n"
                    )
                })
                .collect::<String>();
            return Ok(ProcessOutput {
                success: !fail,
                stdout: stdout.into_bytes(),
                stderr: if fail {
                    b"injected failure".to_vec()
                } else {
                    Vec::new()
                },
            });
        }
        let text = if is_git
            && args.first().is_some_and(|arg| arg == "status")
            && (self.dirty_tool || (self.dirty_target && args.contains(&"--".to_owned())))
        {
            " M xtask/src/main.rs\n"
        } else if is_git
            && args.first().is_some_and(|arg| arg == "diff")
            && args.get(1).is_some_and(|arg| arg == "--name-only")
            && self.changed_build_inputs
        {
            "xtask/src/merge_gate_recipe.rs\n"
        } else if is_git && args.first().is_some_and(|arg| arg == "rev-parse") {
            if args.last().is_some_and(|arg| arg == "HEAD") {
                "head-sha\n"
            } else {
                "main-sha\n"
            }
        } else if is_git && args.first().is_some_and(|arg| arg == "merge-base") {
            "merge-base-sha\n"
        } else if is_git
            && args.first().is_some_and(|arg| arg == "diff")
            && args.contains(&"-z".to_owned())
        {
            if args.last().is_some_and(|arg| arg == "HEAD") {
                self.pr_changes.as_str()
            } else {
                self.main_changes.as_str()
            }
        } else if is_git && args.first().is_some_and(|arg| arg == "diff") && self.changed_ignore {
            "+#[ignore]\n"
        } else if !is_git && args.contains(&"--list".to_owned()) && !self.no_tests {
            if args.contains(&"--ignored".to_owned()) && self.ignored_only {
                "sample_case: test\n"
            } else if args.contains(&"--ignored".to_owned()) {
                ""
            } else {
                "sample_case: test\n"
            }
        } else {
            ""
        };
        Ok(ProcessOutput {
            success: !fail,
            stdout: text.as_bytes().to_vec(),
            stderr: if fail {
                b"injected failure".to_vec()
            } else {
                Vec::new()
            },
        })
    }
}

pub(super) fn plan(root: &Path, paths: &[&str]) -> Recipe {
    if !root.join("Cargo.toml").is_file() {
        seed_fixture_targets(root);
    }
    plan_paths(
        root,
        &paths
            .iter()
            .map(|path| (*path).to_owned())
            .collect::<Vec<_>>(),
    )
    .expect("valid paths")
}

fn integration_selector(package: &str, target: &str, filter: &str) -> TestSelector {
    TestSelector {
        package: package.to_owned(),
        target: TestTarget::Integration(target.to_owned()),
        filter: Some(filter.to_owned()),
        exact: false,
        skip: Vec::new(),
        timed: false,
        include_ignored: false,
        threads: None,
        no_match_is_note: false,
        features: Vec::new(),
    }
}

fn ensure_tool_compatible(paths: &[&str], runner: &dyn CommandRunner) -> Result<MainCheck> {
    let paths = paths
        .iter()
        .map(|path| (*path).to_owned())
        .collect::<Vec<_>>();
    let mut actual_changes = Vec::new();
    for path in &paths {
        actual_changes.extend_from_slice(path.as_bytes());
        actual_changes.push(0);
    }
    let path_runner = RequestedPathRunner {
        inner: runner,
        pr_changes: actual_changes,
    };
    let mut recipe = plan(
        workspace_root(),
        &paths.iter().map(String::as_str).collect::<Vec<_>>(),
    );
    ensure_compatible(
        tool_workspace(),
        workspace_root(),
        &paths,
        &mut recipe,
        &path_runner,
    )
}

/// The binary holding the module or tests a live-workspace filter is named
/// for.
fn owning_target(package: &str, filter: &str) -> &'static str {
    if (package, filter) == ("fsl-eval", "checked_route_owner") {
        return "it_temporal";
    }
    if (package, filter) == ("filament-spec-language", "bare_package") {
        return "it_handoff";
    }
    if package != "fsl-analyze" {
        return "it";
    }
    match filter {
        "analyze_composition_cli" | "analyze_request_wire" => "it",
        "analyze_package_provider" => "it_package",
        "analyze_package_selection" => "it_model_check",
        "native_correlation" | "protocol_bounded_lasso" => "it_protocol",
        "timed_" => "it_timed",
        "timed_within_200" | "timed_within_201" => "it_zone",
        "package_forms" => "it_model_check",
        "monitor_" => "it_monitor_protocol",
        "hyper" => "it_hyper",
        "probabilistic" => "it_probabilistic",
        "race_freedom" => "it_refinement",
        other => panic!("name the binary that owns the filter {other:?}"),
    }
}

/// `recipe` runs `package`'s `filter` in the binary that owns it. A test in
/// another binary may widen a live-workspace selection, so exact target
/// sets are asserted over temporary workspaces only.
fn assert_selects_owner(recipe: &Recipe, package: &str, filter: &str) {
    let owner = integration_selector(package, owning_target(package, filter), filter);
    assert!(recipe.selectors.contains(&owner), "{package} {filter}");
}

fn displays(recipe: &Recipe) -> Vec<String> {
    recipe.selectors.iter().map(TestSelector::display).collect()
}

/// A workspace whose binaries hold known tests. `it_refinement_cx1` holds
/// none that a consumer filter names.
fn filter_workspace() -> tempfile::TempDir {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            ("fsl-analyze/src/provider.rs", ""),
            ("fsl-eval/src/simulation/reach.rs", ""),
            ("fsl-eval/src/value/expression/bare.rs", ""),
            ("fsl-semantics-check/src/check/abstraction.rs", ""),
            ("tests/it/main.rs", "mod language;\n"),
            (
                "tests/it/language.rs",
                "#[test]\nfn bare_value() {}\n#[test]\nfn abstraction_relation_inert_holds() {}\n",
            ),
            ("fsl-analyze/tests/it/main.rs", "mod package_api;\n"),
            (
                "fsl-analyze/tests/it/package_api.rs",
                "#[test]\nfn monitor_from_package() {}\n#[test]\nfn hyper_from_package() {}\n#[test]\nfn race_freedom_from_package() {}\n",
            ),
            ("fsl-analyze/tests/it/monitor_protocol.rs", "mod wire;\n"),
            (
                "fsl-analyze/tests/it/wire.rs",
                "#[test]\nfn monitor_on_the_wire() {}\n#[test]\nfn timed_wire() {}\n",
            ),
            (
                "fsl-analyze/tests/it/probabilistic.rs",
                "mod helper;\nmod measure;\n",
            ),
            (
                "fsl-analyze/tests/it/measure.rs",
                "#[test]\nfn probabilistic_hyper() {}\n",
            ),
            ("fsl-analyze/tests/it/model_check_binary.rs", "mod zones;\n"),
            (
                "fsl-analyze/tests/it/zones.rs",
                "#[test]\nfn timed_within_200_states() {}\n#[test]\nfn protocol_bounded_lasso_found() {}\n#[test]\nfn native_correlation_kept() {}\n",
            ),
            (
                "fsl-analyze/tests/it/refinement.rs",
                "mod helper;\nmod races;\n",
            ),
            (
                "fsl-analyze/tests/it/races.rs",
                "#[test]\nfn race_freedom_refined() {}\n",
            ),
            (
                "fsl-analyze/tests/it/helper.rs",
                "pub(crate) fn fixture() {}\n",
            ),
            ("fsl-analyze/tests/it_refinement_cx1.rs", "mod isolated;\n"),
            (
                "fsl-analyze/tests/isolated.rs",
                "#[test]\nfn liveness_alone() {}\n",
            ),
        ],
    );
    workspace
}

fn probability_check_modules() -> Vec<String> {
    let modules = top_level_integration_modules(workspace_root(), "fsl-probability-check")
        .expect("probability-check integration modules");
    assert!(!modules.is_empty());
    modules.into_iter().map(|(_, module)| module).collect()
}

fn runs_modules(recipe: &Recipe, modules: &[String]) -> bool {
    modules.iter().all(|module| {
        recipe
            .selectors
            .contains(&integration_selector("fsl-probability-check", "it", module))
    })
}

#[test]
fn exact_probabilistic_and_certificate_paths_run_every_probability_check_module() {
    let modules = probability_check_modules();
    for path in [
        "fsl-analyze/src/analyze/exact.rs",
        "fsl-analyze/src/analyze/exact/measure.rs",
        "fsl-engine-probabilistic/src/exact_probabilistic.rs",
        "fsl-engine-probabilistic/src/exact_probabilistic/build.rs",
        "fsl-replay/src/certificate.rs",
        "fsl-replay-certificate-check/src/certificate.rs",
        "fsl-replay/src/probability_certificate.rs",
        "fsl-replay-certificate-check/src/probability_certificate.rs",
        "fsl-replay-base/src/exact_probabilistic.rs",
        "fsl-replay/src/spine/call_site.rs",
        "fsl-replay-spine/src/spine.rs",
        "fsl-semantics-check/src/check/probabilistic.rs",
        "fsl-semantics-check/src/check/probabilistic/model.rs",
        "fsl-semantics-check/src/check/mod.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(
            runs_modules(&recipe, &modules),
            "{path} must run every fsl-probability-check module"
        );
    }
}

#[test]
fn replay_surface_and_certificate_dependencies_run_every_probability_check_module() {
    let modules = probability_check_modules();
    for path in [
        "fsl-replay/src/lib.rs",
        "fsl-replay-certificate-check/src/lib.rs",
        "fsl-replay/Cargo.toml",
        "fsl-replay-certificate-check/Cargo.toml",
        "fsl-replay-base/src/product_action.rs",
        "fsl-replay-base/src/identity.rs",
        "fsl-replay-base/src/limits.rs",
        "fsl-replay/src/proof_result.rs",
        "fsl-replay/src/outcome.rs",
        "fsl-replay/src/request/facade_tests.rs",
        "fsl-replay-base/src/request.rs",
        "fsl-replay-certificate-check/src/request.rs",
        "fsl-replay/src/statistical.rs",
        "fsl-replay-base/src/model_check/limits.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(
            runs_modules(&recipe, &modules),
            "{path} must run every fsl-probability-check module"
        );
    }
}

#[test]
fn unrelated_replay_paths_do_not_run_the_probability_check() {
    let recipe = plan(
        workspace_root(),
        &[
            "fsl-replay-engine/src/refinement_query.rs",
            "fsl-replay-certificate-check/src/refinement.rs",
        ],
    );
    assert!(recipe.selectors.iter().any(|selector| {
        selector.package == "fsl-replay-engine"
            && selector.target == TestTarget::Library
            && selector.filter.as_deref() == Some("refinement_query::")
    }));
    assert_selects_owner(&recipe, "fsl-command", "dependency_handoff");
    assert!(!recipe
        .selectors
        .iter()
        .any(|item| item.package == "fsl-probability-check"));
}

#[test]
fn probability_check_tool_changes_route_to_the_tool_package() {
    let modules = probability_check_modules();
    let module = plan(
        workspace_root(),
        &["tools/fsl-probability-check/tests/it/cyclic_mdp.rs"],
    );
    assert_eq!(
        module
            .selectors
            .iter()
            .filter(|item| item.package == "fsl-probability-check")
            .collect::<Vec<_>>(),
        vec![&integration_selector(
            "fsl-probability-check",
            "it",
            "cyclic_mdp"
        )]
    );
    assert!(!module
        .selectors
        .iter()
        .any(|item| item.package == "filament-spec-language"));
    for path in [
        "tools/fsl-probability-check/tests/it/main.rs",
        "tools/fsl-probability-check/src/launcher.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(runs_modules(&recipe, &modules), "{path}");
        assert!(
            !recipe
                .notes
                .iter()
                .any(|note| note.contains("no targeted cargo tests")),
            "{path}"
        );
    }
}

#[test]
fn the_file_set_that_broke_the_checker_routes_to_it() {
    let modules = probability_check_modules();
    let recipe = plan(
        workspace_root(),
        &[
            "tools/fsl-probability-check/tests/it/bounded.rs",
            "fsl-semantics-check/src/check/mod.rs",
            "fsl-semantics-check/src/check/probabilistic/model.rs",
        ],
    );
    assert!(runs_modules(&recipe, &modules));
}

#[test]
fn exact_and_shared_analyze_paths_include_consumer_integration_filters() {
    for path in [
        "fsl-analyze/src/analyze/exact.rs",
        "fsl-analyze/src/analyze/exact/nested.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert_selects_owner(&recipe, "fsl-analyze", "probabilistic");
        assert_selects_owner(&recipe, "fsl-analyze", "timed_");
    }
    let recipe = plan(workspace_root(), &["fsl-analyze/src/provider.rs"]);
    for filter in ["monitor_", "timed_", "hyper", "probabilistic"] {
        assert_selects_owner(&recipe, "fsl-analyze", filter);
    }
    for path in [
        "fsl-engine-zone/src/zone_check/divergence.rs",
        "fsl-engine-zone/src/zone_check.rs",
        "fsl-analyze/src/zone_check.rs",
    ] {
        let zone = plan(workspace_root(), &[path]);
        for filter in ["timed_", "timed_within_200", "timed_within_201"] {
            assert_selects_owner(&zone, "fsl-analyze", filter);
        }
    }
    for name in [
        "zone_search::timed_within_200_preserves_divergence_certificate_and_zone_count",
        "zone_search::timed_within_201_preserves_divergence_certificate_and_zone_count",
    ] {
        assert_eq!(
            integration_targets_for_exact_filter(workspace_root(), "fsl-analyze", name)
                .expect("the original divergence/horizon case remains registered"),
            ["it_zone"],
        );
    }
}

#[test]
fn request_and_analyze_roots_run_the_source_and_package_parity_modules() {
    for path in [
        "fsl-analyze/src/analyze/request.rs",
        "fsl-analyze/src/analyze.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        for filter in [
            "analyze_package_selection",
            "analyze_request_wire",
            "analyze_package_provider",
            "monitor_",
            "probabilistic",
        ] {
            assert_selects_owner(&recipe, "fsl-analyze", filter);
        }
    }
    let other = plan(workspace_root(), &["fsl-analyze/src/provider.rs"]);
    assert!(!integration_runs(&other, "fsl-analyze")
        .iter()
        .any(|(_, filter)| filter == "analyze_request_wire"));
}

#[test]
fn document_settlement_and_package_route_run_the_composition_parity_module() {
    for path in [
        "fsl-analyze/src/analyze/document.rs",
        "fsl-analyze/src/analyze/document/package_run.rs",
        "fsl-analyze/src/analyze/document/composition_item.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        for filter in [
            "analyze_composition_cli",
            "analyze_package_selection",
            "analyze_request_wire",
            "analyze_package_provider",
            "monitor_",
            "timed_",
            "hyper",
            "probabilistic",
        ] {
            assert_selects_owner(&recipe, "fsl-analyze", filter);
        }
    }
}

#[test]
fn a_changed_integration_module_runs_that_module() {
    let recipe = plan(
        workspace_root(),
        &[
            "fsl-analyze/tests/it/analyze_composition_cli.rs",
            "tests/it/bare_package.rs",
        ],
    );
    assert_selects_owner(&recipe, "fsl-analyze", "analyze_composition_cli");
    assert_selects_owner(&recipe, "filament-spec-language", "bare_package");
}

#[test]
fn churn_regression_paths_select_their_exact_tagged_guards() {
    assert!(
        integration_targets_for_filter(
            workspace_root(),
            "fsl-analyze",
            "echo_cycle_keys_preserve_read_delivery_labels",
        )
        .is_ok(),
        "non-exact integration filters retain substring matching"
    );
    assert!(
        integration_targets_for_exact_filter(
            workspace_root(),
            "fsl-analyze",
            "echo_cycle_keys_preserve_read_delivery_labels",
        )
        .is_err(),
        "an exact integration filter must reject a substring-only match"
    );
    let replay = plan(workspace_root(), &["fsl-replay/src/lib.rs"]);
    assert!(replay.selectors.iter().any(|selector| {
        selector.package == "arch-lint"
            && selector.target == TestTarget::Library
            && selector.filter.as_deref()
                == Some("canonical_types::tests::replay_origin_reexport_names_exact_owner_path")
            && selector.exact
    }));
    assert!(integration_runs(&replay, "fsl-command").contains(&pair("it", "dependency_handoff")));

    let exact = plan(workspace_root(), &["fsl-analyze/src/analyze/exact.rs"]);
    assert!(exact.selectors.iter().any(|selector| {
        selector.package == "fsl-probability-check"
            && selector.target == TestTarget::Integration("it".to_owned())
            && selector.filter.as_deref()
                == Some("certificate_kinds::value_bounds_certificates_are_accepted")
            && selector.exact
    }));

    let model = plan(workspace_root(), &["fsl-eval/src/simulation/model.rs"]);
    assert!(model.selectors.iter().any(|selector| {
        selector.package == "fsl-analyze"
            && selector.target == TestTarget::Integration("it_protocol".to_owned())
            && selector.filter.as_deref()
                == Some("protocol_bounded_lasso::echo_cycle_keys_preserve_read_delivery_labels_and_pair_unread_steps")
            && selector.exact
    }));
    for filter in [
        "protocol_bounded_lasso",
        "race_freedom",
        "native_correlation",
    ] {
        assert!(model
            .selectors
            .iter()
            .any(|selector| selector.package == "fsl-analyze"
                && selector.filter.as_deref() == Some(filter)));
    }
}

/// The `(target, filter)` pairs a recipe runs for `package`'s integration
/// tests.
fn integration_runs(recipe: &Recipe, package: &str) -> Vec<(String, String)> {
    recipe
        .selectors
        .iter()
        .filter(|item| item.package == package)
        .filter_map(|item| match (&item.target, &item.filter) {
            (TestTarget::Integration(target), Some(filter)) => {
                Some((target.clone(), filter.clone()))
            }
            _ => None,
        })
        .collect()
}

fn pair(target: &str, filter: &str) -> (String, String) {
    (target.to_owned(), filter.to_owned())
}

fn write_files(root: &Path, files: &[(&str, &str)]) {
    for (path, source) in files {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("a parent directory")).expect("directories");
        fs::write(path, source).expect("fixture file");
    }
}

#[test]
fn a_changed_nested_module_file_runs_in_the_binary_that_declares_it() {
    let recipe = plan(
        workspace_root(),
        &["fsl-analyze/tests/it/weak_memory/replay_boundary_cases.rs"],
    );
    assert!(integration_runs(&recipe, "fsl-analyze")
        .contains(&pair("it_refinement", "weak_memory::replay_boundary_cases")));
}

#[test]
fn a_changed_helper_only_module_runs_every_module_of_each_binary_that_declares_it() {
    let recipe = plan(
        workspace_root(),
        &["fsl-analyze/tests/it/liveness_support.rs"],
    );
    let runs = integration_runs(&recipe, "fsl-analyze");
    for expected in [
        pair("it_model_check", "component_certificate"),
        pair("it_model_check", "liveness"),
        pair("it_probabilistic", "bounded_closure"),
    ] {
        assert!(runs.contains(&expected), "{expected:?}");
    }
    assert!(runs.iter().all(|(_, filter)| filter != "liveness_support"));
    assert!(runs
        .iter()
        .all(|(target, _)| target != "it_probabilistic_product"));

    let recipe = plan(
        workspace_root(),
        &["fsl-analyze/tests/it/exact_probabilistic.rs"],
    );
    assert_eq!(
        integration_runs(&recipe, "fsl-analyze"),
        [pair("it_probabilistic_product", "exact_probabilistic")]
    );
    assert_eq!(
        integration_targets_for_exact_filter(
            workspace_root(),
            "fsl-analyze",
            "exact_probabilistic::a_live_storage_bound_refuses_below_the_bytes_the_product_retains",
        )
        .expect("the product budget control has one target"),
        ["it_probabilistic_product"]
    );

    let recipe = plan(workspace_root(), &["fsl-analyze/tests/it/prob_world.rs"]);
    let runs = integration_runs(&recipe, "fsl-analyze");
    for expected in [
        pair("it_probabilistic", "bounded_closure"),
        pair("it_probabilistic_product", "exact_probabilistic"),
    ] {
        assert!(runs.contains(&expected), "{expected:?}");
    }

    // The two refinement binaries declare this one.
    let recipe = plan(
        workspace_root(),
        &["fsl-analyze/tests/it/refinement_liveness_support.rs"],
    );
    let runs = integration_runs(&recipe, "fsl-analyze");
    assert!(runs.contains(&pair("it_refinement", "refinement_liveness")));
    assert!(runs.contains(&pair("it_refinement", "refinement_certificate")));
    assert!(runs.contains(&pair("it_refinement_cx1", "refinement_liveness_cx1")));
}

#[test]
fn a_consumer_filter_selects_exactly_the_binaries_holding_a_matching_test() {
    let workspace = filter_workspace();
    let runs = |path: &str| integration_runs(&plan(workspace.path(), &[path]), "fsl-analyze");
    assert_eq!(
        runs("fsl-analyze/src/provider.rs"),
        [
            pair("it", "hyper"),
            pair("it", "monitor_"),
            pair("it_model_check", "timed_"),
            pair("it_monitor_protocol", "monitor_"),
            pair("it_monitor_protocol", "timed_"),
            pair("it_probabilistic", "hyper"),
            pair("it_probabilistic", "probabilistic"),
        ]
    );
    assert_eq!(
        runs("fsl-eval/src/simulation/reach.rs"),
        [
            pair("it", "race_freedom"),
            pair("it_model_check", "native_correlation"),
            pair("it_model_check", "protocol_bounded_lasso"),
            pair("it_refinement", "race_freedom"),
        ]
    );
    assert_eq!(
        runs("fsl-analyze/tests/it/helper.rs"),
        [
            pair("it_probabilistic", "measure"),
            pair("it_refinement", "races"),
        ]
    );
}

#[test]
fn a_root_shared_file_runs_every_module_of_each_binary_that_declares_it() {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            (
                "tests/it/main.rs",
                "mod language;\n#[path = \"../support/mod.rs\"]\nmod support;\n",
            ),
            ("tests/it/language.rs", "#[test]\nfn words() {}\n"),
            ("tests/support/mod.rs", "mod child;\n"),
            ("tests/support/child.rs", "pub(crate) fn fixture() {}\n"),
            ("tests/support/shared.rs", "pub(crate) fn fixture() {}\n"),
            ("tests/fixtures/data.native", "package data\n"),
            (
                "fsl-analyze/tests/it/refinement.rs",
                "#[path = \"../../../tests/support/shared.rs\"]\nmod shared;\nmod refined;\n",
            ),
            (
                "fsl-analyze/tests/it/refined.rs",
                "#[test]\nfn refines() {}\n",
            ),
            ("fsl-analyze/tests/it/probabilistic.rs", "mod measure;\n"),
            (
                "fsl-analyze/tests/it/measure.rs",
                "#[test]\nfn measures() {}\n",
            ),
            (
                "fsl-replay/tests/it/main.rs",
                "#[path = \"../../../tests/support/shared.rs\"]\nmod shared;\nmod replayed;\n",
            ),
            (
                "fsl-replay/tests/it/replayed.rs",
                "#[test]\nfn replays() {}\n",
            ),
        ],
    );
    let shared = plan(workspace.path(), &["tests/support/shared.rs"]);
    assert_eq!(
        displays(&shared),
        [
            "cargo test --locked -p fsl-analyze --test it_refinement -- refined",
            "cargo test --locked -p fsl-replay --test it -- replayed",
        ]
    );
    assert!(shared.notes.is_empty());

    // Declared through the root binary's `support` module.
    let root_modules = ["cargo test --locked -p filament-spec-language --test it -- language"];
    let child = plan(workspace.path(), &["tests/support/child.rs"]);
    assert_eq!(displays(&child), root_modules);
    assert!(child.notes.is_empty());

    // Unattributed files and deleted files cannot produce a partial green
    // recipe.
    for path in ["tests/fixtures/data.native", "tests/support/deleted.rs"] {
        assert!(
            plan_paths(workspace.path(), &[path.to_owned()]).is_err(),
            "{path}"
        );
    }
}

#[test]
fn a_root_shared_file_included_by_a_library_test_does_not_fall_back_to_root_only() {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            ("tests/it/main.rs", "mod language;\n"),
            ("tests/it/language.rs", "#[test]\nfn words() {}\n"),
            ("tests/support/shared.rs", "#[test]\nfn fixture_test() {}\n"),
            (
                "fsl-analyze/src/lib.rs",
                "#[cfg(test)]\n#[path = \"../../tests/support/shared.rs\"]\nmod shared;\n",
            ),
            ("fsl-analyze/tests/it/main.rs", "#[test]\nfn analyze() {}\n"),
        ],
    );

    let recipe = plan(workspace.path(), &["tests/support/shared.rs"]);

    assert!(
        recipe.selectors.iter().any(|selector| {
            selector.package == "fsl-analyze" && selector.target == TestTarget::Library
        }),
        "a root shared file included by a crate's library tests must select those tests"
    );
}

#[test]
fn analyzer_library_test_helpers_select_the_library_target() {
    let recipe = plan(workspace_root(), &["fsl-analyze/tests/support/counter.rs"]);

    assert!(recipe.selectors.iter().any(|selector| {
        selector.package == "fsl-analyze" && selector.target == TestTarget::Library
    }));
}

#[test]
fn semantics_support_helpers_select_cross_crate_declaring_binaries() {
    let recipe = plan(
        workspace_root(),
        &["fsl-semantics/tests/support/tc235_k2.rs"],
    );

    assert!(
        integration_runs(&recipe, "fsl-eval")
            .iter()
            .any(|(target, filter)| {
                target == "it_protocol" && filter.contains("witnessed_environment")
            }),
        "the fsl-eval binary that imports this helper must run: {}",
        displays(&recipe).join("\n")
    );
}

#[test]
fn a_support_file_declared_by_an_auto_discovered_test_target_selects_that_target() {
    for path in [
        "fsl-semantics/tests/support/tc1070.rs",
        "fsl-semantics/tests/support/variant_fields.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);

        assert!(
            recipe.selectors.contains(&TestSelector {
                package: "filament-spec-language".to_owned(),
                target: TestTarget::Integration("it".to_owned()),
                filter: Some("package_facade".to_owned()),
                exact: false,
                skip: Vec::new(),
                timed: false,
                include_ignored: false,
                threads: None,
                no_match_is_note: false,
                features: Vec::new(),
            }),
            "tests/it/package_facade/checked_term_protocol_rows.rs declares {path}: {}",
            displays(&recipe).join("\n")
        );
    }
    // A shared file declared inside a module runs that whole top-level
    // module, whose other tests use its items.
    let recipe = plan(workspace_root(), &["fsl-semantics/tests/support/tc1070.rs"]);
    let runs = integration_runs(&recipe, "fsl-eval");
    assert!(
        runs.contains(&pair("it_protocol", "protocol_over")),
        "{runs:?}"
    );
    assert!(
        !runs.contains(&pair("it_protocol", "protocol_over::tc1070")),
        "{runs:?}"
    );
}

#[test]
fn a_shared_module_selects_every_cargo_test_target_that_declares_it() {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            ("fsl-b/tests/support/helper.rs", "pub(crate) fn fixture() {}\n"),
            ("fsl-a/tests/it/main.rs", "mod walked;\n"),
            (
                "fsl-a/tests/it/walked.rs",
                "#[path = \"../../../fsl-b/tests/support/helper.rs\"]\nmod helper;\n#[test]\nfn walked() {}\n",
            ),
            (
                "fsl-a/tests/rows.rs",
                "#[path = \"../../fsl-b/tests/support/helper.rs\"]\nmod helper;\n#[test]\nfn row() {}\n",
            ),
            (
                "fsl-a/tests/grouped.rs",
                "#[path = \"../../fsl-b/tests/support/helper.rs\"]\nmod helper;\nmod cases;\n",
            ),
            ("fsl-a/tests/cases.rs", "#[test]\nfn case() {}\n"),
            ("fsl-a/tests/unrelated.rs", "#[test]\nfn unrelated() {}\n"),
            (
                "tools/checker/src/lib.rs",
                "#[cfg(test)]\n#[path = \"../../../fsl-b/tests/support/helper.rs\"]\nmod helper;\n",
            ),
        ],
    );
    let target = |package: &str, target: TestTarget, root: &str| TargetRoot {
        package: package.to_owned(),
        target,
        root: root.to_owned(),
        manifest_dir: fixture_manifest_dir(root),
    };
    let integration = |name: &str| TestTarget::Integration(name.to_owned());
    seed_targets(
        workspace.path(),
        vec![
            target("fsl-a", integration("it"), "fsl-a/tests/it/main.rs"),
            target("fsl-a", integration("rows"), "fsl-a/tests/rows.rs"),
            target("fsl-a", integration("grouped"), "fsl-a/tests/grouped.rs"),
            target("fsl-a", integration("cases"), "fsl-a/tests/cases.rs"),
            target(
                "fsl-a",
                integration("unrelated"),
                "fsl-a/tests/unrelated.rs",
            ),
            target("checker", TestTarget::Library, "tools/checker/src/lib.rs"),
        ],
    );

    let recipe = plan(workspace.path(), &["fsl-b/tests/support/helper.rs"]);

    assert_eq!(
        displays(&recipe),
        [
            "cargo test --locked -p checker --lib",
            "cargo test --locked -p fsl-a --test grouped -- cases",
            "cargo test --locked -p fsl-a --test it -- walked",
            "cargo test --locked -p fsl-a --test rows",
        ]
    );
    assert!(recipe.notes.is_empty(), "{:?}", recipe.notes);
}

#[test]
fn cargo_metadata_lists_library_and_test_target_roots_relative_to_the_workspace() {
    let metadata: driver::Metadata = serde_json::from_value(serde_json::json!({
        "workspace_root": "/workspace",
        "packages": [
            {
                "name": "fsl-package",
                "manifest_path": "/workspace/fsl-package/Cargo.toml",
                "dependencies": [],
                "targets": [
                    {"name": "fsl_package", "kind": ["lib"], "src_path": "/workspace/fsl-package/src/lib.rs"},
                    {"name": "it", "kind": ["test"], "src_path": "/workspace/fsl-package/tests/it/main.rs"},
                    {"name": "checked_term_protocol_rows", "kind": ["test"], "src_path": "/workspace/fsl-package/tests/checked_term_protocol_rows.rs"}
                ]
            },
            {
                "name": "fsl-probability-check",
                "manifest_path": "/workspace/tools/fsl-probability-check/Cargo.toml",
                "dependencies": [],
                "targets": [
                    {"name": "fsl_probability_check", "kind": ["lib"], "src_path": "/workspace/tools/fsl-probability-check/src/lib.rs"},
                    {"name": "fsl-probability-check", "kind": ["bin"], "src_path": "/workspace/tools/fsl-probability-check/src/launcher.rs"}
                ]
            }
        ]
    }))
    .expect("Cargo metadata fixture");

    let roots = target_roots(&metadata).expect("target roots");

    let target = |package: &str, target: TestTarget, root: &str| TargetRoot {
        package: package.to_owned(),
        target,
        root: root.to_owned(),
        manifest_dir: fixture_manifest_dir(root),
    };
    assert_eq!(
        roots,
        [
            target("fsl-package", TestTarget::Library, "fsl-package/src/lib.rs"),
            target(
                "fsl-package",
                TestTarget::Integration("it".to_owned()),
                "fsl-package/tests/it/main.rs"
            ),
            target(
                "fsl-package",
                TestTarget::Integration("checked_term_protocol_rows".to_owned()),
                "fsl-package/tests/checked_term_protocol_rows.rs"
            ),
            target(
                "fsl-probability-check",
                TestTarget::Library,
                "tools/fsl-probability-check/src/lib.rs"
            ),
        ]
    );

    let outside: driver::Metadata = serde_json::from_value(serde_json::json!({
        "workspace_root": "/workspace",
        "packages": [{
            "name": "elsewhere",
            "manifest_path": "/elsewhere/Cargo.toml",
            "dependencies": [],
            "targets": [{"name": "elsewhere", "kind": ["lib"], "src_path": "/elsewhere/src/lib.rs"}]
        }]
    }))
    .expect("Cargo metadata fixture");
    assert!(target_roots(&outside).is_err());
}

#[test]
fn an_xtask_fixture_also_selects_each_xtask_integration_target_that_names_it() {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            ("xtask/tests/fixtures/report.json", "{}\n"),
            ("xtask/tests/fixtures/other.json", "{}\n"),
            ("xtask/tests/reads.rs", "mod cases;\n"),
            (
                "xtask/tests/cases.rs",
                "#[test]\nfn reads() {\n    let _ = include_bytes!(\"fixtures/report.json\");\n}\n",
            ),
            ("xtask/tests/ignores.rs", "#[test]\nfn ignores() {}\n"),
        ],
    );
    let integration = |name: &str, root: &str| TargetRoot {
        package: "xtask".to_owned(),
        target: TestTarget::Integration(name.to_owned()),
        root: root.to_owned(),
        manifest_dir: "xtask".to_owned(),
    };
    seed_targets(
        workspace.path(),
        vec![
            integration("reads", "xtask/tests/reads.rs"),
            integration("ignores", "xtask/tests/ignores.rs"),
        ],
    );

    assert_eq!(
        displays(&plan(
            workspace.path(),
            &["xtask/tests/fixtures/report.json"]
        )),
        [
            "cargo test --locked -p fsl-conformance --test it -- catalog_coverage",
            "cargo test --locked -p xtask --lib",
            "cargo test --locked -p xtask --test reads -- cases",
        ]
    );
    assert_eq!(
        displays(&plan(
            workspace.path(),
            &["xtask/tests/fixtures/other.json"]
        )),
        [
            "cargo test --locked -p fsl-conformance --test it -- catalog_coverage",
            "cargo test --locked -p xtask --lib",
        ]
    );
}

#[test]
fn a_crate_fixture_that_is_no_module_runs_every_integration_module_of_its_crate() {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            ("fsl-x/tests/it/main.rs", "mod alpha;\nmod beta;\n"),
            ("fsl-x/tests/it/alpha.rs", "#[test]\nfn first() {}\n"),
            ("fsl-x/tests/it/beta.rs", "#[test]\nfn second() {}\n"),
            ("fsl-x/tests/fixtures/model.json", "{}\n"),
            ("fsl-x/tests/fixtures/attempt.rs", "fn attempt() {}\n"),
            (
                "fsl-x/src/lib.rs",
                "#[cfg(test)]\nmod tests {\n    include!(\"../tests/fixtures/attempt.rs\");\n}\n",
            ),
        ],
    );
    let data = plan(workspace.path(), &["fsl-x/tests/fixtures/model.json"]);
    assert_eq!(
        displays(&data),
        [
            "cargo test --locked -p fsl-conformance --test it -- catalog_coverage",
            "cargo test --locked -p fsl-x --lib",
            "cargo test --locked -p fsl-x --test it -- alpha",
            "cargo test --locked -p fsl-x --test it -- beta",
        ]
    );
    assert!(
        data.notes
            .iter()
            .any(|note| note.contains("fsl-x/tests/fixtures/model.json")),
        "{:?}",
        data.notes
    );

    // The library's tests include this one.
    let included = plan(workspace.path(), &["fsl-x/tests/fixtures/attempt.rs"]);
    assert_eq!(displays(&included), ["cargo test --locked -p fsl-x --lib"]);
    assert!(included.notes.is_empty(), "{:?}", included.notes);
}

#[test]
fn a_root_fixture_package_file_runs_that_package_s_tests() {
    for (path, expected) in [
        (
            "tests/fixtures/facade-contract-consumer/tests/it/main.rs",
            "cargo test --locked -p facade-contract-consumer --test it",
        ),
        (
            "tests/fixtures/facade-contract-consumer/tests/it/main.rs",
            "cargo test --locked -p xtask --test facade_gate",
        ),
        (
            "tests/fixtures/facade-contract-consumer/tests/it/protocol.rs",
            "cargo test --locked -p facade-contract-consumer --test it",
        ),
        (
            "tests/fixtures/facade-contract-consumer/src/lib.rs",
            "cargo test --locked -p xtask --test facade_gate",
        ),
        (
            "tests/fixtures/hyper-query-consumer/src/lib.rs",
            "cargo test --locked -p hyper-query-consumer --lib",
        ),
        (
            "tests/fixtures/checked-closure-consumer/Cargo.toml",
            "cargo test --locked -p checked-closure-consumer --lib",
        ),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(
            displays(&recipe).contains(&expected.to_owned()),
            "{path}:\n{}",
            displays(&recipe).join("\n")
        );
    }
    let untested = plan(
        workspace_root(),
        &["tests/fixtures/smt-proof-consumer/src/lib.rs"],
    );
    assert!(
        untested
            .notes
            .iter()
            .any(|note| note.starts_with("smt-proof-consumer holds no test")),
        "{:?}",
        untested.notes
    );
}

#[test]
fn live_included_and_named_fixtures_select_their_readers() {
    let library = |package: &str| format!("cargo test --locked -p {package} --lib");
    let module = |package: &str, target: &str, module: &str| {
        format!("cargo test --locked -p {package} --test {target} -- {module}")
    };
    for (path, readers) in [
        (
            "fsl-analyze/tests/fixtures/rover/rover.semantic-ir.json",
            vec![module(
                "fsl-analyze",
                "it_probabilistic",
                "bounded_successors",
            )],
        ),
        (
            "fsl-semantics-check/tests/fixtures/protocol_obligations.rs",
            vec![library("fsl-semantics-check")],
        ),
        (
            "fsl-semantics-check/tests/fixtures/protocol_attempt.rs",
            vec![
                library("fsl-semantics-check"),
                module("filament-spec-language", "it", "formatter_identity"),
            ],
        ),
        (
            "fsl-semantics/tests/fixtures/orders_model.rs",
            vec![library("fsl-package-write")],
        ),
        (
            "fsl-command/tests/fixtures/monitor-golden/FR-644-AC-2.jsonl",
            vec![
                library("fsl-command"),
                module("fsl-command", "it", "wire_schema"),
            ],
        ),
        (
            "fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json",
            vec![module(
                "fsl-analyze",
                "it_package",
                "package_recommendation_bridge",
            )],
        ),
        (
            "tools/fsl-probability-check/tests/fixtures/link.native",
            vec![
                library("fsl-analyze"),
                module("fsl-replay", "it", "probability_certificate"),
                module(
                    "fsl-analyze",
                    "it_probabilistic",
                    "package_probabilistic_parity",
                ),
            ],
        ),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        let selected = displays(&recipe);
        if path.ends_with(".json") || path.ends_with(".native") {
            let sweep = module("fsl-conformance", "it", "catalog_coverage");
            assert!(
                selected.contains(&sweep),
                "{path}: the catalog sweep reads every .json and .native file:\n{}",
                selected.join("\n")
            );
        }
        for reader in readers {
            assert!(
                selected.contains(&reader),
                "{path} is read by `{reader}`:\n{}",
                selected.join("\n")
            );
        }
        assert!(recipe.notes.is_empty(), "{path}: {:?}", recipe.notes);
    }
}

#[test]
fn fsl_bench_integration_root_uses_its_declared_target_and_feature() {
    let recipe = plan(workspace_root(), &["fsl-bench/tests/it/main.rs"]);

    let selector = recipe
        .selectors
        .iter()
        .find(|selector| selector.package == "fsl-bench")
        .expect("fsl-bench selector");
    assert_eq!(
        selector.target,
        TestTarget::Integration("property_generators".to_owned())
    );
    let metadata: driver::Metadata = serde_json::from_value(serde_json::json!({
        "packages": [{
            "name": "fsl-bench",
            "manifest_path": "/workspace/fsl-bench/Cargo.toml",
            "dependencies": [],
            "targets": [{
                "name": "property_generators",
                "kind": ["test"],
                "src_path": "/workspace/fsl-bench/tests/it/main.rs",
                "required-features": ["property-generators"]
            }]
        }]
    }))
    .expect("Cargo metadata fixture");
    let mut selector = selector.clone();
    selector.features = target_required_features(&metadata, "fsl-bench", &selector.target);
    assert_eq!(
        selector.command(false).join(" "),
        "test --locked -p fsl-bench --features property-generators --test property_generators -- generators"
    );
}

#[test]
fn qualification_adapter_tests_run_as_one_bounded_target() {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            (
                "xtask/src/lib.rs",
                "#[cfg(test)] mod tests { #[test] fn example() {} }\n",
            ),
            (
                "xtask/tests/qualification_adapters.rs",
                "#[test]\nfn one() {}\n#[test]\nfn two() {}\n",
            ),
        ],
    );

    let recipe = plan(workspace.path(), &["xtask/tests/qualification_adapters.rs"]);

    assert_eq!(recipe.selectors.len(), 1);
    let selector = recipe.selectors.iter().next().expect("target selector");
    assert_eq!(selector.package, "xtask");
    assert_eq!(
        selector.target,
        TestTarget::Integration("qualification_adapters".to_owned())
    );
    assert_eq!(selector.filter, None);
    assert_eq!(selector.threads, Some(2));
    assert_eq!(
        selector.command(false).join(" "),
        "test --locked -p xtask --test qualification_adapters -- --test-threads=2"
    );
}

#[test]
fn qualification_adapter_recipe_enables_test_support() {
    let path = "xtask/tests/qualification_adapters.rs";
    let recipe = plan(workspace_root(), &[path]);
    let fake = FakeRunner::new();
    let runner = MetadataRunner { inner: &fake };
    let output = run_with_verified_main(
        workspace_root(),
        &[OsString::from(path)],
        &runner,
        recipe,
        MainCheck {
            head: "h".to_owned(),
            main: "m".to_owned(),
            merge_base: "b".to_owned(),
            overlaps: BTreeSet::new(),
        },
    )
    .expect("recipe");

    assert!(
        output.contains(
            "cargo test --locked -p xtask --features test-support --test qualification_adapters --no-run\n"
        ),
        "preflight must enable the bounded test support feature: {output}"
    );
    assert!(
        output.contains(
            "cargo test --locked -p xtask --features test-support --test qualification_adapters -- --test-threads=2\n"
        ),
        "the full target invocation must use the same test support feature: {output}"
    );
}

#[test]
fn xtask_fixture_changes_select_library_tests_without_parsing_fixtures_as_rust() {
    for path in [
        "xtask/tests/fixtures/backend-agreement-native-refuted.json",
        "xtask/tests/fixtures/ci_conformance_cargo_double.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);

        assert!(
            recipe.selectors.iter().any(|selector| {
                selector.package == "xtask" && selector.target == TestTarget::Library
            }),
            "the xtask library tests consume this fixture: {path}"
        );
    }
}

#[test]
fn a_live_root_support_file_selects_declaring_binaries_across_packages() {
    let recipe = plan(workspace_root(), &["tests/support/refinement_aux.rs"]);
    for (package, target) in [
        ("fsl-analyze", "it_refinement"),
        ("fsl-analyze", "it_refinement_cx1"),
        ("fsl-replay", "it"),
    ] {
        assert!(
            integration_runs(&recipe, package)
                .iter()
                .any(|(selected, _)| selected == target),
            "{package} --test {target}"
        );
    }
}

#[test]
fn changed_files_of_a_single_binary_package_follow_the_module_tree() {
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            ("tests/it/main.rs", "mod helper;\nmod used;\n"),
            ("tests/it/helper.rs", "pub(crate) fn fixture() {}\n"),
            (
                "tests/it/used.rs",
                "mod nested;\n#[path = \"moved_cases.rs\"]\nmod renamed;\n",
            ),
            ("tests/it/used/nested.rs", "#[test]\nfn deep() {}\n"),
            ("tests/it/moved_cases.rs", "#[test]\nfn moved() {}\n"),
            ("tests/it/orphan.rs", "#[test]\nfn never_built() {}\n"),
        ],
    );
    let runs =
        |path: &str| integration_runs(&plan(workspace.path(), &[path]), "filament-spec-language");
    assert_eq!(runs("tests/it/helper.rs"), [pair("it", "used")]);
    assert_eq!(
        runs("tests/it/used/nested.rs"),
        [pair("it", "used::nested")]
    );
    assert_eq!(
        runs("tests/it/moved_cases.rs"),
        [pair("it", "used::renamed")]
    );
    let orphan = plan_paths(workspace.path(), &["tests/it/orphan.rs".to_owned()]);
    assert!(
        orphan.is_err(),
        "a file no binary declares must fail closed"
    );
}

#[test]
fn a_module_walk_is_read_once_per_root_and_never_shared_between_workspaces() {
    let names = |workspace: &Path| {
        integration_module_files(workspace, "tests/it/main.rs").map(|files| {
            files
                .iter()
                .map(|module| module.name.clone())
                .collect::<Vec<_>>()
        })
    };
    let first = tempfile::tempdir().expect("a temporary workspace");
    write_files(first.path(), &[("tests/it/main.rs", "mod words;\n")]);
    // A walk that fails is made again.
    assert!(names(first.path()).is_err());
    write_files(first.path(), &[("tests/it/words.rs", "")]);
    assert_eq!(names(first.path()).expect("a walk"), ["words"]);

    let second = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        second.path(),
        &[
            ("tests/it/main.rs", "mod numbers;\n"),
            ("tests/it/numbers.rs", ""),
        ],
    );
    assert_eq!(names(second.path()).expect("a walk"), ["numbers"]);

    let walk = || integration_module_files(first.path(), "tests/it/main.rs").expect("a walk");
    let cached = walk();
    fs::remove_file(first.path().join("tests/it/words.rs")).expect("remove a module");
    assert!(Arc::ptr_eq(&cached, &walk()), "the root was parsed again");
}

#[test]
#[trace("FR-356-AC-10")]
fn a_path_module_file_uses_its_named_directory_for_nested_modules() {
    let root = root_walk(workspace_root(), "fsl-conformance/tests/it/main.rs")
        .expect("the conformance target's shared replay fixture resolves its modules");
    assert!(root.files.iter().any(|module| {
        module
            .path
            .ends_with("fsl-replay/tests/it/vault_world/tp4/false_claim.rs")
    }));
}

#[test]
fn a_selection_that_would_match_no_test_fails_closed() {
    for package in ["fsl-analyze", "fsl-command", "filament-spec-language"] {
        assert!(
            integration_targets_for_filter(workspace_root(), package, "no_such_test_name").is_err(),
            "{package}"
        );
    }
    let workspace = tempfile::tempdir().expect("a temporary workspace");
    write_files(
        workspace.path(),
        &[
            ("tests/it/main.rs", "mod helper;\n"),
            ("tests/it/helper.rs", "pub(crate) fn fixture() {}\n"),
        ],
    );
    seed_fixture_targets(workspace.path());
    let helper = plan_paths(workspace.path(), &["tests/it/helper.rs".to_owned()]);
    assert!(
        helper.is_err(),
        "a binary with no test cannot cover a helper"
    );
}

#[test]
fn every_table_filter_matches_a_test() {
    let mut checked = 0;
    for table in RULES
        .iter()
        .flat_map(|rule| rule.it_filters)
        .chain(EMIT_CONSUMERS)
        .chain(TIMED_CONSUMER)
    {
        match table.rule {
            ItRule::Fixed(filter) => {
                integration_targets_for_filter(workspace_root(), table.package, filter)
                    .unwrap_or_else(|error| panic!("{}: {error}", table.package));
            }
            ItRule::Exact(filter) => {
                integration_targets_for_exact_filter(workspace_root(), table.package, filter)
                    .unwrap_or_else(|error| panic!("{}: {error}", table.package));
            }
            ItRule::LibraryExact(filter) => {
                add_library_exact(
                    workspace_root(),
                    &mut Recipe::default(),
                    table.package,
                    filter,
                )
                .unwrap_or_else(|error| panic!("{}: {error}", table.package));
            }
            ItRule::ChangedModule | ItRule::AllModules(_) => continue,
        }
        checked += 1;
    }
    assert!(checked > 0);
}

#[test]
fn the_isolated_cx1_module_and_root_select_the_cx1_binary() {
    for path in [
        "fsl-analyze/tests/it/refinement_liveness_cx1.rs",
        "fsl-analyze/tests/it_refinement_cx1.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(
            recipe.selectors.iter().any(|selector| {
                selector.package == "fsl-analyze"
                    && selector.target == TestTarget::Integration("it_refinement_cx1".to_owned())
                    && selector.filter.as_deref() == Some("refinement_liveness_cx1")
            }),
            "{path} must run fsl-analyze --test it_refinement_cx1"
        );
    }
}

#[test]
fn emitter_is_serial_skips_heavy_tests_and_splits_them_as_timed_controls() {
    let recipe = plan(workspace_root(), &["fsl-package-write/src/emit.rs"]);
    let emit = recipe
        .selectors
        .iter()
        .find(|item| item.package == "fsl-package-write" && item.filter.as_deref() == Some("emit"))
        .expect("emit filter");
    assert_eq!(emit.threads, Some(1));
    assert_eq!(
        emit.skip,
        EMIT_SKIP
            .iter()
            .map(|item| item.to_string())
            .collect::<Vec<_>>()
    );
    assert!(recipe
        .selectors
        .iter()
        .any(|item| item.package == "fsl-replay-engine"
            && item.filter.as_deref()
                == Some("tc_736_a_100000_term_source_and_list_replay_to_the_proving_verdict")
            && item.timed));
    assert!(recipe.selectors.iter().any(|item| {
        item.package == "fsl-package-write"
            && item.filter.as_deref() == Some(LARGE_FAMILIES_FILTER)
            && item.exact
            && item.timed
    }));
    for selector in &recipe.selectors {
        let filter = selector.filter.as_deref().expect("named emission control");
        let target = workspace_targets(workspace_root())
            .expect("workspace target registration")
            .iter()
            .find(|target| target.package == selector.package && target.target == selector.target)
            .cloned()
            .expect("registered emission-control owner");
        let walk = root_walk(workspace_root(), &target.root).expect("emission-control source tree");
        let matches = walk
            .tests
            .iter()
            .filter(|test| {
                (if selector.exact {
                    test.as_str() == filter
                } else {
                    test.contains(filter)
                }) && !selector.skip.iter().any(|skip| test.contains(skip))
            })
            .count();
        assert!(
            matches > 0,
            "{} must select native tests",
            selector.display()
        );
        if selector.timed {
            assert_eq!(
                matches,
                1,
                "{} must select its native test",
                selector.display()
            );
        }
        eprintln!(
            "source registration: {matches} test(s): {}",
            selector.display()
        );
        assert!(!selector.no_match_is_note);
    }
    assert!(recipe
        .selectors
        .iter()
        .filter(|item| item.timed)
        .all(|item| item.threads == Some(1)));
}

#[test]
fn command_paths_include_local_modules_and_forms_spans_selects_its_module() {
    let command = plan(workspace_root(), &["fsl-command/src/command/items.rs"]);
    assert!(command.selectors.iter().any(|item| {
        item.package == "fsl-command"
            && item.target == TestTarget::Library
            && item.filter.as_deref() == Some("command::items::")
            && item.no_match_is_note
    }));
    assert!(command.selectors.iter().any(|item| {
        item.package == "fsl-command" && item.filter.as_deref() == Some("run_requirement_items")
    }));
    let spans = plan(workspace_root(), &["fsl-forms/src/spans.rs"]);
    assert!(spans.selectors.iter().any(|item| {
        item.package == "fsl-forms"
            && item.target == TestTarget::Library
            && item.filter.as_deref() == Some("spans::")
    }));
    assert!(spans
        .selectors
        .iter()
        .any(|item| item.filter.as_deref() == Some(LARGE_EMIT_FILTER)));
}

#[test]
fn main_roots_are_checked_before_test_prefixes_and_coverage_is_table_driven() {
    for package in ["fsl-analyze", "fsl-command", "filament-spec-language"] {
        let roots = integration_roots(package);
        assert!(!roots.is_empty());
        for (_, root) in &roots {
            assert!(is_integration_root_path(workspace_root(), root), "{root}");
            assert!(
                plan(workspace_root(), &[root]).selectors.len() > 1,
                "{root}"
            );
        }
        let modules =
            top_level_integration_modules(workspace_root(), package).expect("module list");
        assert!(!modules.is_empty());
        let mut routed = 0;
        for (target, module) in modules {
            let directory = if package == "filament-spec-language" {
                "tests/it".to_owned()
            } else {
                format!("{package}/tests/it")
            };
            // A module a root loads by `#[path]` from outside `tests/it`
            // is routed by its own file's rules.
            // `it_export` loads its `check_imports` from
            // `check_imports_root.rs`, because `it` already has a file of
            // the name; the file name decides which binary a change runs.
            // The `it` binary's `bare_equality` is an alias of the
            // helpers file under `checked-handoff`; the module file
            // itself belongs to `it_handoff`.
            if (package, target.as_str(), module.as_str())
                == ("filament-spec-language", "it", "bare_equality")
            {
                continue;
            }
            let renamed = format!("{directory}/{module}_root.rs");
            let candidates = if (package, target.as_str(), module.as_str())
                == ("fsl-command", "it_export", "check_imports")
            {
                vec![renamed]
            } else {
                vec![
                    format!("{directory}/{module}.rs"),
                    format!("{directory}/{module}/mod.rs"),
                ]
            };
            let Some(path) = candidates
                .into_iter()
                .find(|path| workspace_root().join(path).is_file())
            else {
                continue;
            };
            routed += 1;
            assert!(
                matching_rule(&path).is_some(),
                "unrouted module path {path}"
            );
            let recipe = plan(workspace_root(), &[&path]);
            assert!(
                recipe.selectors.iter().any(|selector| {
                    selector.package == package
                        && selector.target == TestTarget::Integration(target.clone())
                        && selector.filter.as_deref() == Some(module.as_str())
                }),
                "{path} must route to {package} --test {target}"
            );
        }
        assert!(routed > 0, "{package}");
    }
    let analyze = plan(workspace_root(), &["fsl-analyze/tests/it/main.rs"]);
    for (target, _) in ANALYZE_IT_ROOTS {
        assert!(
            analyze.selectors.iter().any(|selector| {
                selector.package == "fsl-analyze"
                    && selector.target == TestTarget::Integration((*target).to_owned())
            }),
            "the root recipe must select fsl-analyze --test {target}"
        );
    }
}

#[test]
fn shared_run_fetches_main_and_uses_injected_preflight() {
    let runner = FakeRunner::new();
    let result = run_with_runner(
        workspace_root(),
        &[OsString::from("fsl-analyze/src/analyze/exact.rs")],
        &runner,
    )
    .expect("recipe");
    assert!(
        result.starts_with("# PR head head-sha; origin/main main-sha; merge-base merge-base-sha\n")
    );
    let calls = runner.calls.borrow();
    assert_eq!(calls[0].1[0], "fetch");
    assert!(calls
        .iter()
        .any(|(_, args)| args.first().is_some_and(|arg| arg == "merge-base")));
    let compile = result.find("--no-run").expect("compile first");
    let tests = result
        .find("\ncargo test --locked -p fsl-analyze --test it_probabilistic -- probabilistic")
        .expect("filtered test after compile");
    assert!(compile < tests);
}

#[test]
fn default_run_prints_recipe_with_only_git_and_metadata_calls() {
    let runner = FakeRunner::new();
    let result = run_with_runner(
        workspace_root(),
        &[OsString::from("fsl-analyze/src/analyze/exact.rs")],
        &runner,
    )
    .expect("print recipe");
    assert!(result
        .contains("cargo test --locked -p fsl-analyze --test it_probabilistic -- probabilistic"));
    assert!(runner
        .calls
        .borrow()
        .iter()
        .all(|(program, arguments)| program == "git"
            || arguments
                .first()
                .is_some_and(|argument| argument == "metadata")));
}

#[test]
fn preflight_flag_runs_ignored_aware_preflight_and_fails_closed() {
    let runner = FakeRunner {
        no_tests: true,
        ..FakeRunner::new()
    };
    assert!(run_with_runner(
        workspace_root(),
        &[
            OsString::from("--preflight"),
            OsString::from("fsl-analyze/src/analyze/exact.rs"),
        ],
        &runner,
    )
    .is_err());
    assert!(runner
        .calls
        .borrow()
        .iter()
        .any(|(program, args)| { program != "git" && args.contains(&"--ignored".to_owned()) }));
}

#[test]
#[trace("NFR-142-AC-9")]
fn preflight_output_is_stable_and_builds_once_per_package() {
    let runner = FakeRunner::new();
    let selector = |package: &str, filter: &str| TestSelector {
        package: package.to_owned(),
        target: TestTarget::Integration("it".to_owned()),
        filter: Some(filter.to_owned()),
        exact: false,
        skip: Vec::new(),
        timed: false,
        include_ignored: false,
        threads: None,
        no_match_is_note: false,
        features: Vec::new(),
    };
    let recipe = Recipe {
        selectors: BTreeSet::from([
            selector("fsl-analyze", "alpha"),
            selector("fsl-analyze", "beta"),
            selector("fsl-command", "command"),
        ]),
        notes: BTreeSet::new(),
    };
    let output = run_with_verified_main(
        workspace_root(),
        &[OsString::from("--preflight"), OsString::from("fixture.rs")],
        &runner,
        recipe,
        MainCheck {
            head: "fixture-head".to_owned(),
            main: "fixture-main".to_owned(),
            merge_base: "fixture-base".to_owned(),
            overlaps: BTreeSet::new(),
        },
    )
    .expect("preflight recipe");
    assert_eq!(
        output,
        concat!(
            "# PR head fixture-head; origin/main fixture-main; merge-base fixture-base\n",
            "OVERLAP: none\n",
            "VERDICT: ACCEPT (recipe paths do not overlap main changes)\n",
            "cargo test --locked -p fsl-analyze --test it --no-run\n",
            "cargo test --locked -p fsl-command --test it --no-run\n",
            "cargo test --locked -p fsl-analyze --test it -- alpha\n",
            "cargo test --locked -p fsl-analyze --test it -- beta\n",
            "cargo test --locked -p fsl-command --test it -- command\n",
            "cargo fmt --all -- --check\n",
            "cargo run --locked -p arch-lint -- string-edge --fsl .\n",
            "cargo run --locked -p arch-lint -- canonical-types --fsl .\n",
            "cargo check --locked --workspace --all-targets\n",
        )
    );
    let calls = runner.calls.borrow();
    assert_eq!(
        calls
            .iter()
            .filter(|(_, arguments)| {
                arguments.first().is_some_and(|argument| argument == "test")
                    && arguments.iter().any(|argument| argument == "--no-run")
            })
            .count(),
        2,
        "one Cargo build invocation per package, regardless of selector count"
    );
    assert_eq!(
        calls
            .iter()
            .filter(|(_, arguments)| arguments.iter().any(|argument| argument == "--list"))
            .count(),
        6,
        "each of three selectors is listed once normally and once as ignored"
    );
    for package in ["fsl-analyze", "fsl-command"] {
        let build = calls
            .iter()
            .find(|(_, arguments)| {
                arguments.first().is_some_and(|argument| argument == "test")
                    && arguments.iter().any(|argument| argument == "--no-run")
                    && arguments
                        .windows(2)
                        .any(|pair| pair[0] == "-p" && pair[1] == package)
            })
            .expect("package build invocation");
        assert_eq!(
            build
                .1
                .iter()
                .filter(|argument| *argument == "--test")
                .count(),
            1,
            "only the selected integration target is built for {package}"
        );
        assert!(!build.1.iter().any(|argument| argument == "--lib"));
    }
}

#[test]
#[trace("NFR-142-AC-9")]
fn local_module_without_tests_keeps_its_preflight_note() {
    let runner = FakeRunner {
        no_tests: true,
        ..FakeRunner::new()
    };
    let recipe = Recipe {
        selectors: BTreeSet::from([TestSelector {
            package: "fsl-analyze".to_owned(),
            target: TestTarget::Library,
            filter: Some("missing_local_module::".to_owned()),
            exact: false,
            skip: Vec::new(),
            timed: false,
            include_ignored: false,
            threads: None,
            no_match_is_note: true,
            features: Vec::new(),
        }]),
        notes: BTreeSet::new(),
    };
    let output = run_with_verified_main(
        workspace_root(),
        &[OsString::from("--preflight"), OsString::from("fixture.rs")],
        &runner,
        recipe,
        MainCheck {
            head: "fixture-head".to_owned(),
            main: "fixture-main".to_owned(),
            merge_base: "fixture-base".to_owned(),
            overlaps: BTreeSet::new(),
        },
    )
    .expect("local filter is reported as a note");
    assert_eq!(
        output,
        concat!(
            "# PR head fixture-head; origin/main fixture-main; merge-base fixture-base\n",
            "OVERLAP: none\n",
            "VERDICT: ACCEPT (recipe paths do not overlap main changes)\n",
            "cargo fmt --all -- --check\n",
            "cargo run --locked -p arch-lint -- string-edge --fsl .\n",
            "cargo run --locked -p arch-lint -- canonical-types --fsl .\n",
            "NOTE: no named tests match the local module filter Some(\"missing_local_module::\") in fsl-analyze\n",
            "cargo check --locked --workspace --all-targets\n",
        )
    );
}

#[test]
fn preflight_rejects_zero_matches_and_ignored_only_matches() {
    let mut runner = FakeRunner::new();
    runner.no_tests = true;
    assert_eq!(
        preflight(
            workspace_root(),
            &integration_selector("fsl-analyze", "it", "explicit"),
            Path::new("/fixture/fsl-analyze-it"),
            &runner
        )
        .expect("list"),
        0
    );
    runner.no_tests = false;
    runner.ignored_only = true;
    assert_eq!(
        preflight(
            workspace_root(),
            &integration_selector("fsl-analyze", "it", "explicit"),
            Path::new("/fixture/fsl-analyze-it"),
            &runner
        )
        .expect("list"),
        0
    );
}

#[test]
fn run_fails_closed_when_an_explicit_table_filter_has_no_nonignored_match() {
    let runner = FakeRunner {
        no_tests: true,
        ..FakeRunner::new()
    };
    assert!(run_with_runner(
        workspace_root(),
        &[
            OsString::from("--preflight"),
            OsString::from("fsl-analyze/src/analyze/exact.rs"),
        ],
        &runner
    )
    .is_err());
}

#[test]
fn facade_paths_select_the_check_crates_tests() {
    for (path, filter) in [
        ("fsl-semantics/src/check.rs", "check::"),
        ("fsl-semantics/src/family.rs", "family::"),
        ("fsl-semantics/src/source/mod.rs", "source::"),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(
            recipe.selectors.iter().any(|item| {
                item.package == "fsl-semantics-check"
                    && item.target == TestTarget::Library
                    && item.filter.as_deref() == Some(filter)
            }),
            "{path} {filter}"
        );
        assert!(
            integration_runs(&recipe, "fsl-analyze")
                .iter()
                .any(|(_, run)| run == "timed_"),
            "{path}"
        );
    }
}

#[test]
fn empty_unknown_manifest_fixture_deleted_and_root_paths_have_fallbacks() {
    assert!(plan_paths(workspace_root(), &[])
        .expect("empty planning")
        .selectors
        .is_empty());
    assert!(run_with_runner(workspace_root(), &[], &FakeRunner::new()).is_err());
    assert!(plan(workspace_root(), &["untracked/unknown.dat"])
        .notes
        .iter()
        .any(|note| note.contains("unknown.dat")));
    assert!(plan(workspace_root(), &["Cargo.lock"])
        .selectors
        .iter()
        .any(|item| item.filter.as_deref() == Some("monitor_")));
    assert!(plan(workspace_root(), &["fsl-eval/src/new_unknown.rs"])
        .notes
        .iter()
        .any(|note| note.contains("unknown fsl-eval")));
    assert!(plan(
        workspace_root(),
        &["fsl-semantics-check/src/new_unknown.rs"]
    )
    .notes
    .iter()
    .any(|note| note.contains("unknown fsl-semantics-check")));
    assert!(plan(workspace_root(), &["xtask/src/new_task.rs"])
        .selectors
        .iter()
        .any(|item| item.package == "xtask" && item.filter.is_some()));
    assert!(
        plan(
            workspace_root(),
            &["fsl-analyze/tests/fixtures/sample.json"]
        )
        .selectors
        .len()
            > 1
    );
    assert!(plan(workspace_root(), &["fsl-analyze/src/deleted.rs"])
        .notes
        .iter()
        .any(|note| note.contains("absent")));
    assert!(plan(workspace_root(), &["fsl-analyze/src/lib.rs"])
        .selectors
        .iter()
        .any(|item| item.filter.as_deref() == Some("monitor_")));
    assert!(plan(workspace_root(), &["src/lib.rs"])
        .selectors
        .iter()
        .any(|item| item.package == "filament-spec-language" && item.filter.is_some()));
}

#[test]
fn non_crate_paths_and_this_pr_file_list_produce_recipe() {
    let recipe = plan(
        workspace_root(),
        &[
            "README.md",
            "docs/merge-gate-recipe.md",
            "xtask/src/merge_gate_recipe.rs",
        ],
    );
    assert!(recipe.notes.iter().any(|note| note.contains("README.md")));
    assert!(recipe.selectors.iter().any(
        |item| item.package == "xtask" && item.filter.as_deref() == Some("merge_gate_recipe::")
    ));
}

#[test]
fn low_level_changes_select_named_downstream_modules() {
    let foundation = plan(workspace_root(), &["fsl-foundation/src/source_map.rs"]);
    assert!(foundation.selectors.iter().any(|item| {
        item.package == "fsl-cst" && item.target == TestTarget::Integration("it".to_owned())
    }));
    assert!(foundation.selectors.iter().any(|item| {
        item.package == "filament-spec-language"
            && item.target == TestTarget::Integration("it".to_owned())
    }));

    let source = plan(workspace_root(), &["fsl-source/src/preflight.rs"]);
    assert!(source.selectors.iter().any(|item| {
        item.package == "fsl-command" && item.target == TestTarget::Integration("it".to_owned())
    }));

    let cst = plan(workspace_root(), &["fsl-cst/src/cst.rs"]);
    assert!(cst.selectors.iter().any(|item| {
        item.package == "fsl-forms" && item.target == TestTarget::Integration("it".to_owned())
    }));

    let forms = plan(workspace_root(), &["fsl-forms/src/spans.rs"]);
    assert!(forms.selectors.iter().any(|item| {
        item.package == "fsl-semantics" && item.target == TestTarget::Integration("it".to_owned())
    }));

    let package = plan(
        workspace_root(),
        &["fsl-package-read/src/probabilistic_read.rs"],
    );
    assert!(package.selectors.iter().any(|item| {
        item.package == "fsl-eval"
            && item.target == TestTarget::Integration("it_temporal".to_owned())
    }));
    assert!(package.selectors.iter().any(|item| {
        item.package == "fsl-replay-engine"
            && item.target == TestTarget::Library
            && item.filter.as_deref()
                == Some("tc_736_a_100000_term_source_and_list_replay_to_the_proving_verdict")
            && !item.exact
    }));
    assert!(foundation
        .selectors
        .iter()
        .chain(source.selectors.iter())
        .chain(cst.selectors.iter())
        .chain(forms.selectors.iter())
        .chain(package.selectors.iter())
        .all(|item| item.filter.is_some()));
}

#[test]
fn crate_wide_fallbacks_emit_only_named_library_filters() {
    for path in [
        "xtask/src/lib.rs",
        "xtask/Cargo.toml",
        "src/lib.rs",
        "fsl-foundation/Cargo.toml",
        "fsl-source/src/lib.rs",
        "fsl-cst/src/lib.rs",
        "fsl-forms/src/lib.rs",
        "fsl-package/src/lib.rs",
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert!(!recipe.selectors.is_empty(), "{path}");
        assert!(
            recipe.selectors.iter().all(|item| item.filter.is_some()),
            "{path} selected an unfiltered library target: {}",
            displays(&recipe).join("\n")
        );
    }
}

#[test]
fn low_level_crate_roots_and_manifests_include_named_consumers() {
    for (path, package, filter) in [
        (
            "fsl-foundation/src/lib.rs",
            "fsl-command",
            "check_source_identity",
        ),
        (
            "fsl-foundation/Cargo.toml",
            "fsl-command",
            "check_source_identity",
        ),
        (
            "fsl-source/src/lib.rs",
            "fsl-command",
            "extraction_request_refusals",
        ),
        (
            "fsl-source/Cargo.toml",
            "fsl-command",
            "extraction_request_refusals",
        ),
        ("fsl-cst/src/lib.rs", "fsl-replay", "compile_text_literals"),
        ("fsl-cst/Cargo.toml", "fsl-replay", "compile_text_literals"),
        ("fsl-forms/src/lib.rs", "fsl-analyze", "package_forms"),
        ("fsl-forms/Cargo.toml", "fsl-analyze", "package_forms"),
    ] {
        let recipe = plan(workspace_root(), &[path]);
        assert_selects_owner(&recipe, package, filter);
        assert!(
            recipe
                .selectors
                .iter()
                .all(|selector| selector.filter.is_some()),
            "{path}"
        );
    }

    let manifest = plan(workspace_root(), &["Cargo.lock"]);
    for (package, filter) in [
        ("fsl-command", "check_source_identity"),
        ("fsl-command", "extraction_request_refusals"),
        ("fsl-replay", "compile_text_literals"),
        ("fsl-analyze", "package_forms"),
        ("fsl-eval", "checked_route_owner"),
    ] {
        assert_selects_owner(&manifest, package, filter);
    }
    assert!(manifest
        .selectors
        .iter()
        .all(|selector| selector.filter.is_some()));
}

struct MetadataRunner<'a> {
    inner: &'a FakeRunner,
}

impl CommandRunner for MetadataRunner<'_> {
    fn run(
        &self,
        cwd: &Path,
        program: &OsStr,
        arguments: &[OsString],
    ) -> std::io::Result<ProcessOutput> {
        if arguments
            .first()
            .is_some_and(|argument| argument == "metadata")
        {
            let output = Command::new(program)
                .current_dir(cwd)
                .args(arguments)
                .output()?;
            return Ok(ProcessOutput {
                success: output.status.success(),
                stdout: output.stdout,
                stderr: output.stderr,
            });
        }
        self.inner.run(cwd, program, arguments)
    }
}

#[test]
fn recipe_emits_required_features_of_test_targets() {
    let recipe = plan(workspace_root(), &["fsl-source/tests/it/quire_source.rs"]);
    let fake = FakeRunner::new();
    let runner = MetadataRunner { inner: &fake };
    let output = run_with_verified_main(
        workspace_root(),
        &[OsString::from("fsl-source/tests/it/quire_source.rs")],
        &runner,
        recipe,
        MainCheck {
            head: "h".to_owned(),
            main: "m".to_owned(),
            merge_base: "b".to_owned(),
            overlaps: BTreeSet::new(),
        },
    )
    .expect("recipe");
    assert!(
        output.contains(
            "cargo test --locked -p fsl-source --features filament-extraction --test it --no-run\n"
        ),
        "{output}"
    );
    for line in output.lines().filter(|line| line.contains("-p fsl-source")) {
        assert!(line.contains("--features filament-extraction"), "{line}");
    }
}

#[test]
fn required_features_apply_to_every_line_of_the_package() {
    let selector = |target: TestTarget, filter: &str| TestSelector {
        package: "fsl-source".to_owned(),
        target,
        filter: Some(filter.to_owned()),
        exact: false,
        skip: Vec::new(),
        timed: false,
        include_ignored: false,
        threads: None,
        no_match_is_note: false,
        features: Vec::new(),
    };
    let recipe = Recipe {
        selectors: BTreeSet::from([
            selector(TestTarget::Library, "quire::"),
            selector(TestTarget::Integration("it".to_owned()), "quire_source"),
        ]),
        notes: BTreeSet::new(),
    };
    let fake = FakeRunner::new();
    let runner = MetadataRunner { inner: &fake };
    let output = run_with_verified_main(
        workspace_root(),
        &[OsString::from("fixture.rs")],
        &runner,
        recipe,
        MainCheck {
            head: "h".to_owned(),
            main: "m".to_owned(),
            merge_base: "b".to_owned(),
            overlaps: BTreeSet::new(),
        },
    )
    .expect("recipe");
    let lines = output
        .lines()
        .filter(|line| line.starts_with("cargo test") && line.contains("-p fsl-source"))
        .collect::<Vec<_>>();
    assert_eq!(lines.len(), 4, "{output}");
    for line in lines {
        assert!(line.contains("--features filament-extraction"), "{line}");
    }
}

#[test]
fn semantics_integration_commands_enable_test_support() {
    let source_objects = plan(
        workspace_root(),
        &["fsl-semantics/tests/it/source_objects.rs"],
    );
    let source_objects = source_objects
        .selectors
        .iter()
        .find(|selector| {
            selector.package == "fsl-semantics"
                && selector.filter.as_deref() == Some("source_objects")
        })
        .expect("source_objects selector");
    assert_eq!(
        source_objects.command(false).join(" "),
        "test --locked -p fsl-semantics --features test-support --test it_model -- source_objects"
    );

    let manifest = plan(workspace_root(), &["Cargo.lock"]);
    for selector in manifest.selectors.iter().filter(|selector| {
        selector.package == "fsl-semantics"
            && matches!(&selector.target, TestTarget::Integration(_))
    }) {
        let command = selector.command(false);
        let expected = match &selector.target {
            TestTarget::Integration(target) if target == "it_model_dispatch" => {
                "test-support,allocation-counter-tests"
            }
            _ => "test-support",
        };
        let features = command
            .windows(2)
            .any(|pair| pair[0] == "--features" && pair[1] == expected);
        assert!(features, "{}", command.join(" "));
    }

    let semantics_library = plan(
        workspace_root(),
        &["fsl-semantics-check/src/check/check.rs"],
    );
    assert!(semantics_library.selectors.iter().all(|selector| {
        selector.package != "fsl-semantics-check"
            || matches!(&selector.target, TestTarget::Integration(_))
            || !selector.command(false).contains(&"--features".to_owned())
    }));
}

#[test]
#[trace("FR-356-AC-10")]
fn semantics_model_dispatch_root_tests_are_selected_without_named_modules() {
    let root = "fsl-semantics/tests/it/model_dispatch.rs";
    let modules = modules_in_root(workspace_root(), "fsl-semantics", "it_model_dispatch", root)
        .expect("root-level integration tests are a selectable scope");
    assert!(modules.iter().any(|(module, tests)| {
        module.is_empty() && tests.iter().any(|test| {
            test == "d01_a_closed_diamond_links_every_subtype_to_its_unique_undominated_candidate"
        })
    }));

    let recipe = plan(workspace_root(), &[root]);
    assert!(recipe.selectors.iter().any(|selector| {
        selector.package == "fsl-semantics"
            && selector.target == TestTarget::Integration("it_model_dispatch".to_owned())
            && selector.filter.is_none()
    }));
}

#[test]
fn simulation_changes_run_the_protocol_state_key_modules() {
    let recipe = plan(
        workspace_root(),
        &["fsl-eval/src/simulation/protocol/reach.rs"],
    );
    for filter in [
        "protocol_bounded_lasso",
        "race_freedom",
        "native_correlation",
    ] {
        assert_selects_owner(&recipe, "fsl-analyze", filter);
    }
}

#[test]
fn semantically_related_rules_and_dedup_are_explicit_and_ordered() {
    let workspace = filter_workspace();
    let recipe = plan(
        workspace.path(),
        &[
            "fsl-semantics-check/src/check/abstraction.rs",
            "fsl-eval/src/value/expression/bare.rs",
            "fsl-semantics-check/src/check/abstraction.rs",
        ],
    );
    // The repeated path adds nothing, and `timed_`, which both rules name,
    // is selected once in each analyzer target holding such a test.
    assert_eq!(
        displays(&recipe),
        [
            "cargo test --locked -p filament-spec-language --test it -- abstraction_relation_inert",
            "cargo test --locked -p filament-spec-language --test it -- bare_",
            "cargo test --locked -p fsl-analyze --test it_model_check -- timed_",
            "cargo test --locked -p fsl-analyze --test it_monitor_protocol -- timed_",
            "cargo test --locked -p fsl-eval --lib -- value::expression::bare::",
            "cargo test --locked -p fsl-semantics-check --lib -- check::abstraction::",
        ]
    );
}

#[test]
fn ignore_changes_force_xtask_library_and_fetch_failures_stop_even_spec_only() {
    let runner = FakeRunner {
        changed_ignore: true,
        ..FakeRunner::new()
    };
    let output = run_with_runner(
        workspace_root(),
        &[OsString::from("tests/it/main.rs")],
        &runner,
    )
    .expect("recipe");
    assert!(output.contains("cargo test --locked -p xtask --lib --no-run"));
    let runner = FakeRunner {
        fetch_fails: true,
        ..FakeRunner::new()
    };
    assert!(run_with_runner(workspace_root(), &[OsString::from("spec/new.md")], &runner).is_err());
    let runner = FakeRunner {
        merge_fails: true,
        ..FakeRunner::new()
    };
    assert!(run_with_runner(workspace_root(), &[OsString::from("spec/new.md")], &runner).is_err());
}

#[test]
fn non_crate_changes_emit_static_checks_and_final_workspace_check() {
    let runner = FakeRunner::new();
    let output =
        run_with_runner(workspace_root(), &[OsString::from("README.md")], &runner).expect("recipe");
    assert_eq!(
        output
            .lines()
            .filter(|line| line.starts_with("cargo "))
            .collect::<Vec<_>>(),
        [
            "cargo fmt --all -- --check",
            "cargo run --locked -p arch-lint -- string-edge --fsl .",
            "cargo run --locked -p arch-lint -- canonical-types --fsl .",
            "cargo check --locked --workspace --all-targets"
        ]
    );
}

#[test]
#[trace("NFR-142-AC-10")]
fn recipe_includes_repository_static_gate_commands() {
    let runner = FakeRunner::new();
    let output = run_with_runner(workspace_root(), &[OsString::from("README.md")], &runner)
        .expect("ordinary PR recipe");
    for check in REPOSITORY_STATIC_CHECKS {
        assert!(output.lines().any(|line| line == *check), "{check}");
    }

    let spec_only = run_with_runner(
        workspace_root(),
        &[OsString::from("spec/new-requirement.md")],
        &FakeRunner::new(),
    )
    .expect("spec-only recipe");
    assert!(spec_only.contains("NO CARGO: spec-only change."));
    assert!(!spec_only.lines().any(|line| line.starts_with("cargo ")));
}

#[test]
fn unfiltered_library_preflight_passes_test_options_after_separator() {
    let whole = TestSelector {
        package: "xtask".to_owned(),
        target: TestTarget::Library,
        filter: None,
        exact: false,
        skip: Vec::new(),
        timed: false,
        include_ignored: false,
        threads: None,
        no_match_is_note: false,
        features: Vec::new(),
    };
    assert_eq!(
        whole.command(true),
        ["test", "--locked", "-p", "xtask", "--lib", "--", "--list"]
    );
}

#[test]
#[trace("NFR-142-AC-1")]
fn explicit_workspace_is_selected_and_removed_from_changed_paths() {
    let root = workspace_root();
    let args = [
        OsString::from("--workspace"),
        root.as_os_str().to_owned(),
        OsString::from("--preflight"),
        OsString::from("xtask/src/main.rs"),
    ];
    let (selected, remaining) = select_workspace(root, &args).expect("workspace");
    assert_eq!(selected, root.canonicalize().expect("canonical workspace"));
    assert!(select_workspace(root, &[OsString::from("xtask/src/main.rs")]).is_err());
    assert_eq!(
        remaining,
        [
            OsString::from("--preflight"),
            OsString::from("xtask/src/main.rs")
        ]
    );
}

#[test]
#[trace("NFR-142-AC-2")]
fn tool_workspace_refuses_different_recipe_inputs_and_dirty_sources() {
    let runner = FakeRunner {
        changed_build_inputs: true,
        ..FakeRunner::new()
    };
    let error = ensure_tool_compatible(&["README.md"], &runner)
        .expect_err("different xtask source trees must refuse reuse");
    assert!(error.to_string().contains("xtask/src/merge_gate_recipe.rs"));

    let runner = FakeRunner {
        dirty_tool: true,
        ..FakeRunner::new()
    };
    let error = ensure_tool_compatible(&["README.md"], &runner)
        .expect_err("dirty tool sources must refuse reuse");
    assert!(error.to_string().contains("must be clean"));

    let runner = FakeRunner {
        dirty_target: true,
        ..FakeRunner::new()
    };
    let error = ensure_tool_compatible(&["README.md"], &runner)
        .expect_err("uncommitted target sources must refuse reuse");
    assert!(error.to_string().contains("uncommitted xtask build inputs"));
}

#[test]
#[trace("NFR-142-AC-2", "NFR-142-AC-3")]
fn stable_tool_workspace_accepts_matching_clean_recipe_inputs() {
    let runner = FakeRunner::new();
    ensure_tool_compatible(&["README.md"], &runner).expect("same clean Git tree is compatible");
    let calls = runner.calls.borrow();
    assert!(calls.iter().any(|(_, args)| {
        args.first().is_some_and(|arg| arg == "fetch")
            && args.get(1).is_some_and(|arg| arg == "origin")
    }));
    assert_eq!(
        calls
            .iter()
            .filter(|(_, args)| args.first().is_some_and(|arg| arg == "fetch"))
            .count(),
        2,
        "both tool and PR workspaces fetch origin/main"
    );
    assert!(calls.iter().any(|(_, args)| {
        args.first().is_some_and(|arg| arg == "diff")
            && args.get(1).is_some_and(|arg| arg == "--name-only")
            && args.iter().any(|arg| arg == "xtask/src")
    }));
    assert!(calls.iter().any(|(_, args)| {
        args.first().is_some_and(|arg| arg == "merge-base")
            && args.get(2).is_some_and(|arg| arg == "HEAD")
            && args.get(3).is_some_and(|arg| arg == "origin/main")
    }));
}

#[test]
#[trace("NFR-142-AC-3")]
fn tool_or_target_fetch_and_ancestry_failures_refuse_reuse() {
    let runner = FakeRunner {
        fetch_fails: true,
        ..FakeRunner::new()
    };
    let error = ensure_tool_compatible(&["README.md"], &runner)
        .expect_err("tool fetch failure must refuse reuse");
    assert!(error.to_string().contains("cannot fetch origin/main"));

    let runner = FakeRunner {
        merge_fails: true,
        ..FakeRunner::new()
    };
    let error = ensure_tool_compatible(&["README.md"], &runner)
        .expect_err("ancestry failure must refuse reuse");
    assert!(error
        .to_string()
        .contains("tool workspace HEAD must be on origin/main history"));
}

#[test]
#[trace("NFR-142-AC-4")]
fn same_workspace_tooling_change_uses_runtime_main_check_without_stable_tree_comparison() {
    let runner = FakeRunner::new();
    let mut empty_recipe = Recipe::default();
    ensure_compatible(
        workspace_root(),
        workspace_root(),
        &[],
        &mut empty_recipe,
        &runner,
    )
    .expect("tooling PR may build and run in its own clean workspace");
    let calls = runner.calls.borrow();
    assert_eq!(
        calls
            .iter()
            .filter(|(_, args)| args.first().is_some_and(|arg| arg == "fetch"))
            .count(),
        1,
        "same workspace only needs the PR's runtime main check"
    );
    assert!(calls.iter().any(|(_, args)| {
        args.first().is_some_and(|arg| arg == "diff")
            && args.contains(&"-z".to_owned())
            && args.last().is_some_and(|arg| arg == "HEAD")
    }));
    assert!(!calls.iter().any(|(_, args)| {
        args.first().is_some_and(|arg| arg == "diff") && args.iter().any(|arg| arg == "xtask/src")
    }));
}

#[test]
#[trace("NFR-142-AC-3", "NFR-142-AC-5", "NFR-142-AC-6")]
fn behind_main_with_disjoint_paths_is_accepted_and_reports_revisions_and_verdict() {
    let runner = FakeRunner {
        main_changes: "README.md\0".to_owned(),
        ..FakeRunner::new()
    };
    let result = run_with_runner(
        workspace_root(),
        &[OsString::from("docs/merge-gate-recipe.md")],
        &runner,
    )
    .expect("unrelated main change is accepted");
    assert!(result.contains("PR head head-sha"));
    assert!(result.contains("origin/main main-sha"));
    assert!(result.contains("merge-base merge-base-sha"));
    assert!(result.contains("OVERLAP: none"));
    assert!(result.contains("VERDICT: ACCEPT"));
    assert!(runner.calls.borrow().iter().any(|(_, args)| {
        args.first().is_some_and(|arg| arg == "diff")
            && args.contains(&"-z".to_owned())
            && args.contains(&"merge-base-sha".to_owned())
            && args.contains(&"origin/main".to_owned())
    }));
}

#[test]
#[trace("NFR-142-AC-5", "NFR-142-AC-6")]
fn direct_path_overlap_requires_merge_and_reports_deterministic_overlap() {
    let runner = FakeRunner {
        main_changes: "docs/merge-gate-recipe.md\0README.md\0".to_owned(),
        ..FakeRunner::new()
    };
    let error = run_with_runner(
        workspace_root(),
        &[OsString::from("docs/merge-gate-recipe.md")],
        &runner,
    )
    .expect_err("direct overlap must require merge");
    let message = error.to_string();
    assert!(message.contains("VERDICT: MERGE REQUIRED"));
    assert!(message.contains("OVERLAP: docs/merge-gate-recipe.md"));
    assert!(message.contains("PR head head-sha"));
    assert!(message.contains("origin/main main-sha"));
    assert!(message.contains("merge-base merge-base-sha"));
    assert!(!message.contains("README.md"));
}

#[test]
#[trace("NFR-142-AC-3", "NFR-142-AC-5")]
fn rename_insensitive_diffs_overlap_on_the_pr_rename_old_path() {
    let runner = FakeRunner {
        pr_changes: "docs/old-guide.md\0docs/new-guide.md\0".to_owned(),
        main_changes: "docs/old-guide.md\0".to_owned(),
        ..FakeRunner::new()
    };
    let paths = vec![
        "docs/old-guide.md".to_owned(),
        "docs/new-guide.md".to_owned(),
    ];
    let mut recipe = plan(
        workspace_root(),
        &["docs/old-guide.md", "docs/new-guide.md"],
    );
    let error = ensure_compatible(
        tool_workspace(),
        workspace_root(),
        &paths,
        &mut recipe,
        &runner,
    )
    .expect_err("the deleted PR-side rename path overlaps the main edit");
    assert!(error.to_string().contains("OVERLAP: docs/old-guide.md"));
    let calls = runner.calls.borrow();
    for endpoint in ["HEAD", "origin/main"] {
        assert!(calls.iter().any(|(_, args)| {
            args.first().is_some_and(|arg| arg == "diff")
                && args.contains(&"--no-renames".to_owned())
                && args.contains(&"-z".to_owned())
                && args.last().is_some_and(|arg| arg == endpoint)
        }));
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn lockfile_manifest_and_xtask_changes_are_unconditional_overlaps() {
    for main_change in ["Cargo.lock", "fsl-analyze/Cargo.toml", "xtask/src/main.rs"] {
        let runner = FakeRunner {
            main_changes: format!("{main_change}\0"),
            ..FakeRunner::new()
        };
        let error = ensure_tool_compatible(&["README.md"], &runner)
            .expect_err("unconditional build input must require merge");
        assert!(error.to_string().contains("VERDICT: MERGE REQUIRED"));
        assert!(error.to_string().contains(main_change));
    }

    for pr_change in ["Cargo.lock", "fsl-analyze/Cargo.toml", "xtask/src/main.rs"] {
        let runner = FakeRunner {
            main_changes: "README.md\0".to_owned(),
            ..FakeRunner::new()
        };
        let error = ensure_tool_compatible(&[pr_change], &runner)
            .expect_err("PR-side unconditional build input must require merge");
        assert!(
            error.to_string().contains("VERDICT: MERGE REQUIRED"),
            "{pr_change}: {error}"
        );
    }
}

#[test]
#[trace("NFR-142-AC-5")]
fn selected_package_footprint_and_exact_selected_test_modules_expand_overlap_set() {
    let changed = vec!["fsl-analyze/src/analyze/exact.rs".to_owned()];
    let recipe = plan(workspace_root(), &["fsl-analyze/src/analyze/exact.rs"]);
    let relevant =
        recipe_relevant_paths(workspace_root(), &changed, &recipe).expect("expand selected paths");
    assert!(relevant.contains("fsl-analyze"));
    let selected = recipe
        .selectors
        .iter()
        .find(|selector| {
            selector.package == "fsl-probability-check"
                && matches!(&selector.target, TestTarget::Integration(_))
        })
        .expect("selected probability-check test module");
    let selected_name = selected.filter.as_deref().expect("module filter");
    let selected_root = integration_roots("fsl-probability-check")
        .into_iter()
        .next()
        .expect("test root")
        .1;
    let selected_file = integration_module_files(workspace_root(), &selected_root)
        .expect("modules")
        .iter()
        .find(|module| module.name == selected_name)
        .expect("selected module file")
        .path
        .strip_prefix(workspace_root())
        .expect("workspace relative path")
        .to_string_lossy()
        .replace('\\', "/");
    assert!(relevant.contains(&selected_file));

    let main_changes = BTreeSet::from(["fsl-analyze/src/analyze/request.rs".to_owned()]);
    assert_eq!(
        find_path_overlaps(&relevant, &main_changes),
        main_changes,
        "a sibling source file in the selected package footprint overlaps"
    );
}

#[test]
#[trace("NFR-142-AC-5")]
fn root_package_all_target_check_includes_examples_in_overlap_footprint() {
    let changed = vec!["src/lib.rs".to_owned()];
    let recipe = plan(workspace_root(), &["src/lib.rs"]);
    let relevant = recipe_relevant_paths(workspace_root(), &changed, &recipe)
        .expect("expand root package path set");
    assert!(relevant.contains("examples"));

    let main_changes = BTreeSet::from(["examples/check_gate.rs".to_owned()]);
    assert_eq!(
        find_path_overlaps(&relevant, &main_changes),
        main_changes,
        "the workspace all-target check builds root-package examples"
    );
}

#[test]
#[trace("NFR-142-AC-3", "NFR-142-AC-5")]
fn pr_side_git_diff_is_authoritative_when_caller_path_list_omits_a_change() {
    let runner = FakeRunner {
        pr_changes: "fsl-analyze/src/analyze/exact.rs\0".to_owned(),
        main_changes: "fsl-analyze/src/analyze/request.rs\0".to_owned(),
        ..FakeRunner::new()
    };
    let requested = vec!["README.md".to_owned()];
    let mut recipe = plan(workspace_root(), &["README.md"]);
    let error = ensure_compatible(
        tool_workspace(),
        pr_workspace(),
        &requested,
        &mut recipe,
        &runner,
    )
    .expect_err("caller path mismatch must fail closed");
    assert!(error.to_string().contains("do not match PR Git diff"));
    assert!(error
        .to_string()
        .contains("fsl-analyze/src/analyze/exact.rs"));
    assert!(runner.calls.borrow().iter().any(|(_, args)| {
        args.first().is_some_and(|arg| arg == "diff")
            && args.contains(&"-z".to_owned())
            && args.contains(&"HEAD".to_owned())
    }));
}

#[test]
#[trace("NFR-142-AC-3", "NFR-142-AC-5")]
fn matching_pr_diff_selects_package_footprint_for_overlap_check() {
    let runner = FakeRunner {
        pr_changes: "fsl-analyze/src/analyze/exact.rs\0".to_owned(),
        main_changes: "fsl-analyze/src/analyze/request.rs\0".to_owned(),
        ..FakeRunner::new()
    };
    let error = ensure_tool_compatible(&["fsl-analyze/src/analyze/exact.rs"], &runner)
        .expect_err("selected package sibling change must require merge");
    assert!(
        error
            .to_string()
            .contains("fsl-analyze/src/analyze/request.rs"),
        "{error}"
    );
}

#[test]
#[trace("NFR-142-AC-9")]
fn repository_declares_xtask_cargo_alias() {
    let config: toml::Value =
        toml::from_str(include_str!("../../../.cargo/config.toml")).expect("valid Cargo config");
    assert!(
        config
            .get("alias")
            .and_then(|aliases| aliases.get("xtask"))
            .and_then(toml::Value::as_str)
            == Some("run --locked -p xtask --"),
        "a fresh checkout must expose `cargo xtask`"
    );
}

/// FR-356-AC-10: an `include!` inside 100,000 nested groups, lexed by
/// proc-macro2, is found on a 512 KiB stack.
#[test]
#[trace("TC-3246", "FR-356-AC-10")]
fn an_include_under_100000_groups_is_found_on_a_small_stack() {
    let includes = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let source = format!(
                "{}include!(\"x.rs\"){}",
                "(".repeat(100_000),
                ")".repeat(100_000)
            );
            let stream: proc_macro2::TokenStream = source.parse().expect("the groups lex");
            let mut references = References::default();
            collect_references(stream, &mut references);
            references
                .includes
                .into_iter()
                .map(|include| include.path)
                .collect::<Vec<_>>()
        })
        .expect("spawn the small-stack thread")
        .join()
        .expect("the small-stack thread finishes");
    assert_eq!(includes, ["x.rs"]);
}

/// FR-356-AC-10: 2,000 nested inline modules whose innermost declares a
/// `#[path]` file that starts a chain of module files, 2,000 files in
/// all, are walked on a 512 KiB stack: every file is recorded, children
/// before parents. With the chain's last file declaring a missing file,
/// the walk fails at the file it declares.
///
/// The chain is flat: every file sits in one directory and declares the
/// next by `#[path]`, so the module depth does not lengthen any path
/// and the test runs under a temporary directory of any length.
#[test]
#[trace("TC-3246", "FR-356-AC-10")]
fn a_2000_file_module_chain_walks_on_a_small_stack() {
    const FILES: usize = 2_000;
    let temp = tempfile::tempdir().expect("a temporary directory");
    let base = temp.path().to_path_buf();
    let link = |next: usize| format!("#[path = \"{next}.rs\"]\nmod m;\n");
    fs::write(base.join("root.rs"), link(1)).expect("write the root file");
    for index in 1..FILES {
        let body = if index + 1 < FILES {
            link(index + 1)
        } else {
            "#[test]\nfn innermost() {}\n".to_owned()
        };
        fs::write(base.join(format!("{index}.rs")), body).expect("write a chain file");
    }
    let walk_from = move |base: PathBuf| {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let root: syn::ItemMod = syn::parse_str(&format!(
                    "#[path = {:?}] mod a;",
                    base.join("root.rs").display().to_string()
                ))
                .expect("the root declaration parses");
                let mut items = vec![syn::Item::Mod(root)];
                for _ in 0..FILES {
                    let mut module: syn::ItemMod = syn::parse_quote!(
                        mod m {}
                    );
                    module.content = Some((syn::token::Brace::default(), items));
                    items = vec![syn::Item::Mod(module)];
                }
                let mut walk = ModuleWalk::default();
                walk.items(items, &base, &base)
                    .map(|tests| {
                        let files: Vec<PathBuf> =
                            walk.files.iter().map(|file| file.path.clone()).collect();
                        (files, tests.len())
                    })
                    .map_err(|error| error.to_string())
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes")
    };
    // Children before parents: the innermost file first, the root last.
    let expected: Vec<PathBuf> = (1..FILES)
        .rev()
        .map(|index| base.join(format!("{index}.rs")))
        .chain(std::iter::once(base.join("root.rs")))
        .collect();
    assert_eq!(expected.len(), FILES);
    assert_eq!(walk_from(base.clone()), Ok((expected, 1)));
    fs::write(base.join(format!("{}.rs", FILES - 1)), link(FILES))
        .expect("declare a missing module file");
    let error = walk_from(base.clone()).expect_err("the missing file fails the walk");
    assert!(
        error.starts_with("merge-gate-recipe: cannot read integration test file ")
            && error.contains(&base.join(format!("{FILES}.rs")).display().to_string()),
        "{error}"
    );
}

/// A `#[path]` cycle across two files is refused, naming the file whose
/// declaration closes it, instead of being walked without end.
#[test]
#[trace("TC-3247", "FR-356-AC-10")]
fn a_two_file_path_cycle_is_refused_at_the_declaration_that_closes_it() {
    let temp = tempfile::tempdir().expect("a temporary directory");
    let base = temp.path().to_path_buf();
    fs::write(base.join("a.rs"), "#[path = \"b.rs\"]\nmod b;\n").expect("write a.rs");
    fs::write(base.join("b.rs"), "#[path = \"a.rs\"]\nmod a;\n").expect("write b.rs");
    let root: syn::ItemMod = syn::parse_str(&format!(
        "#[path = {:?}] mod a;",
        base.join("a.rs").display().to_string()
    ))
    .expect("the root declaration parses");
    let error = ModuleWalk::default()
        .items(vec![syn::Item::Mod(root)], &base, &base)
        .expect_err("the cycle is refused")
        .to_string();
    assert_eq!(
        error,
        format!(
            "merge-gate-recipe: {} declares module `a` as {}, which is already open on \
             its module path: a `#[path]` cycle",
            base.join("b.rs").display(),
            base.join("a.rs").display()
        )
    );
}
