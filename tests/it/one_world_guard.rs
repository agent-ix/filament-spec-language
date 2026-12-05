// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4189: the test helpers that must not be redefined per file.
//!
//! A `struct World` is the checked package a test runs over, and
//! `fn replace_source(` swaps a probability request's source and re-binds its
//! certificate. When either is copied per file, a change to the compile entry
//! point must be followed by hand in every copy. This test walks the whole
//! workspace and fails when a new `struct World` appears that this file does
//! not list with its reason, when a listed one is gone (so the list cannot go
//! stale), and when `fn replace_source(` is not defined exactly once.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

/// The deferred reason shared by the Worlds of files in open pull requests.
const OPEN_PR_4737: &str =
    "file in open PR #4737; merged into the shared World by QSL-4213 once it lands";
const OPEN_PR_4853: &str =
    "file in open PR #4853; merged into the shared World by QSL-4213 once it lands";
/// The deferred reason of the fsl-analyze Worlds with a different field set.
const ANALYZE_SHAPES: &str =
    "fsl-analyze core-shape World with its own extras, `#[path]`-shared across binaries; merge is QSL-4213";
/// The reason of the Worlds built around `Documents`.
const DOCUMENTS: &str =
    "built around `Documents`, not ModelPackageInput/DocumentProvision; QSL-4213 decides";

/// Every file that defines `struct World`, with the reason it is not the
/// shared `fsl-eval` World.
const WORLDS: &[(&str, &str)] = &[
    // The shared fsl-eval integration-test World.
    ("fsl-eval/tests/it/support/mod.rs", "the shared fsl-eval World"),
    // Deferred: files in open PRs.
    ("fsl-analyze/tests/it/closure_certificate.rs", OPEN_PR_4737),
    ("fsl-analyze/tests/it/flag_world.rs", OPEN_PR_4737),
    ("fsl-analyze/tests/it/hybrid_provider.rs", OPEN_PR_4737),
    ("fsl-analyze/tests/it/hyper_world.rs", OPEN_PR_4737),
    ("fsl-analyze/tests/it/timed_world.rs", OPEN_PR_4853),
    ("fsl-package/src/emit/tests/composition.rs", OPEN_PR_4853),
    // Deferred: fsl-analyze core shapes.
    ("fsl-analyze/tests/it/graph_world.rs", ANALYZE_SHAPES),
    ("fsl-analyze/tests/it/model_instances.rs", ANALYZE_SHAPES),
    ("fsl-analyze/tests/it/model_world.rs", ANALYZE_SHAPES),
    ("fsl-analyze/tests/it/prob_world.rs", ANALYZE_SHAPES),
    ("fsl-analyze/tests/it/reduction_world.rs", ANALYZE_SHAPES),
    ("fsl-analyze/tests/it/units.rs", ANALYZE_SHAPES),
    ("fsl-analyze/tests/it/schedulability_routing.rs", ANALYZE_SHAPES),
    ("fsl-analyze/tests/it/model_check.rs", DOCUMENTS),
    ("fsl-analyze/tests/it/protocol_roles.rs", DOCUMENTS),
    ("fsl-analyze/tests/it/monitor.rs", DOCUMENTS),
    // A different shape on purpose.
    (
        "fsl-analyze/tests/it/monitor_inputs.rs",
        "three compiled units and their documents",
    ),
    (
        "fsl-analyze/tests/it/monitor_incremental.rs",
        "a unit, its sources and clock selections",
    ),
    (
        "fsl-analyze/tests/it/analyze_package_deadlock_models.rs",
        "a workspace, a source run and package members",
    ),
    (
        "fsl-semantics/tests/it/model_systems_resolve.rs",
        "an admitted package and its effective view; the fsl-semantics lane must not depend on shared test-support",
    ),
    (
        "fsl-semantics/tests/it/record_valued_model.rs",
        "declarations and a checked graph, no CheckedPackage; the fsl-semantics lane must not depend on shared test-support",
    ),
    (
        "fsl-eval/src/value/expression/evaluate/union_case.rs",
        "a scope and a checked graph, inside the crate's own unit tests",
    ),
    (
        "fsl-eval/src/simulation/sampled/world.rs",
        "inside the crate's own unit tests, which cannot use its integration support",
    ),
    (
        "fsl-eval/tests/it/model_simulation.rs",
        "carries a header and mode flags and has no initial snapshot",
    ),
    (
        "fsl-eval/tests/it/stack_safe_smt.rs",
        "one clause and no initial snapshot",
    ),
    (
        "fsl-eval/tests/it/refinement_populations.rs",
        "a package and its domain only; no snapshots",
    ),
    (
        "fsl-replay/src/spine/run_value.rs",
        "shipped code: borrowed objects and callbacks of a call",
    ),
    (
        "fsl-replay/tests/it/vault_world.rs",
        "a hyper clause with a vault universe",
    ),
    (
        "fsl-bench/src/world.rs",
        "shipped bench code; fsl-bench depends on fsl-eval and fsl-analyze, so their tests cannot use it",
    ),
    (
        "tests/support/refinement_aux.rs",
        "borrows a Unit and holds abstract and concrete initials",
    ),
    (
        "tests/support/refinement_cas.rs",
        "spec and CAS initial snapshots",
    ),
    (
        "tests/it/composition_planner.rs",
        "a {producer, consumer} dependency pair, not a checked package; twin of fsl-package/src/emit/tests/composition.rs (open PR #4853), whose fixture it shares once that lands (QSL-4213)",
    ),
];

/// This file, which spells the patterns it looks for.
const OWN_PATH: &str = "tests/it/one_world_guard.rs";

/// What a walk found.
#[derive(Debug, Default, Eq, PartialEq)]
struct Found {
    world_files: BTreeSet<String>,
    replace_source: Vec<String>,
    /// Every `fn replace*source*` or `fn swap*source*`, as `(name, file)`.
    swap_helpers: Vec<(String, String)>,
}

fn walk(root: &Path, dir: &Path, found: &mut Found) {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .unwrap_or_else(|error| panic!("read {}: {error}", dir.display()))
        .map(|entry| entry.expect("a directory entry").path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if path.is_dir() {
            // Dot directories are not this repository's sources: `.git`, and
            // the gitignored cargo homes (`.task-cargo`, `.cargo-target-*`) whose
            // git checkouts hold other repositories' `struct World`.
            if name.starts_with('.') || matches!(name, "target" | "node_modules") {
                continue;
            }
            walk(root, &path, found);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            let relative = path
                .strip_prefix(root)
                .expect("under the root")
                .to_string_lossy()
                .replace('\\', "/");
            if relative == OWN_PATH {
                continue;
            }
            scan(
                &relative,
                &fs::read_to_string(&path).unwrap_or_default(),
                found,
            );
        }
    }
}

/// The name of a `fn` that swaps a request's source: `replace*source*` or
/// `swap*source*`.
fn source_swap_helper(line: &str) -> Option<String> {
    let name = line.trim_start().split_once("fn ")?.1;
    let name: String = name
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    let swaps =
        (name.starts_with("replace") || name.starts_with("swap")) && name.contains("source");
    // Only a function that takes a request to edit (`&mut Value`).
    (swaps && line.contains("&mut ")).then_some(name)
}

/// The source-swap helpers that may exist, as `(file, name)`. `bounded.rs` holds
/// the shared ones.
const SWAP_HELPERS: &[(&str, &str)] = &[
    (BOUNDED, "replace_source"),
    (BOUNDED, "replace_source_once"),
    (BOUNDED, "swap_source"),
    (BOUNDED, "replace_kernel_source_and_rebind"),
    (BOUNDED, "replace_source_and_rebind_with_mode"),
];
const BOUNDED: &str = "tools/fsl-probability-check/tests/it/bounded.rs";

/// `struct World` as a definition: after the visibility, not a longer name.
fn defines_world(line: &str) -> bool {
    let mut rest = line.trim_start();
    if let Some(after) = rest.strip_prefix("pub") {
        rest = after;
        if rest.starts_with('(') {
            rest = rest.split_once(')').map_or("", |(_, after)| after);
        }
        rest = rest.trim_start();
    }
    rest.strip_prefix("struct World")
        .is_some_and(|after| !after.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

fn scan(relative: &str, text: &str, found: &mut Found) {
    if text.lines().any(defines_world) {
        found.world_files.insert(relative.to_owned());
    }
    for line in text.lines() {
        if let Some(name) = source_swap_helper(line) {
            found.swap_helpers.push((name, relative.to_owned()));
        }
        if line.contains(concat!("fn replace_", "source(")) {
            found.replace_source.push(relative.to_owned());
        }
    }
}

/// The findings against `allowed`, empty when the tree is as listed.
fn findings(found: &Found, allowed: &[(&str, &str)]) -> Vec<String> {
    let allowed_files: BTreeSet<String> = allowed
        .iter()
        .map(|(path, reason)| {
            assert!(
                !reason.is_empty(),
                "{path}: an allowlist entry needs a reason"
            );
            (*path).to_owned()
        })
        .collect();
    let mut out = Vec::new();
    for path in found.world_files.difference(&allowed_files) {
        out.push(format!(
            "{path}: defines `struct World` and is not allowlisted; use the layer's shared World"
        ));
    }
    for path in allowed_files.difference(&found.world_files) {
        out.push(format!(
            "{path}: allowlisted but defines no `struct World`; remove the entry"
        ));
    }
    for (name, path) in &found.swap_helpers {
        if !SWAP_HELPERS.contains(&(path.as_str(), name.as_str())) {
            out.push(format!(
                "{path}: `fn {name}` swaps a request source and is not a listed helper; use bounded::replace_source or swap_source"
            ));
        }
    }
    if found.replace_source.len() != 1 {
        out.push(format!(
            "`fn replace_source(` must be defined exactly once, found {}: {:?}",
            found.replace_source.len(),
            found.replace_source
        ));
    }
    out
}

fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// The walk must have seen the workspace: a tree with no world file is an empty
/// file set, not a clean one.
fn assert_walked(found: &Found, root: &Path) {
    assert!(
        found.world_files.len() > 10,
        "the file set is empty or too small: the walk found {} world files; is the root right? {}",
        found.world_files.len(),
        root.display()
    );
}

#[test]
fn world_and_replace_source_are_defined_where_the_list_says() {
    let mut found = Found::default();
    walk(workspace_root(), workspace_root(), &mut found);
    assert_walked(&found, workspace_root());
    let findings = findings(&found, WORLDS);
    assert!(findings.is_empty(), "{}", findings.join("\n"));
    assert_eq!(
        found.replace_source,
        ["tools/fsl-probability-check/tests/it/bounded.rs"]
    );
}

#[test]
fn the_guard_fails_on_a_stray_world_a_stale_entry_and_a_second_replace_source() {
    let root = std::env::temp_dir().join(format!("qsl4189-guard-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("a/tests")).unwrap();
    fs::create_dir_all(root.join("target")).unwrap();
    fs::write(
        root.join("a/tests/listed.rs"),
        "pub(crate) struct World {\n}\n",
    )
    .unwrap();
    fs::write(root.join("a/tests/stray.rs"), "struct World<'a> {\n}\n").unwrap();
    fs::write(root.join("a/tests/longer.rs"), "struct WorldView {\n}\n").unwrap();
    fs::write(root.join("target/ignored.rs"), "struct World {}\n").unwrap();
    fs::create_dir_all(root.join(".task-cargo/git/checkouts/dep/rev/tests/it")).unwrap();
    fs::write(
        root.join(".task-cargo/git/checkouts/dep/rev/tests/it/vendored.rs"),
        "struct World {}\n",
    )
    .unwrap();
    fs::write(
        root.join("a/tests/helper.rs"),
        "fn replace_source(x: &mut Value) {}\n",
    )
    .unwrap();
    fs::write(
        root.join("a/tests/helper2.rs"),
        "fn replace_source(x: &mut Value) {}\n",
    )
    .unwrap();

    fs::write(
        root.join("a/tests/other.rs"),
        "fn replace_checked_source(r: &mut Value, s: &str) {}\nfn swap_the_source(r: &mut Value) {}\nfn swapped_source() {}\n",
    )
    .unwrap();

    let mut found = Found::default();
    walk(&root, &root, &mut found);
    let allowed = [
        ("a/tests/listed.rs", "listed"),
        ("a/tests/gone.rs", "stale"),
    ];
    let findings = findings(&found, &allowed);
    let _ = fs::remove_dir_all(&root);
    let has = |needle: &str| findings.iter().any(|finding| finding.contains(needle));
    assert!(has("a/tests/stray.rs: defines"), "{findings:#?}");
    assert!(has("a/tests/gone.rs: allowlisted"), "{findings:#?}");
    assert!(has("fn replace_checked_source"), "{findings:#?}");
    assert!(has("fn swap_the_source"), "{findings:#?}");
    assert!(has("exactly once"), "{findings:#?}");
    assert_eq!(findings.len(), 7, "{findings:#?}");
    // `target/`, `.task-cargo/` and `WorldView` were not counted.
    assert_eq!(found.world_files.len(), 2);
}

#[test]
#[should_panic(expected = "the file set is empty")]
fn the_walk_fails_on_an_empty_tree() {
    let root = tempfile::tempdir().expect("an empty directory");
    let mut found = Found::default();
    walk(root.path(), root.path(), &mut found);
    assert_walked(&found, root.path());
}
