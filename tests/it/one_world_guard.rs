// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-144-AC-3: the test helpers that must not be redefined per file.
//!
//! A `struct World` is the checked package a test runs over, and
//! `fn replace_source(` swaps a probability request's source and re-binds its
//! certificate. When either is copied per file, a change to the compile entry
//! point must be followed by hand in every copy. This test walks the whole
//! workspace and fails when a new `struct World` appears that this file does
//! not list with its reason, when a listed one is gone (so the list cannot go
//! stale), and when `fn replace_source(` is not defined exactly once. A
//! `World` type alias must name a shared fixture, and the files that use the
//! `fsl-analyze` fixture hold no snapshot or forms-building code of their own.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use ix_trace_rs::trace;

/// Every file that defines `struct World`, with the reason it is not the
/// shared `fsl-eval` World.
const WORLDS: &[(&str, &str)] = &[
    // The shared fixtures.
    ("fsl-eval/tests/it/support/mod.rs", "the shared fsl-eval World"),
    (
        "fsl-analyze/tests/support/world/inputs.rs",
        "the shared fsl-analyze World",
    ),
    (
        "tests/support/composition_pair.rs",
        "the shared Producer and Consumer pair: two compiled dependencies and no checked package of its own",
    ),
    // A different shape on purpose.
    (
        "fsl-command/tests/it_monitor/monitor_inputs.rs",
        "three compiled units and their documents",
    ),
    (
        "fsl-command/tests/it_monitor/monitor_incremental.rs",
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
        "fsl-replay-spine/src/spine/run_value.rs",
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
];

/// The files that use the `fsl-analyze` fixture: each compiles its units and
/// writes its snapshots through it.
const FIXTURE_USERS: &[&str] = &[
    "fsl-analyze/tests/it/closure_certificate.rs",
    "fsl-analyze/tests/it/fill.rs",
    "fsl-analyze/tests/it/flag_world.rs",
    "fsl-analyze/tests/it/graph_world.rs",
    "fsl-analyze/tests/it/hybrid_provider.rs",
    "fsl-analyze/tests/it/hyper_world.rs",
    "fsl-analyze/tests/it/litmus.rs",
    "fsl-analyze/tests/it/model_check.rs",
    "fsl-analyze/tests/it/model_instances.rs",
    "fsl-analyze/tests/it/model_world.rs",
    "fsl-command/tests/it_monitor/monitor.rs",
    "fsl-analyze/tests/it/prob_world.rs",
    "fsl-analyze/tests/it/protocol_roles.rs",
    "fsl-analyze/tests/it/reduction_world.rs",
    "fsl-analyze/tests/it/schedulability_routing.rs",
    "fsl-analyze/tests/support/counter.rs",
    "fsl-analyze/tests/support/timed_world/inputs.rs",
    "fsl-analyze/tests/support/units.rs",
];

/// What only the shared fixture may spell among [`FIXTURE_USERS`].
const FIXTURE_ONLY: &[&str] = &["filament.state.snapshot/v1", "fsl_forms::build_unit("];

/// The shared types a `World` alias may name.
const SHARED_WORLDS: &[&str] = &["= crate::shared_world::World<", "= pair::World<"];

/// This file, which spells the patterns it looks for.
const OWN_PATH: &str = "tests/it/one_world_guard.rs";

/// What a walk found.
#[derive(Debug, Default, Eq, PartialEq)]
struct Found {
    world_files: BTreeSet<String>,
    replace_source: Vec<String>,
    /// Every `fn replace*source*` or `fn swap*source*`, as `(name, file)`.
    swap_helpers: Vec<(String, String)>,
    /// Files with a `World` alias naming no shared fixture.
    stray_aliases: BTreeSet<String>,
    /// Every Rust file walked.
    files: BTreeSet<String>,
    /// Each `(file, pattern)` of a fixture user spelling a [`FIXTURE_ONLY`].
    copies: BTreeSet<(String, &'static str)>,
}

fn walk(root: &Path, dir: &Path, found: &mut Found, users: &[&str]) {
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
            walk(root, &path, found, users);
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
                users,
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

/// `line` after its leading visibility qualifier.
fn after_visibility(line: &str) -> &str {
    let mut rest = line.trim_start();
    if let Some(after) = rest.strip_prefix("pub") {
        rest = after;
        if rest.starts_with('(') {
            rest = rest.split_once(')').map_or("", |(_, after)| after);
        }
        rest = rest.trim_start();
    }
    rest
}

/// `line` declares `item` named `World`, not a longer name.
fn declares_world(line: &str, item: &str) -> bool {
    after_visibility(line)
        .strip_prefix(item)
        .and_then(|after| after.strip_prefix(" World"))
        .is_some_and(|after| !after.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

fn scan(relative: &str, text: &str, found: &mut Found, users: &[&str]) {
    found.files.insert(relative.to_owned());
    if text.lines().any(|line| declares_world(line, "struct")) {
        found.world_files.insert(relative.to_owned());
    }
    if users.contains(&relative) {
        for pattern in FIXTURE_ONLY {
            if text.contains(pattern) {
                found.copies.insert((relative.to_owned(), pattern));
            }
        }
    }
    for line in text.lines() {
        if declares_world(line, "type") && !SHARED_WORLDS.iter().any(|shared| line.contains(shared))
        {
            found.stray_aliases.insert(relative.to_owned());
        }
        if let Some(name) = source_swap_helper(line) {
            found.swap_helpers.push((name, relative.to_owned()));
        }
        if line.contains(concat!("fn replace_", "source(")) {
            found.replace_source.push(relative.to_owned());
        }
    }
}

/// A reason that points at a ticket or a pull request instead of stating the
/// property that gives the shape.
fn cites_work_item(reason: &str) -> bool {
    reason.contains("QSL-")
        || reason
            .split('#')
            .skip(1)
            .any(|after| after.starts_with(|c: char| c.is_ascii_digit()))
}

/// The findings against `allowed` and the fixture `users`, empty when the
/// tree is as listed.
fn findings(found: &Found, allowed: &[(&str, &str)], users: &[&str]) -> Vec<String> {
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
    for (path, reason) in allowed {
        if cites_work_item(reason) {
            out.push(format!(
                "{path}: the reason cites a work item; state the property that gives the shape"
            ));
        }
    }
    for path in &found.stray_aliases {
        out.push(format!(
            "{path}: a `World` alias must name a shared fixture's `World`"
        ));
    }
    for (path, pattern) in &found.copies {
        out.push(format!(
            "{path}: spells `{pattern}`; use the shared fixture"
        ));
    }
    for path in users {
        if !found.files.contains(*path) {
            out.push(format!("{path}: listed as a fixture user but absent"));
        }
    }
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

#[trace("NFR-144-AC-3")]
#[test]
fn world_and_replace_source_are_defined_where_the_list_says() {
    let mut found = Found::default();
    walk(
        workspace_root(),
        workspace_root(),
        &mut found,
        FIXTURE_USERS,
    );
    assert_walked(&found, workspace_root());
    let findings = findings(&found, WORLDS, FIXTURE_USERS);
    assert!(findings.is_empty(), "{}", findings.join("\n"));
    assert_eq!(
        found.replace_source,
        ["tools/fsl-probability-check/tests/it/bounded.rs"]
    );
}

#[trace("NFR-144-AC-3")]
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

    fs::write(
        root.join("a/tests/alias.rs"),
        "pub(crate) type World = MyWorld;\n",
    )
    .unwrap();
    fs::write(
        root.join("a/tests/good_alias.rs"),
        "type World = crate::shared_world::World<Extra>;\n",
    )
    .unwrap();
    fs::write(
        root.join("a/tests/user.rs"),
        "const F: &str = \"filament.state.snapshot/v1\";\nfn f() { fsl_forms::build_unit(&parsed); }\n",
    )
    .unwrap();

    let users = ["a/tests/user.rs", "a/tests/absent.rs"];
    let mut found = Found::default();
    walk(&root, &root, &mut found, &users);
    let allowed = [
        ("a/tests/listed.rs", "merged by QSL-1"),
        ("a/tests/gone.rs", "stale"),
    ];
    let findings = findings(&found, &allowed, &users);
    let _ = fs::remove_dir_all(&root);
    let has = |needle: &str| findings.iter().any(|finding| finding.contains(needle));
    assert!(has("a/tests/stray.rs: defines"), "{findings:#?}");
    assert!(has("a/tests/gone.rs: allowlisted"), "{findings:#?}");
    assert!(has("fn replace_checked_source"), "{findings:#?}");
    assert!(has("fn swap_the_source"), "{findings:#?}");
    assert!(has("exactly once"), "{findings:#?}");
    assert!(has("a/tests/listed.rs: the reason cites"), "{findings:#?}");
    assert!(has("a/tests/alias.rs: a `World` alias"), "{findings:#?}");
    assert!(has("spells `filament.state.snapshot/v1`"), "{findings:#?}");
    assert!(has("spells `fsl_forms::build_unit(`"), "{findings:#?}");
    assert!(has("a/tests/absent.rs: listed"), "{findings:#?}");
    assert_eq!(findings.len(), 12, "{findings:#?}");
    // `target/`, `.task-cargo/` and `WorldView` were not counted.
    assert_eq!(found.world_files.len(), 2);
}

#[test]
#[should_panic(expected = "the file set is empty")]
fn the_walk_fails_on_an_empty_tree() {
    let root = tempfile::tempdir().expect("an empty directory");
    let mut found = Found::default();
    walk(root.path(), root.path(), &mut found, &[]);
    assert_walked(&found, root.path());
}
