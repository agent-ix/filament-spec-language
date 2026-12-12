// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise FR-059's runtime policy against real path-only Cargo workspaces.

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

use ix_trace_rs::trace;

const POLICY: &str = r#"
version = 1
external = []
governed_prefixes = ["fsl-"]
[[packages]]
name = "lower"
layer = "F"
core = true
normal = []
dev = ["upper"]
build = []
[[packages]]
name = "upper"
layer = "3"
core = false
normal = ["lower"]
dev = []
build = []
"#;

fn write(root: &Path, path: &str, contents: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn fixture() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "Cargo.toml",
        "[workspace]\nmembers = [\"lower\", \"upper\"]\nresolver = \"2\"\n",
    );
    for name in ["lower", "upper"] {
        write(
            dir.path(),
            &format!("{name}/Cargo.toml"),
            &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"),
        );
        write(dir.path(), &format!("{name}/src/lib.rs"), "");
    }
    write(dir.path(), "spec/architecture/layering.toml", POLICY);
    dir
}

fn special_scope_fixture() -> (tempfile::TempDir, Vec<tempfile::TempDir>) {
    let dir = fixture();
    write(
        dir.path(),
        "Cargo.toml",
        "[workspace]\nmembers = [\"lower\", \"upper\", \"xtask\"]\nresolver = \"2\"\n",
    );
    write(
        dir.path(),
        "xtask/Cargo.toml",
        "[package]\nname = \"xtask\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write(dir.path(), "xtask/src/lib.rs", "");

    let mut policy = POLICY
        .replace(
            "external = []",
            "external = [\"filament-checked\", \"filament-observation\", \"fsl-inspect\"]",
        )
        .replace(
            "normal = [\"lower\"]\ndev = []\nbuild = []",
            "normal = [\"lower\"]\ndev = []\nbuild = []\nexact_normal = [\"lower\"]",
        );
    policy.push_str(
        "\n[[packages]]\nname = \"xtask\"\nlayer = \"repository-tool\"\ncore = false\nnormal = []\ndev = []\nbuild = []\n",
    );
    policy.push_str(
        "\n[[bottom_type_owners]]\nname = \"filament-checked\"\nrank = \"bottom\"\ncriterion = \"FR-400\"\n",
    );
    policy.push_str(
        "\n[[outside_product_tooling]]\npackage = \"xtask\"\nticket = \"QSL-4431\"\nnormal = [\"filament-observation\", \"fsl-inspect\"]\n",
    );
    write(dir.path(), "spec/architecture/layering.toml", &policy);

    let mut external = Vec::new();
    for name in ["filament-checked", "filament-observation", "fsl-inspect"] {
        let package = tempfile::tempdir().unwrap();
        write(
            package.path(),
            "Cargo.toml",
            &format!("[package]\nname = {name:?}\nversion = \"0.1.0\"\nedition = \"2021\"\n"),
        );
        write(package.path(), "src/lib.rs", "");
        external.push(package);
    }
    (dir, external)
}

fn write_dependency_tables(root: &Path, package: &str, tables: &[(&str, &[(&str, &Path)])]) {
    let mut manifest =
        format!("[package]\nname = {package:?}\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    for &(table, dependencies) in tables {
        if dependencies.is_empty() {
            continue;
        }
        manifest.push_str(&format!("\n[{table}]\n"));
        for &(name, path) in dependencies {
            manifest.push_str(&format!("{name} = {{ path = {:?} }}\n", path));
        }
    }
    write(root, &format!("{package}/Cargo.toml"), &manifest);
}

fn write_dependencies(root: &Path, package: &str, dependencies: &[(&str, &Path)]) {
    write_dependency_tables(root, package, &[("dependencies", dependencies)]);
}

fn module_fixture() -> tempfile::TempDir {
    let dir = fixture();
    write(
        dir.path(),
        "spec/architecture/layering.toml",
        &format!(
            "{POLICY}\n[[module_rules]]\nname = \"semantics\"\nplan = \"spec/architecture/semantics-module-direction.toml\"\nupward = 0\nsideways = 0\n"
        ),
    );
    write(
        dir.path(),
        "spec/architecture/semantics-module-direction.toml",
        "source = \"fsl-semantics/src\"\n\
         [[crates]]\nname = \"model\"\nrank = 1\npaths = [\"model\"]\n\
         [[crates]]\nname = \"check\"\nrank = 2\npaths = [\"check\"]\n",
    );
    write(
        dir.path(),
        "fsl-semantics/src/lib.rs",
        "pub mod model;\npub mod check;\npub use model::Node;\n",
    );
    write(
        dir.path(),
        "fsl-semantics/src/model.rs",
        "pub struct Node;\n",
    );
    write(
        dir.path(),
        "fsl-semantics/src/check/mod.rs",
        "pub mod deep;\n",
    );
    write(
        dir.path(),
        "fsl-semantics/src/check/deep.rs",
        "use super::super::Node;\npub fn run(_: Node) {}\n",
    );
    dir
}

#[trace("QSL-4408", "FR-059-AC-20")]
#[test]
fn module_direction_rejects_a_new_reference_to_a_sideways_layer() {
    let dir = module_fixture();
    let plan = dir
        .path()
        .join("spec/architecture/semantics-module-direction.toml");
    let text = fs::read_to_string(&plan)
        .unwrap()
        .replace("rank = 2", "rank = 1");
    fs::write(plan, text).unwrap();
    write(
        dir.path(),
        "fsl-semantics/src/model.rs",
        "pub struct Node;\npub fn call() { crate::check::deep::run(crate::Node); }\n",
    );
    assert_result(
        run(dir.path()),
        1,
        "FAIL semantics sideways: 2 above ratchet 0",
    );
}

fn edge(root: &Path, from: &str, table: &str, target: &str, declaration: &str) {
    let path = root.join(format!("{from}/Cargo.toml"));
    let manifest = fs::read_to_string(&path).unwrap();
    fs::write(
        path,
        format!("{manifest}\n[{table}]\n{target} = {declaration}\n"),
    )
    .unwrap();
}

fn run(root: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args(["layering", "--fsl"])
        .arg(root)
        .output()
        .unwrap()
}

fn assert_result(output: Output, code: i32, message: &str) {
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(code), "{text}");
    assert!(text.contains(message), "expected {message:?}: {text}");
}

#[trace("QSL-4408", "FR-059-AC-20")]
#[test]
fn module_direction_accepts_references_toward_lower_layers() {
    let dir = module_fixture();
    assert_result(
        run(dir.path()),
        0,
        "module direction semantics: upward 0; sideways 0",
    );
}

#[trace("QSL-4408", "FR-059-AC-20")]
#[test]
fn module_direction_rejects_a_new_reference_toward_a_higher_layer() {
    let dir = module_fixture();
    write(
        dir.path(),
        "fsl-semantics/src/model.rs",
        "pub struct Node;\npub fn call_check() { crate::check::deep::run(crate::model::Node); }\n",
    );
    assert_result(
        run(dir.path()),
        1,
        "FAIL semantics upward: 1 above ratchet 0",
    );
}

#[trace("FR-059-AC-12")]
#[test]
fn editing_the_runtime_policy_changes_the_real_manifest_verdict() {
    let dir = fixture();
    edge(
        dir.path(),
        "upper",
        "dependencies",
        "lower",
        "{ path = \"../lower\" }",
    );
    assert_result(run(dir.path()), 0, "PASS");
    let edited = POLICY.replace("normal = [\"lower\"]", "normal = []");
    write(dir.path(), "spec/architecture/layering.toml", &edited);
    assert_result(
        run(dir.path()),
        1,
        "upper -> lower: forbidden normal dependency",
    );
    write(dir.path(), "spec/architecture/layering.toml", POLICY);
    assert_result(run(dir.path()), 0, "PASS");
}

#[trace("FR-059-AC-12", "FR-059-AC-13", "FR-400")]
#[test]
fn bottom_type_owner_is_global_but_outside_product_tooling_is_xtask_only() {
    let (dir, external) = special_scope_fixture();
    let checked = external[0].path();
    let observation = external[1].path();
    let inspect = external[2].path();
    let lower = dir.path().join("lower");

    // A normal dependency to the global bottom type owner passes without a
    // per-package allow row, including the exact-normal package.
    write_dependencies(
        dir.path(),
        "upper",
        &[("lower", &lower), ("filament-checked", checked)],
    );
    assert_result(run(dir.path()), 0, "PASS");

    // The same owner is available for test-only consumers.
    write_dependency_tables(
        dir.path(),
        "lower",
        &[("dev-dependencies", &[("filament-checked", checked)])],
    );
    assert_result(run(dir.path()), 0, "PASS");

    // The type-owner scope does not permit build dependencies.
    write_dependency_tables(
        dir.path(),
        "upper",
        &[
            (
                "dependencies",
                &[("lower", &lower), ("filament-checked", checked)],
            ),
            ("build-dependencies", &[("filament-checked", checked)]),
        ],
    );
    assert_result(
        run(dir.path()),
        1,
        "upper -> filament-checked: forbidden build dependency",
    );
    write_dependencies(
        dir.path(),
        "upper",
        &[("lower", &lower), ("filament-checked", checked)],
    );

    // Only xtask receives the repository-tool inputs, and only as normal deps.
    write_dependencies(
        dir.path(),
        "xtask",
        &[
            ("filament-observation", observation),
            ("fsl-inspect", inspect),
        ],
    );
    assert_result(run(dir.path()), 0, "PASS");

    write_dependency_tables(
        dir.path(),
        "xtask",
        &[("dev-dependencies", &[("filament-observation", observation)])],
    );
    assert_result(
        run(dir.path()),
        1,
        "xtask -> filament-observation: forbidden dev dependency",
    );

    write_dependency_tables(
        dir.path(),
        "xtask",
        &[("build-dependencies", &[("fsl-inspect", inspect)])],
    );
    assert_result(
        run(dir.path()),
        1,
        "xtask -> fsl-inspect: forbidden build dependency",
    );

    // Product packages do not inherit the tooling class.
    write_dependencies(
        dir.path(),
        "upper",
        &[
            ("lower", &lower),
            ("filament-checked", checked),
            ("filament-observation", observation),
        ],
    );
    assert_result(
        run(dir.path()),
        1,
        "upper -> filament-observation: forbidden normal dependency",
    );

    write_dependencies(
        dir.path(),
        "upper",
        &[
            ("lower", &lower),
            ("filament-checked", checked),
            ("fsl-inspect", inspect),
        ],
    );
    assert_result(
        run(dir.path()),
        1,
        "upper -> fsl-inspect: forbidden normal dependency",
    );
}

#[trace("FR-059-AC-12", "FR-059-AC-15")]
#[test]
fn dev_only_edges_cannot_be_used_as_normal_or_build_dependencies() {
    for (table, code, message) in [
        ("dev-dependencies", 0, "PASS"),
        (
            "dependencies",
            1,
            "lower -> upper: forbidden normal dependency",
        ),
        (
            "build-dependencies",
            1,
            "lower -> upper: forbidden build dependency",
        ),
    ] {
        let dir = fixture();
        edge(
            dir.path(),
            "lower",
            table,
            "upper",
            "{ path = \"../upper\" }",
        );
        assert_result(run(dir.path()), code, message);
    }
}

#[trace("FR-059-AC-15")]
#[test]
fn checker_cannot_import_the_producer_scc_kernel() {
    for (table, dependency_kind) in [("dependencies", "normal"), ("dev-dependencies", "dev")] {
        let dir = fixture();
        write(
            dir.path(),
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-replay\", \"fsl-analyze\"]\nresolver = \"2\"\n",
        );
        for name in ["fsl-replay", "fsl-analyze"] {
            write(
                dir.path(),
                &format!("{name}/Cargo.toml"),
                &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"),
            );
            write(dir.path(), &format!("{name}/src/lib.rs"), "");
        }
        let policy = POLICY
            .replace("lower", "fsl-replay")
            .replace("upper", "fsl-analyze")
            .replace("dev = [\"fsl-analyze\"]", "dev = []");
        write(dir.path(), "spec/architecture/layering.toml", &policy);
        edge(
            dir.path(),
            "fsl-replay",
            table,
            "fsl-analyze",
            "{ path = \"../fsl-analyze\" }",
        );
        assert_result(
            run(dir.path()),
            1,
            &format!("fsl-replay -> fsl-analyze: forbidden {dependency_kind} dependency"),
        );
    }
}

#[trace("FR-059-AC-15")]
#[test]
fn optional_target_specific_and_renamed_dependencies_are_not_hidden() {
    for (table, alias, declaration) in [
        (
            "dependencies",
            "upper",
            "{ path = \"../upper\", optional = true }",
        ),
        (
            "target.'cfg(target_os = \"none\")'.dependencies",
            "upper",
            "{ path = \"../upper\" }",
        ),
        (
            "dependencies",
            "disguised",
            "{ package = \"upper\", path = \"../upper\", optional = true }",
        ),
    ] {
        let dir = fixture();
        edge(dir.path(), "lower", table, alias, declaration);
        assert_result(
            run(dir.path()),
            1,
            "lower -> upper: forbidden normal dependency",
        );
    }
}

#[trace("FR-059-AC-13")]
#[test]
fn invalid_or_missing_policies_fail_instead_of_skipping_the_check() {
    for (policy, message) in [
        (
            POLICY.replace("version = 1", "version = 2"),
            "unknown layering policy version 2",
        ),
        (
            format!("unexpected = true\n{POLICY}"),
            "unknown field `unexpected`",
        ),
        (
            POLICY.replace("name = \"upper\"", "name = \"lower\""),
            "duplicate or empty package rule lower",
        ),
        (
            POLICY.replace("normal = [\"lower\"]", "normal = [\"lower\", \"lower\"]"),
            "duplicate normal policy edge lower",
        ),
        (
            POLICY.replace("normal = [\"lower\"]", "normal = [\"\"]"),
            "empty normal policy target",
        ),
        (
            POLICY.replace("dev = [\"upper\"]", "dev = [\"\"]"),
            "empty dev policy target",
        ),
        (
            POLICY.replace("build = []", "build = [\"\"]"),
            "empty build policy target",
        ),
        (
            POLICY.replace("normal = [\"lower\"]", "normal = [\"fsl-missing\"]"),
            "unknown normal policy target fsl-missing",
        ),
        (
            POLICY.replace("normal = [\"lower\"]", "normal = [\"unlisted\"]"),
            "unknown normal policy target unlisted",
        ),
    ] {
        let dir = fixture();
        write(dir.path(), "spec/architecture/layering.toml", &policy);
        assert_result(run(dir.path()), 2, message);
    }
    let dir = fixture();
    fs::remove_file(dir.path().join("spec/architecture/layering.toml")).unwrap();
    assert_result(run(dir.path()), 3, "layering.toml");
}

#[trace("FR-059-AC-13")]
#[test]
fn unlisted_third_party_policy_targets_are_valid() {
    let dir = fixture();
    let mut vendors = Vec::new();
    for name in ["serde", "base64"] {
        let vendor = tempfile::tempdir().unwrap();
        write(
            vendor.path(),
            "Cargo.toml",
            &format!(
                "[workspace]\n[package]\nname = {name:?}\nversion = \"0.1.0\"\nedition = \"2021\"\n"
            ),
        );
        write(vendor.path(), "src/lib.rs", "");
        vendors.push(vendor);
    }
    let policy = POLICY
        .replace("normal = []", "normal = [\"serde\"]")
        .replace("dev = [\"upper\"]", "dev = [\"upper\", \"base64\"]");
    write(dir.path(), "spec/architecture/layering.toml", &policy);
    let serde_path = format!("{{ path = {:?} }}", vendors[0].path());
    let base64_path = format!("{{ path = {:?} }}", vendors[1].path());
    edge(dir.path(), "lower", "dependencies", "serde", &serde_path);
    edge(
        dir.path(),
        "lower",
        "dev-dependencies",
        "base64",
        &base64_path,
    );
    assert_result(run(dir.path()), 0, "PASS");
}

#[trace("FR-059-AC-14")]
#[test]
fn policy_coverage_is_exact_for_the_workspace_members() {
    let dir = fixture();
    let missing = POLICY
        .split("[[packages]]")
        .take(2)
        .collect::<Vec<_>>()
        .join("[[packages]]")
        .replace("dev = [\"upper\"]", "dev = []");
    write(dir.path(), "spec/architecture/layering.toml", &missing);
    assert_result(
        run(dir.path()),
        1,
        "upper: workspace package has no layering policy",
    );
    write(dir.path(), "spec/architecture/layering.toml", &format!("{POLICY}\n[[packages]]\nname = \"absent\"\nlayer = \"tool\"\ncore = false\nnormal = []\ndev = []\nbuild = []\n"));
    assert_result(
        run(dir.path()),
        1,
        "absent: policy package is not a workspace member",
    );
    write(dir.path(), "spec/architecture/layering.toml", POLICY);
    write(
        dir.path(),
        "Cargo.toml",
        "[workspace]\nmembers = [\"lower\", \"upper\", \"new-layer\"]\nresolver = \"2\"\n",
    );
    write(
        dir.path(),
        "new-layer/Cargo.toml",
        "[package]\nname = \"new-layer\"\nversion = \"0.1.0\"\n",
    );
    write(dir.path(), "new-layer/src/lib.rs", "");
    assert_result(
        run(dir.path()),
        1,
        "new-layer: workspace package has no layering policy",
    );
}

#[trace("FR-059-AC-12")]
#[test]
fn exact_tables_reject_additions_and_missing_dependencies() {
    let dir = fixture();
    let exact = format!("{POLICY}\nexact_normal = [\"lower\"]\n");
    write(dir.path(), "spec/architecture/layering.toml", &exact);
    assert_result(
        run(dir.path()),
        1,
        "upper -> lower: required exact normal dependency missing",
    );
    edge(
        dir.path(),
        "upper",
        "dependencies",
        "lower",
        "{ path = \"../lower\" }",
    );
    assert_result(run(dir.path()), 0, "PASS");
    let exact = format!("{POLICY}\nexact_normal = []\n");
    write(dir.path(), "spec/architecture/layering.toml", &exact);
    assert_result(
        run(dir.path()),
        1,
        "upper -> lower: normal dependency outside exact policy",
    );
}

#[trace("FR-059-AC-12")]
#[test]
fn exact_and_no_build_rules_also_constrain_third_party_dependencies() {
    let dir = fixture();
    let vendor = tempfile::tempdir().unwrap();
    write(
        vendor.path(),
        "Cargo.toml",
        "[workspace]\n[package]\nname = \"third-party\"\nversion = \"0.1.0\"\n",
    );
    write(vendor.path(), "src/lib.rs", "");
    let declaration = format!("{{ path = {:?} }}", vendor.path());
    edge(
        dir.path(),
        "upper",
        "dependencies",
        "third-party",
        &declaration,
    );
    assert_result(run(dir.path()), 0, "PASS");
    write(
        dir.path(),
        "spec/architecture/layering.toml",
        &format!("{POLICY}\nexact_normal = []\n"),
    );
    assert_result(
        run(dir.path()),
        1,
        "upper -> third-party: normal dependency outside exact policy",
    );
    write(
        dir.path(),
        "spec/architecture/layering.toml",
        &format!("{POLICY}\nno_build = true\n"),
    );
    edge(
        dir.path(),
        "upper",
        "build-dependencies",
        "third-party",
        &declaration,
    );
    assert_result(
        run(dir.path()),
        1,
        "upper -> third-party: forbidden build dependency",
    );
}

#[trace("FR-068-AC-3")]
#[test]
fn semantics_cannot_depend_on_the_root_crate_even_for_tests() {
    let dir = fixture();
    for (directory, package) in [
        ("lower", "fsl-semantics"),
        ("upper", "filament-spec-language"),
    ] {
        write(
            dir.path(),
            &format!("{directory}/Cargo.toml"),
            &format!("[package]\nname = {package:?}\nversion = \"0.1.0\"\nedition = \"2021\"\n"),
        );
    }
    let mut policy: toml::Value =
        toml::from_str(include_str!("../../../../spec/architecture/layering.toml")).unwrap();
    let rules = policy["packages"].as_array_mut().unwrap();
    // Keep the real rules for the two owners. Other policy package names
    // remain known external identities so their unused allow-list targets
    // still validate in this small workspace.
    let mut other_packages = Vec::new();
    rules.retain(|rule| {
        let name = rule["name"].as_str().unwrap();
        if matches!(name, "fsl-semantics" | "filament-spec-language") {
            true
        } else {
            other_packages.push(toml::Value::String(name.to_owned()));
            false
        }
    });
    assert_eq!(rules.len(), 2, "both real package rules must be present");
    // This fixture has no semantics dependencies, so keep only the exact
    // normal-edge rule applicable to the real reduced manifest shape.
    rules
        .iter_mut()
        .find(|rule| rule["name"].as_str() == Some("fsl-semantics"))
        .unwrap()
        .as_table_mut()
        .unwrap()
        .remove("exact_normal");
    // This reduced fixture drops xtask, so drop its owner-scoped rule too.
    // Keeping it would make policy validation fail before the direction
    // assertion below can exercise the forbidden semantics -> root edge.
    let retained_packages = ["fsl-semantics", "filament-spec-language"];
    policy["outside_product_tooling"]
        .as_array_mut()
        .unwrap()
        .retain(|rule| {
            rule["package"]
                .as_str()
                .is_some_and(|package| retained_packages.contains(&package))
        });
    // The reduced Cargo workspace contains no module sources, so it must not
    // carry repository-wide source-tree rules into this fixture either.
    policy["module_rules"].as_array_mut().unwrap().clear();
    policy["external"]
        .as_array_mut()
        .unwrap()
        .extend(other_packages);
    write(
        dir.path(),
        "spec/architecture/layering.toml",
        &toml::to_string(&policy).unwrap(),
    );
    assert_result(run(dir.path()), 0, "PASS");
    edge(
        dir.path(),
        "lower",
        "dev-dependencies",
        "filament-spec-language",
        "{ path = \"../upper\" }",
    );
    assert_result(
        run(dir.path()),
        1,
        "fsl-semantics -> filament-spec-language: forbidden dev dependency",
    );
}
