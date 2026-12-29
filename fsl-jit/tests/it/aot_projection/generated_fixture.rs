// SPDX-License-Identifier: AGPL-3.0-or-later
//! Materialize a test program for an independently admitted Cargo build.

use std::fs;
use std::path::{Path, PathBuf};

use fsl_plan::aot::ContentDigest;
use fsl_plan::OpId;
use ix_trace_rs::trace;

pub(super) struct Files<'a> {
    pub(super) package: &'a [u8],
    pub(super) plan: &'a [u8],
    pub(super) identities: &'a [u8],
    pub(super) equality: &'a [u8],
    pub(super) cases: &'a [Case<'a>],
}

pub(super) struct Case<'a> {
    pub(super) request: &'a [u8],
    pub(super) expected: &'a [u8],
}

fn standalone_manifest(workspace: &str, checkout: &Path) -> String {
    let mut manifest = String::from(concat!(
        "[package]\n",
        "name = 'generated-aot-smoke'\n",
        "version = '0.0.0'\n",
        "edition = '2021'\n",
        "publish = false\n\n",
        "[workspace]\n\n",
        "[dependencies]\n",
    ));
    for local in [
        "fsl-eval",
        "fsl-foundation",
        "fsl-package",
        "fsl-plan",
        "fsl-semantics",
    ] {
        let path = checkout.join(local);
        let path = path.to_str().expect("UTF-8 workspace path");
        assert!(
            !path.contains(['\'', '\n', '\r']),
            "fixture Cargo path needs literal-string syntax"
        );
        manifest.push_str(&format!("{local} = {{ path = '{path}' }}\n"));
    }
    for upstream in [
        "filament-canonical",
        "filament-eval",
        "filament-exact",
        "filament-semantic-value",
    ] {
        let prefix = format!("{upstream} = {{ git =");
        let pinned = workspace
            .lines()
            .find(|line| line.starts_with(&prefix))
            .expect("workspace owns the exact dependency pin");
        manifest.push_str(pinned);
        manifest.push('\n');
    }
    manifest
}

fn has_direct_dependency(manifest: &str, dependency: &str) -> bool {
    let document: toml::Value = manifest
        .parse()
        .expect("Cargo manifest fixture is valid TOML");
    document
        .get("dependencies")
        .and_then(toml::Value::as_table)
        .is_some_and(|dependencies| {
            dependencies.iter().any(|(dependency_key, declaration)| {
                let package = declaration
                    .as_table()
                    .and_then(|table| table.get("package"))
                    .and_then(toml::Value::as_str)
                    .unwrap_or(dependency_key);
                package == dependency
            })
        })
}

#[cfg(test)]
mod dependency_inspection_tests {
    use super::has_direct_dependency;

    #[test]
    #[trace("FR-1059-AC-4")]
    fn direct_dependency_inspection_checks_renamed_packages() {
        let manifest = "[dependencies]\nmodel_alias = { package = 'filament-contract-model', version = '1' }\n";
        assert!(has_direct_dependency(manifest, "filament-contract-model"));
        assert!(!has_direct_dependency(manifest, "filament-contract-ir"));

        let table_form = "[dependencies.filament-contract-model]\nversion = '1'\n";
        assert!(has_direct_dependency(table_form, "filament-contract-model"));
    }
}

pub(super) fn write_if_selected(
    files: Files<'_>,
    package_digest: ContentDigest,
    plan_digest: ContentDigest,
    op: OpId,
) {
    let Some(directory) = std::env::var_os("FSL_AOT_SMOKE_CRATE") else {
        return;
    };
    let directory = PathBuf::from(directory);
    let checkout = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("FSL checkout")
        .to_path_buf();
    fs::create_dir(&directory).expect("fresh standalone fixture directory");
    fs::create_dir(directory.join("src")).expect("standalone fixture source directory");

    let workspace =
        fs::read_to_string(checkout.join("Cargo.toml")).expect("FSL workspace dependencies");
    let manifest = standalone_manifest(&workspace, &checkout);
    fs::write(directory.join("Cargo.toml"), manifest).expect("standalone Cargo manifest");
    fs::copy(checkout.join("Cargo.lock"), directory.join("Cargo.lock"))
        .expect("seed the identical dependency resolution");
    fs::copy(
        checkout.join("rust-toolchain.toml"),
        directory.join("rust-toolchain.toml"),
    )
    .expect("same named toolchain");
    let source = include_str!("child.rs.in")
        .replace("PACKAGE_DIGEST_LITERAL", &package_digest.to_string())
        .replace("PLAN_DIGEST_LITERAL", &plan_digest.to_string());
    fs::write(directory.join("src/main.rs"), source).expect("generated Rust launcher");
    let body = include_str!("body.rs.in").replace("OPERATION_INDEX_LITERAL", &op.0.to_string());
    fs::write(directory.join("src/body.rs"), body).expect("generated Rust function body");
    for (path, bytes) in [
        ("package.qpkg", files.package),
        ("plan.json", files.plan),
        ("identities.json", files.identities),
        ("equality.json", files.equality),
    ] {
        fs::write(directory.join(path), bytes).expect("exact fixture member");
    }
    fs::write(directory.join("case-count"), files.cases.len().to_string())
        .expect("fixture case count");
    for (index, case) in files.cases.iter().enumerate() {
        fs::write(directory.join(format!("request-{index}.bin")), case.request)
            .expect("exact request member");
        fs::write(
            directory.join(format!("expected-{index}.json")),
            case.expected,
        )
        .expect("exact expected-result member");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[trace("FR-1059-AC-4")]
    #[test]
    fn launcher_and_emitted_child_have_no_direct_driver_codegen_or_ir_edges() {
        let checkout = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("FSL checkout")
            .to_path_buf();
        let workspace = fs::read_to_string(checkout.join("Cargo.toml"))
            .expect("FSL workspace dependency graph");
        let child_manifest = standalone_manifest(&workspace, &checkout);
        let launcher_manifest = fs::read_to_string(checkout.join("fsl-plan/Cargo.toml"))
            .expect("FSL launcher dependency graph");
        let child_source = include_str!("child.rs.in");

        for dependency in [
            "filament-driver",
            "filament-contract-codegen",
            "filament-contract-ir",
            "filament-contract-model",
        ] {
            assert!(
                !has_direct_dependency(&launcher_manifest, dependency),
                "launcher directly depends on {dependency}"
            );
            assert!(
                !has_direct_dependency(&child_manifest, dependency),
                "emitted child directly depends on {dependency}"
            );
        }
        for crate_name in [
            "filament_driver",
            "filament_contract_codegen",
            "filament_contract_ir",
            "filament_contract_model",
        ] {
            assert!(
                !child_source.contains(crate_name),
                "emitted child imports {crate_name}"
            );
        }
    }
}
