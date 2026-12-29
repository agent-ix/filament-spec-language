// SPDX-License-Identifier: AGPL-3.0-or-later
//! Materialize a test program for an independently admitted Cargo build.

use std::fs;
use std::path::PathBuf;

use fsl_plan::aot::ContentDigest;
use fsl_plan::OpId;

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
