// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the containing FSL package version without a runtime dependency edge.

use std::{env, fs, path::PathBuf};

fn main() {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("manifest dir"));
    let fsl_manifest = manifest.join("../Cargo.toml");
    println!("cargo:rerun-if-changed={}", fsl_manifest.display());
    let source = fs::read_to_string(&fsl_manifest).expect("read the FSL workspace manifest");
    let parsed: toml::Value = source.parse().expect("parse the FSL workspace manifest");
    let version = parsed
        .get("package")
        .and_then(|package| package.get("version"))
        .and_then(toml::Value::as_str)
        .expect("the FSL root package has a version");
    println!("cargo:rustc-env=FSL_VERSION={version}");
}
