// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the containing FSL package version without a runtime dependency edge.

use std::{fs, path::Path};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fsl_manifest = manifest.join("../Cargo.toml");
    println!("cargo:rerun-if-changed={}", fsl_manifest.display());
    let source = fs::read_to_string(&fsl_manifest)?;
    let parsed: toml::Value = source.parse()?;
    let version = parsed
        .get("package")
        .and_then(|package| package.get("version"))
        .and_then(toml::Value::as_str)
        .ok_or("the FSL root manifest must declare package.version")?;
    println!("cargo:rustc-env=FSL_VERSION={version}");
    Ok(())
}
