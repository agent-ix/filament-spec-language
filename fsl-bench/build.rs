// SPDX-License-Identifier: AGPL-3.0-or-later

use std::env;
use std::path::Path;

fn main() {
    // Cargo's PROFILE describes the base profile. Both build-cache layouts
    // put the selected profile immediately above the build directory.
    let output = env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR for build scripts");
    let profile = Path::new(&output)
        .ancestors()
        .find(|path| path.ends_with("build"))
        .and_then(Path::parent)
        .and_then(Path::file_name)
        .and_then(|name| name.to_str())
        .unwrap_or("unknown");
    println!("cargo::rustc-env=FSL_BENCH_BUILD_PROFILE={profile}");
    println!("cargo::rerun-if-changed=build.rs");
}
