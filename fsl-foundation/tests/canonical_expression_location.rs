// SPDX-License-Identifier: AGPL-3.0-or-later

//! FR-273-AC-51 compile-resolution assertion for the shared evaluation interface.
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use ix_trace_rs::trace;
use std::process::Command;

#[path = "../../tests/support/cargo_artifacts.rs"]
mod cargo_artifacts;
use cargo_artifacts::{dependency_dirs, newest_rlib, search_arguments};

#[test]
#[trace("TC-748", "FR-273-AC-51")]
fn evaluation_location_interface_resolves_from_semantic_value_owner() {
    fn resolved_types(_: Option<ExpressionLocation>, _: Option<ExpressionOwner>) {}

    resolved_types(None, None);

    let dependency_dirs = dependency_dirs();
    let semantic_value_rlib = newest_rlib(&dependency_dirs, "filament_semantic_value");
    let temp_dir = std::env::temp_dir().join(format!("fsl-fr273-ac51-{}", std::process::id()));
    std::fs::create_dir_all(&temp_dir).expect("temporary compile-fail directory");

    for old_type in ["Location", "Origin"] {
        let source = temp_dir.join(format!("missing_{old_type}.rs"));
        std::fs::write(
            &source,
            format!("use filament_semantic_value::location::{old_type};\npub fn unresolved(_: {old_type}) {{}}\n"),
        )
        .expect("compile-fail source");
        let output = Command::new("rustc")
            .arg("--edition=2021")
            .arg("--crate-type=lib")
            .arg("--crate-name")
            .arg(format!("missing_{old_type}"))
            .arg(&source)
            .arg("--extern")
            .arg(format!(
                "filament_semantic_value={}",
                semantic_value_rlib.display()
            ))
            .args(search_arguments(&dependency_dirs))
            .arg("--out-dir")
            .arg(&temp_dir)
            .output()
            .expect("rustc compile-fail invocation");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "old type path {old_type} resolved"
        );
        assert!(
            stderr.contains("E0432") && stderr.contains(old_type),
            "expected unresolved import of {old_type}, got: {stderr}",
        );
    }

    std::fs::remove_dir_all(temp_dir).expect("remove temporary compile-fail directory");
}
