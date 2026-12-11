// SPDX-License-Identifier: AGPL-3.0-or-later

//! FR-400-AC-5: a moved value has no resolving path through its former owner.
use crate::support::cargo_artifacts::{dependency_dirs, newest_rlib, search_arguments};
use ix_trace_rs::trace;
use std::process::Command;

#[test]
#[trace("FR-400-AC-5")]
fn moved_checked_and_plain_values_have_no_fsl_paths() {
    let dependencies = dependency_dirs();
    let temp_dir = tempfile::tempdir().expect("temporary compile-fail directory");
    let temp_path = temp_dir.path();

    let fsl_semantics_rlib = newest_rlib(&dependencies, "fsl_semantics");
    let public_source = temp_path.join("public_path.rs");
    std::fs::write(
        &public_source,
        "use fsl_semantics::check::SourceCheckedGraph as PublicGraph;\npub fn public_path(_: Option<PublicGraph>) {}\n",
    )
    .expect("public-path source");
    let public_output = Command::new("rustc")
        .arg("--edition=2021")
        .arg("--crate-type=lib")
        .arg("--crate-name")
        .arg("fr400_public_path_probe")
        .arg(&public_source)
        .arg("--extern")
        .arg(format!("fsl_semantics={}", fsl_semantics_rlib.display()))
        .args(search_arguments(&dependencies))
        .arg("--out-dir")
        .arg(temp_path)
        .output()
        .expect("rustc public-path invocation");
    assert!(
        public_output.status.success(),
        "checker record path should compile: {}",
        String::from_utf8_lossy(&public_output.stderr)
    );

    let old_paths = [
        ("fsl_semantics", "fsl_semantics::CheckedBody"),
        ("fsl_semantics", "fsl_semantics::CheckedGraph"),
        ("fsl_semantics", "fsl_semantics::CheckedNode"),
        ("fsl_semantics", "fsl_semantics::check::CheckedBody"),
        ("fsl_semantics", "fsl_semantics::check::CheckedGraph"),
        ("fsl_semantics", "fsl_semantics::model::key::DeclarationKey"),
        // The FSL-specific bound kind remains in F: its `finite_kind` method
        // is not part of SV's similarly named plain-value enum.
        (
            "fsl_foundation",
            "fsl_foundation::identity_limits::IdentityLimits",
        ),
        ("fsl_foundation", "fsl_foundation::IdentityLimits"),
        (
            "fsl_foundation",
            "fsl_foundation::source::provenance::OccurrenceKey",
        ),
        ("fsl_foundation", "fsl_foundation::bound::DomainKey"),
        ("fsl_foundation", "fsl_foundation::bound::TemporalInterval"),
        ("fsl_foundation", "fsl_foundation::bound::TimedInterval"),
        ("fsl_foundation", "fsl_foundation::memory::MemoryModelName"),
        ("fsl_foundation", "fsl_foundation::MemoryModelName"),
        ("fsl_foundation", "fsl_foundation::selection::DefinitionRef"),
        (
            "fsl_foundation",
            "fsl_foundation::selection::ProfileSelection",
        ),
        ("fsl_forms", "fsl_forms::StateClauseKind"),
        ("fsl_forms", "fsl_forms::ProtocolNodeKind"),
        ("fsl_forms", "fsl_forms::TemporalOperator"),
        ("fsl_forms", "fsl_forms::TemporalNodeId"),
        ("fsl_forms", "fsl_forms::FairnessKind"),
        ("fsl_forms", "fsl_forms::FairnessGranularity"),
        ("fsl_forms", "fsl_forms::AccessOrdering"),
        ("fsl_forms", "fsl_forms::ChannelCapacity"),
        ("fsl_forms", "fsl_forms::ChannelDelivery"),
        ("fsl_forms", "fsl_forms::ChannelOverflow"),
        ("fsl_forms", "fsl_forms::LossSelector"),
    ];

    for (crate_name, old_path) in old_paths {
        let source = temp_path.join("old_path.rs");
        std::fs::write(
            &source,
            format!("use {old_path} as OldValue;\npub fn old_path(_: Option<OldValue>) {{}}\n"),
        )
        .expect("compile-fail source");
        let rlib = newest_rlib(&dependencies, crate_name);
        let output = Command::new("rustc")
            .arg("--edition=2021")
            .arg("--crate-type=lib")
            .arg("--crate-name")
            .arg("fr400_old_path_probe")
            .arg(&source)
            .arg("--extern")
            .arg(format!("{crate_name}={}", rlib.display()))
            .args(search_arguments(&dependencies))
            .arg("--out-dir")
            .arg(temp_path)
            .output()
            .expect("rustc compile-fail invocation");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "moved value path {old_path} still resolves"
        );
        assert!(
            stderr.contains("unresolved import")
                || stderr.contains("not found in")
                || stderr.contains("private"),
            "expected unresolved old path {old_path}, got: {stderr}"
        );
    }
}
