// SPDX-License-Identifier: AGPL-3.0-or-later

//! FR-400-AC-5: a moved value has no resolving path through its former owner.
use ix_trace_rs::trace;
use std::process::Command;

#[test]
#[trace("FR-400-AC-5")]
fn moved_checked_and_plain_values_have_no_fsl_paths() {
    let dependency_dir = std::env::current_exe()
        .expect("test executable path")
        .parent()
        .expect("test executable directory")
        .to_owned();
    let temp_dir = tempfile::tempdir().expect("temporary compile-fail directory");
    let temp_path = temp_dir.path();

    let old_paths = [
        ("fsl_semantics", "fsl_semantics::check::CheckedBody"),
        ("fsl_semantics", "fsl_semantics::check::CheckedGraph"),
        ("fsl_semantics", "fsl_semantics::model::key::DeclarationKey"),
        (
            "fsl_foundation",
            "fsl_foundation::identity_limits::IdentityLimits",
        ),
        ("fsl_foundation", "fsl_foundation::IdentityLimits"),
        ("fsl_foundation", "fsl_foundation::absence::AbsenceMode"),
        ("fsl_foundation", "fsl_foundation::node_wire::WireNodeId"),
        (
            "fsl_foundation",
            "fsl_foundation::source::provenance::OccurrenceKey",
        ),
        ("fsl_foundation", "fsl_foundation::bound::DomainKey"),
        ("fsl_foundation", "fsl_foundation::bound::DomainKind"),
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
        ("fsl_forms", "fsl_forms::syntax::StateClauseKind"),
        ("fsl_forms", "fsl_forms::ProtocolNodeKind"),
        ("fsl_forms", "fsl_forms::syntax::ProtocolNodeKind"),
        ("fsl_forms", "fsl_forms::TemporalOperator"),
        ("fsl_forms", "fsl_forms::syntax::TemporalOperator"),
        ("fsl_forms", "fsl_forms::TemporalNodeId"),
        ("fsl_forms", "fsl_forms::syntax::TemporalNodeId"),
        ("fsl_forms", "fsl_forms::FairnessKind"),
        ("fsl_forms", "fsl_forms::syntax::FairnessKind"),
        ("fsl_forms", "fsl_forms::FairnessGranularity"),
        ("fsl_forms", "fsl_forms::syntax::FairnessGranularity"),
        ("fsl_forms", "fsl_forms::AccessOrdering"),
        ("fsl_forms", "fsl_forms::protocol_control::AccessOrdering"),
        ("fsl_forms", "fsl_forms::ChannelCapacity"),
        ("fsl_forms", "fsl_forms::protocol_control::ChannelCapacity"),
        ("fsl_forms", "fsl_forms::ChannelDelivery"),
        ("fsl_forms", "fsl_forms::protocol_control::ChannelDelivery"),
        ("fsl_forms", "fsl_forms::ChannelOverflow"),
        ("fsl_forms", "fsl_forms::protocol_control::ChannelOverflow"),
        ("fsl_forms", "fsl_forms::LossSelector"),
        ("fsl_forms", "fsl_forms::protocol_control::LossSelector"),
    ];

    for (crate, old_path) in old_paths {
        let source = temp_path.join("old_path.rs");
        std::fs::write(
            &source,
            format!("use {old_path} as OldValue;\npub fn old_path(_: Option<OldValue>) {{}}\n"),
        )
        .expect("compile-fail source");
        let mut rlibs = std::fs::read_dir(&dependency_dir)
            .expect("dependency directory")
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .filter(|path| {
                path.file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(|name| {
                        name.starts_with(&format!("lib{crate}-")) && name.ends_with(".rlib")
                    })
            })
            .collect::<Vec<_>>();
        rlibs.sort();
        let rlib = rlibs
            .into_iter()
            .next()
            .unwrap_or_else(|| panic!("compiled {crate} rlib for {old_path}"));
        let output = Command::new("rustc")
            .arg("--edition=2021")
            .arg("--crate-type=lib")
            .arg("--crate-name")
            .arg("fr400_old_path_probe")
            .arg(&source)
            .arg("--extern")
            .arg(format!("{crate}={}", rlib.display()))
            .arg("-L")
            .arg(format!("dependency={}", dependency_dir.display()))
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
            stderr.contains("unresolved import") || stderr.contains("not found in"),
            "expected unresolved old path {old_path}, got: {stderr}"
        );
    }
}
