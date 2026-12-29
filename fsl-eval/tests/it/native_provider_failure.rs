// SPDX-License-Identifier: AGPL-3.0-or-later
//! External compile controls for the optional verifier failure boundary.

use std::process::{Command, Output};

use ix_trace_rs::trace;

#[path = "../../../tests/support/cargo_artifacts.rs"]
mod cargo_artifacts;
use cargo_artifacts::{dependency_dirs, newest_rlib, search_arguments};

const PROVIDER: &str = r#"
use fsl_eval::simulation::{
    ExpansionFailure, NativeCandidatePhaseReply, NativeCandidatePhaseStop,
    NativeCandidatePhaseVerifier, NativeCandidateVerifierBinding, NativeCandidateVerifierError,
    NativeParentOrdinal, NativePreparedCandidateBatch, NativeRowOrdinal,
};

pub struct ExternalVerifier(NativeCandidateVerifierBinding);

impl NativeCandidatePhaseVerifier for ExternalVerifier {
    type ProviderError = NativeCandidatePhaseStop;

    fn binding(&self) -> &NativeCandidateVerifierBinding {
        &self.0
    }

    fn verify(
        &self,
        _: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeCandidateVerifierError<Self::ProviderError>> {
        let fault = NativeCandidatePhaseStop::enumeration_at(
            NativeParentOrdinal(0),
            NativeRowOrdinal(0),
            ExpansionFailure::allocation(4096),
        );
        Err(NativeCandidateVerifierError::Provider(fault))
    }
}
"#;

fn compile_provider(source: &str) -> Output {
    let directory = tempfile::tempdir().expect("compile control directory");
    let file = directory.path().join("external_verifier.rs");
    std::fs::write(&file, source).expect("compile control source");
    let dependencies = dependency_dirs();
    let rlib = newest_rlib(&dependencies, "fsl_eval");
    Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .args([
            "--edition=2021",
            "--crate-type=lib",
            "--emit=metadata",
            "--error-format=short",
        ])
        .args(search_arguments(&dependencies))
        .arg("--extern")
        .arg(format!("fsl_eval={}", rlib.display()))
        .arg("--out-dir")
        .arg(directory.path())
        .arg(file)
        .output()
        .expect("Rust compiler runs the external control")
}

#[test]
#[trace("FR-1070-AC-16")]
fn stop_payload_compiles_as_an_operational_provider_error() {
    let output = compile_provider(PROVIDER);
    assert!(
        output.status.success(),
        "the external verifier can carry the payload as Provider(E): {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
#[trace("FR-1070-AC-16")]
fn classifying_provider_failure_as_a_semantic_stop_does_not_compile() {
    let source = PROVIDER.replace(
        "NativeCandidateVerifierError::Provider(fault)",
        "NativeCandidateVerifierError::SemanticStop(fault)",
    );
    let output = compile_provider(&source);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "the semantic site compiled");
    assert!(
        stderr.lines().any(|line| line.contains("error[E0599]")
            && line.contains("SemanticStop")
            && line.contains("NativeCandidateVerifierError")),
        "expected a missing SemanticStop variant on the verifier error, got: {stderr}"
    );
}
