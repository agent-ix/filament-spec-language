// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable independently authored native Runtime packet assets.

/// The exact tracked packet bytes from the publication recorded in ORIGIN.json.
/// Schemas and production dependency selection remain with their official owners.
pub fn file(name: &str) -> Option<&'static [u8]> {
    match name {
        "run-014-model.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-014-model.json"
        )),
        "run-014-positive-expected.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-014-positive-expected.json"
        )),
        "run-014-positive-run.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-014-positive-run.json"
        )),
        "run-014-refusal-expected.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-014-refusal-expected.json"
        )),
        "run-014-refusal-run.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-014-refusal-run.json"
        )),
        "run-014-start.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-014-start.json"
        )),
        "run-014.native" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-014.native"
        )),
        "run-017-model.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-017-model.json"
        )),
        "run-017-positive-expected.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-017-positive-expected.json"
        )),
        "run-017-positive-run.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-017-positive-run.json"
        )),
        "run-017-refusal-expected.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-017-refusal-expected.json"
        )),
        "run-017-refusal-run.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-017-refusal-run.json"
        )),
        "run-017-start.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-017-start.json"
        )),
        "run-017.native" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-017.native"
        )),
        "run-019-expected.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-019-expected.json"
        )),
        "run-019-positive-run.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-019-positive-run.json"
        )),
        "run-019-refusal-run.json" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-019-refusal-run.json"
        )),
        "run-019.native" => Some(include_bytes!(
            "../../fsl-conformance/tests/fixtures/specialized_runtime/run-019.native"
        )),
        _ => None,
    }
}
