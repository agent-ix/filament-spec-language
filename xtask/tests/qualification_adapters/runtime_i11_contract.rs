// SPDX-License-Identifier: AGPL-3.0-or-later
//! The absence of an isolated caller refuses an original I11 descriptor.

use std::ffi::OsString;

use ix_trace_rs::trace;
use serde_json::json;

use super::{qualify, Fixture};

#[test]
#[trace("FR-1061-AC-6")]
fn an_i11_fixture_without_its_isolated_caller_refuses_before_any_report() {
    // The expected value is unreachable: this test requires preflight refusal,
    // and supplies no invented native caller-result or semantic negative oracle.
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        concat!(
            "language \"ix:native\" edition \"1-draft\";\n",
            "profile v = \"filament.value.complete/v1\";\n",
            "function supplied using v(): Boolean pure { true }\n"
        ),
        json!({"disposition":"value","value":{}}),
    );
    fixture.value["vectors"][0]["id"] = json!("V1-RUN-020-unbound-caller");
    fixture.value["vectors"][0]["capability_id"] = json!("V1-RUN-020");
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!("V1-RUN-020");
    fixture.file(
        "input",
        "inputs/descriptor.json",
        include_bytes!(
            "../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/descriptor.json"
        ),
    );
    let files: &[(&str, &[u8])] = &[
        ("producer.json", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/producer.json")),
        ("initial/manifest-selection.txt", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/manifest-selection.txt")),
        ("initial/decision.json", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/decision.json")),
        ("initial/authority-grant.json", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/authority-grant.json")),
        ("initial/idempotency-key.json", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/idempotency-key.json")),
        ("initial/effect-request.json", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/effect-request.json")),
        ("initial/transport-receipt.json", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/transport-receipt.json")),
        ("initial/now-ns.txt", include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/now-ns.txt")),
    ];
    // These are the independent descriptor's complete listed raw references,
    // not a receipt assembled into a substitute executable request.
    let listed: Vec<String> = serde_json::from_slice(include_bytes!(
        "../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/listed-inputs.json"
    ))
    .unwrap();
    assert_eq!(files.len(), listed.len());
    for (path, bytes) in files {
        assert!(listed.iter().any(|reference| reference == path));
        let path = format!("inputs/{path}");
        std::fs::create_dir_all(fixture.corpus.join(&path).parent().unwrap()).unwrap();
        fixture.file("bytes", &path, bytes);
    }
    fixture.write();
    let result = qualify(
        &fixture.fspec,
        vec![
            OsString::from("--corpus"),
            fixture.corpus.clone().into_os_string(),
        ],
    );
    let error = match result {
        Err(error) => error,
        Ok(execution) => panic!(
            "an isolated caller is required before any corpus/matrix/parity report: {}",
            execution.outcome.stdout
        ),
    };
    assert_eq!(error.exit_code(), 2);
    assert!(
        matches!(
            error,
            xtask::error::Error::QualificationHostRefusal {
                cause: xtask::error::QualificationCause::MissingI11Caller,
                locus: xtask::error::QualificationLocus::I11Caller,
            }
        ),
        "schema, file and ordinary input refusals do not establish a missing-caller contract"
    );
}
