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
            fsl_qualification::error::Error::QualificationHostRefusal {
                cause: fsl_qualification::error::QualificationCause::MissingI11Caller,
                locus: fsl_qualification::error::QualificationLocus::I11Caller,
            }
        ),
        "schema, file and ordinary input refusals do not establish a missing-caller contract"
    );
}

#[test]
#[trace("FR-1061-AC-6", "FR-563-AC-9", "FR-563-AC-17")]
fn native_caller_descriptor_is_not_selected_beside_a_genuine_function() {
    use filament_eval::ExecutionBackendChoice;
    use filament_exact::Cancel;
    use fsl_qualification::test_support::InterpreterBackedJit;
    use fsl_qualification::{run_parity, BackendEntry, ParityInputs, ParityLimits};

    let mut fixture = Fixture::new(
        "runtime",
        "run",
        concat!(
            "language \"ix:native\" edition \"1-draft\";\n",
            "profile v = \"filament.value.complete/v1\";\n",
            "function inc using v(x: Int[0,9]): Int[0,10] pure { x + 1 }\n"
        ),
        json!({"disposition":"value","value":{}}),
    );
    fixture.file(
        "call",
        "inputs/call.json",
        br#"{"function":"inc","arguments":[{"kind":"integer","decimal":"4"}],"value_limits":{}}"#,
    );
    std::fs::write(
        fixture.corpus.join("inputs/i11-descriptor.json"),
        include_bytes!(
            "../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/descriptor.json"
        ),
    )
    .unwrap();
    std::fs::write(fixture.corpus.join("inputs/manifest-selection.txt"), include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/initial/manifest-selection.txt")).unwrap();
    fixture.value["vectors"].as_array_mut().unwrap().push(json!({"id":"native-caller-no-function","subject":{"consumer_type":"runtime","operation":"run"},"applicability":{"consumer_types":["runtime"]},"input":{"files":[{"kind":"input","path":"inputs/i11-descriptor.json"},{"kind":"bytes","path":"inputs/manifest-selection.txt"}]},"expected":{"disposition":"value","value":null}}));
    fixture.write();
    let interpreter = InterpreterBackedJit;
    let backends: [BackendEntry<'_>; 1] = [(ExecutionBackendChoice::Jit, &interpreter, None)];
    let report = run_parity(
        &backends,
        &ParityInputs {
            count: 0,
            ..ParityInputs::new(&fixture.corpus)
        },
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(report.units, 1);
    // Includes the authored refusal vector the capability requires.
    assert_eq!(report.not_selected, 2);
    assert_eq!(report.backends[0].compared, 1);
    assert_eq!(report.backends[0].total_findings, 0);
    assert!(report.unbuildable.is_empty());
    assert_eq!(report.exit_code(), 0);
}
