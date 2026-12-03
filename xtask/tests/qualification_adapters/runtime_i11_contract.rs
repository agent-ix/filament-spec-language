// SPDX-License-Identifier: AGPL-3.0-or-later
//! The absence of an isolated caller cannot qualify an I11 receipt as execution.

use std::ffi::OsString;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{qualify, Fixture};

#[test]
#[trace("FR-1061-AC-6")]
fn an_i11_fixture_without_its_isolated_caller_refuses_before_any_report() {
    let object = |bytes: &[u8]| serde_json::from_slice::<Value>(bytes).unwrap();
    let decision =
        include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/initial/decision.json");
    let grant = include_bytes!(
        "../../../fsl-conformance/tests/fixtures/runtime_i11/initial/authority-grant.json"
    );
    let request = include_bytes!(
        "../../../fsl-conformance/tests/fixtures/runtime_i11/initial/effect-request.json"
    );
    let receipt = include_bytes!(
        "../../../fsl-conformance/tests/fixtures/runtime_i11/initial/transport-receipt.json"
    );
    let key = include_bytes!(
        "../../../fsl-conformance/tests/fixtures/runtime_i11/initial/idempotency-key.json"
    );
    let input = json!({"contract_version":"filament.effect-decision/v1",
        "decision":object(decision),"authority_grant":object(grant),
        "idempotency_key":std::str::from_utf8(key).unwrap(),
        "effect_request":object(request),"receipt":object(receipt),
        "lineage":{"retries":[],"duplicates":[],"supersessions":[],"refusals":[]}});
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
    fixture.file(
        "input",
        "inputs/effect-decision.json",
        &serde_json::to_vec(&input).unwrap(),
    );
    fixture.file(
        "bytes",
        "inputs/manifest-selection.txt",
        include_bytes!(
            "../../../fsl-conformance/tests/fixtures/runtime_i11/initial/manifest-selection.txt"
        ),
    );
    fixture.file(
        "bytes",
        "inputs/now-ns.txt",
        include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_i11/initial/now-ns.txt"),
    );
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
        matches!(error, xtask::error::Error::QualificationHostRefusal { .. }),
        "schema, file and ordinary input refusals do not establish a missing-caller contract"
    );
}
