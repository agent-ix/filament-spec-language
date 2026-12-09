// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the protocol_conformance tests that other binaries use. A binary that does not hold those tests loads this file as `crate::protocol_conformance`.

use serde_json::json;
use serde_json::Value;

/// A closed-or-not recording of the order fixture: `Placed`, `Got`, `Ship`
/// and `finish`, with the closure record `closure`.
pub(crate) fn order_recording(closure: Value) -> Value {
    crate::recording_fixture::complete_origin_document(
        json!({
            "format": "filament.protocol-recording/1",
            "identity": crate::recording_fixture::recording_identity(),
            "protocol": "Flow",
            "observations": [
                {"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer",
                 "instance": crate::recording_fixture::observation_instance(), "keys": {"message": "m-1", "delivery": "d-1"},
                 "record": {"ok": true}},
                {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
                 "instance": crate::recording_fixture::observation_instance(), "keys": {"message": "m-1", "delivery": "d-1"},
                 "record": {"ok": true}},
                {"kind": "case", "node": "Flow::Main::Decide::yes", "role": "Seller",
                 "instance": crate::recording_fixture::observation_instance(), "keys": {}},
                {"kind": "finish", "node": "Flow::Done", "role": "Seller",
                 "instance": crate::recording_fixture::observation_instance(), "keys": {}, "record": {"zz": true}}
            ],
            "local_order": {"Buyer": [0], "Seller": [1, 2, 3]},
            "correlations": [{"send": 0, "receive": 1}],
            "closure": closure
        }),
        crate::recording_fixture::workflow_instance(),
        &[],
    )
}

/// The required premises of instance `w-1` of the order fixture.
pub(crate) fn order_premises() -> Value {
    json!([
        {"kind": "execution", "node": "Flow::Done"},
        {"kind": "branch", "node": "Flow::Main::Decide::no"},
        {"kind": "branch", "node": "Flow::Main::Decide::yes"}
    ])
}

pub(crate) fn recording_member() -> Value {
    json!({"recording": {"authority": "test", "identity": "recording"}})
}
