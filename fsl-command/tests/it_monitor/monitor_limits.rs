// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283: the emission and read-back of a clock-bearing monitor run are
//! bounded by the caller's `i2.*` and `emit.*` limits (QSL-4964).

use std::io::BufRead;

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, MonitorProviders, RunLimits};
use fsl_foundation::Setting;
use ix_trace_rs::trace;
use serde_json::json;

/// A timed rule whose checked package grows with `terms`: 90 terms emit just
/// over 1 MiB, under the published `i2.input_bytes` default.
fn program(terms: u32) -> String {
    let listed: Vec<String> = (1..=terms).map(|n| format!("o.n = {n}")).collect();
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.timed/v1\";\n\
         dimension Time;\n\
         unit position : Time = rational(1, 1);\n\
         record Reading {{ n: Int[0, 5000]; }}\n\
         function Listed using v(o: Reading): Boolean pure {{ {} }}\n\
         temporal Size using t over (o: Reading) clock \"observations\"\n  \
           on each (a: Reading) when (a.n = 0) {{ holds(not Listed(o)) }}\n",
        listed.join(" or ")
    )
}

/// The exit code of one streaming run of `program(terms)` under one limit,
/// with the refusal or stop document where the run reports no summary.
fn run(terms: u32, limit: Option<(Setting, u64)>) -> (u8, String) {
    let directory = tempfile::tempdir().expect("a private working directory");
    std::fs::write(directory.path().join("size.fsl"), program(terms))
        .expect("the source is written");
    let request = json!({"format": "native-monitor/1", "request": {
        "models": [],
        "program": {"source": {"file": "size.fsl", "authority": "test",
            "identity": "size", "document": "Size", "formal_revision": 1}},
        "clocks": {"observations": {"kind": "timed", "unit": "position"}},
        "clauses": [{"name": "Size"}],
        "trace": {"kind": "timed"}}});
    let path = directory.path().join("monitor.json");
    std::fs::write(&path, request.to_string()).expect("the request is written");
    let mut caller = command::CommandLimits::monitor(command::MonitorPreparationLimits {
        work: 16_777_216,
        storage: 268_435_456,
    });
    if let Some((setting, bound)) = limit {
        caller
            .set(setting, bound)
            .expect("monitor exposes the setting");
    }
    let records = "{\"observation\":{\"sample\":{\"n\":{\"integer\":\"0\"}}},\"stamp\":\"0\"}\n\
                   {\"end\":true}\n";
    let result = command::monitor(
        &path,
        std::io::Cursor::new(records.as_bytes()).split(b'\n'),
        &mut |_| {},
        MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &ProviderOptions::default(),
        },
        RunLimits::default(),
        &caller,
        &Cancel::new(),
    );
    match result {
        Ok(summary) => (summary.exit_code, summary.as_value().to_string()),
        Err(error) => (
            error.category().exit_code(),
            String::from_utf8(
                fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                    .expect("the outcome serializes"),
            )
            .expect("the outcome is text"),
        ),
    }
}

/// FR-283-AC-20: a package over 1 MiB runs with no limit given; a lowered
/// `i2.*` or `emit.*` ceiling stops the run naming that setting, never as a
/// defect of `packages`.
#[trace("FR-283-AC-20")]
#[test]
fn a_read_or_emit_ceiling_names_its_setting() {
    let (exit, document) = run(90, None);
    assert_eq!(exit, 0, "{document}");
    for (setting, bound, name) in [
        (Setting::I2InputBytes, 1_048_576, "i2.input_bytes"),
        (Setting::I2Nodes, 1, "i2.nodes"),
        (Setting::EmitOutputBytes, 1_048_576, "emit.output_bytes"),
        (Setting::I2Edges, 1, "i2.edges"),
        (Setting::I2Occurrences, 1, "i2.occurrences"),
        (Setting::I2Steps, 1, "i2.steps"),
        (Setting::I2NativeJoinStorage, 1, "i2.native_join_storage"),
        (Setting::I2ReadStorageBytes, 1, "i2.read_storage_bytes"),
    ] {
        let (exit, document) = run(90, Some((setting, bound)));
        assert_eq!(exit, 22, "{name}: {document}");
        assert!(document.contains(name), "{name}: {document}");
        assert!(!document.contains("strict-read"), "{name}: {document}");
    }
}
