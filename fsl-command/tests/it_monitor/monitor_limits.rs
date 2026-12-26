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
    run_values(terms, limit, &["0"])
}

/// [`run`] over one observation per value of `n`, stamped in order.
fn run_values(terms: u32, limit: Option<(Setting, u64)>, values: &[&str]) -> (u8, String) {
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
    let mut records = String::new();
    for (stamp, n) in values.iter().enumerate() {
        records.push_str(&format!(
            "{{\"observation\":{{\"sample\":{{\"n\":{{\"integer\":\"{n}\"}}}}}},\"stamp\":\"{stamp}\"}}\n"
        ));
    }
    records.push_str("{\"end\":true}\n");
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
    ] {
        let (exit, document) = run(90, Some((setting, bound)));
        assert_eq!(exit, 22, "{name}: {document}");
        assert!(document.contains(name), "{name}: {document}");
        assert!(!document.contains("strict-read"), "{name}: {document}");
    }
}

/// A run that admitted none of the records it was given has judged nothing:
/// it does not exit 0.
#[trace("FR-644-AC-38")]
#[test]
fn a_stream_whose_every_record_is_refused_does_not_succeed() {
    let (exit, document) = run_values(1, None, &["x", "y"]);
    assert!(document.contains("\"refused\":2"), "{document}");
    assert_eq!(exit, 20, "{document}");
}

/// A caller's `value.*` setting bounds the values the monitor reads: an
/// integer wider than the bound is refused at its record.
#[trace("FR-255-AC-32")]
#[test]
fn a_value_setting_bounds_the_monitored_records() {
    let (exit, document) = run_values(1, Some((Setting::ValueIntegerBits, 8)), &["4096"]);
    assert!(document.contains("\"refused\":1"), "{document}");
    assert_eq!(exit, 20, "{document}");
}

/// An event-position clause over a progress-carrying trace reads each record
/// as it arrives: a breach after the last progress assertion is a violation
/// at that record, not the verdict the assertion left.
#[trace("FR-643-AC-12")]
#[test]
fn a_record_after_the_last_progress_assertion_is_read() {
    const PROFILE: &str = "filament.temporal.event-position.false-extension/v1";
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile e = \"{PROFILE}\";\n\
         record R {{ ok: Boolean; }}\n\
         temporal Ok using e over (r: R) clock \"c\" on each (a: R) {{ always[0,0] holds(r.ok) }}\n"
    );
    let record = |ok: bool| json!({"observation": {"sample": {"ok": {"boolean": ok}}}}).to_string();
    let progress = json!({"progress": {"watermark": 0, "completeness": "incomplete",
        "scope": "open", "execution": "open"}})
    .to_string();
    let (exit, document) = crate::monitor_verdicts::stream(
        &source,
        "Ok",
        json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
        json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
            "binding": {"profile": PROFILE, "clock": "c",
                "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
        &[record(true), progress, record(false)],
    );
    assert_eq!(exit, 10, "{document}");
}

/// A checkpoint record is no observation: a checkpointed stream whose every
/// observation was refused has still judged nothing.
#[trace("FR-644-AC-38")]
#[test]
fn a_checkpoint_does_not_make_an_all_refused_stream_succeed() {
    const PROFILE: &str = "filament.temporal.event-position.false-extension/v1";
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile e = \"{PROFILE}\";\n\
         record R {{ ok: Boolean; }}\n\
         temporal Ok using e over (r: R) clock \"c\" on each (a: R) {{ always[0,0] holds(r.ok) }}\n"
    );
    let bad = json!({"observation": {"sample": {"ok": {"integer": "1"}}}}).to_string();
    let (exit, document) = crate::monitor_verdicts::stream(
        &source,
        "Ok",
        json!({"c": {"kind": "event_position", "sequence_authority": "c"}}),
        json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
            "binding": {"profile": PROFILE, "clock": "c",
                "parameters": {"kind": "event_position", "sequence_authority": "c"}}}),
        &[
            bad.clone(),
            json!({"checkpoint": "saved.json"}).to_string(),
            bad,
        ],
    );
    assert_eq!(document["refused"], 2, "{document}");
    assert_eq!(exit, 20, "{document}");
}
