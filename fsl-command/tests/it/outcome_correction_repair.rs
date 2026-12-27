// SPDX-License-Identifier: AGPL-3.0-or-later
//! A repair consumes only predecessor data printed by the public lifecycle outcome.

use fsl_command::command::{self, RunRequest};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const PROFILE: &str = "filament.temporal.timestamped-event.finite-window/v1";

fn request(level: u8) -> Value {
    json!({"format":"native-run/1", "request":{
        "models":[],
        "program":{"source":{"file":"seen.native","authority":"tests",
            "identity":"qsl4727:seen","document":"Seen","formal_revision":1}},
        "clocks":{"plant-ms":{"kind":"timestamped_event","timestamp_unit":"ms"}},
        "clause":{"selection":{"temporal":{"name":"Seen","trace":{"timestamped":{
            "observations":[
                {"position":{"sample":{"level":{"integer":"0"}}},"stamp":0},
                {"position":{"sample":{"level":{"integer":level.to_string()}}},"stamp":4}],
            "progress":{"watermark":7,"completeness":{"complete":{"through":7}},
                "scope":"closed","execution":"closed"},
            "lower_boundary":"authoritative-origin",
            "binding":{"profile":PROFILE,"clock":"plant-ms",
                "parameters":{"kind":"timestamped_event","timestamp_unit":"ms"}}
        }}}},"observations":{}}
    }})
}

fn write(directory: &Path, name: &str, request: &Value) -> std::path::PathBuf {
    let path = directory.join(name);
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    path
}

/// Serialize and read back exactly the typed outcome the Driver prints.
/// Deliberately never inspect RunResult.value, which is the private native view.
fn printed(directory: &Path, name: &str, request: &Value) -> (u8, Value) {
    let path = write(directory, name, request);
    let result = command::run(&mut RunRequest::new(&path, &mut crate::negotiation::Fr290))
        .expect("the timestamped request evaluates");
    let bytes = fsl_command::outcome_format::outcome_document_bytes(
        &result.outcome.expect("a public lifecycle outcome"),
    )
    .unwrap();
    (result.exit_code, serde_json::from_slice(&bytes).unwrap())
}

fn setup(directory: &Path) {
    std::fs::write(
        directory.join("seen.native"),
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile w = \"{PROFILE}\";\n\
         record Reading {{ level: Int[0,9]; }}\n\
         temporal Seen using w over (r: Reading) clock \"plant-ms\" on origin \
         {{ eventually[0,5] holds(r.level = 2) }}\n"
        ),
    )
    .unwrap();
}

#[test]
#[trace("FR-286-AC-46", "FR-526-AC-2")]
fn repair_is_admitted_from_only_printed_predecessor_values() {
    let directory = tempfile::tempdir().unwrap();
    setup(directory.path());
    let (exit, original) = printed(directory.path(), "original.json", &request(0));
    assert_eq!(exit, 10, "{original}");
    assert_eq!(original["format"], "filament-outcome/1");
    for member in [
        "result_identity",
        "input_identity",
        "relation",
        "lineage",
        "evidence_ledger",
    ] {
        assert!(
            original.get(member).is_none(),
            "{member} belongs only to the clause item"
        );
    }
    let schema: Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .unwrap();
    assert!(schema.is_valid(&original), "{original}");
    let predecessor = &original["items"][0];
    let identity = predecessor["result_identity"]
        .as_str()
        .expect("printed predecessor identity");
    let ledger = &predecessor["evidence_ledger"];
    assert_eq!(predecessor["relation"], "original");
    assert_eq!(predecessor["lineage"], 0);
    std::fs::write(
        directory.path().join("ledger.json"),
        serde_json::to_vec(ledger).unwrap(),
    )
    .unwrap();

    let mut repair = request(2);
    let selection = &mut repair["request"]["clause"]["selection"]["temporal"];
    selection["relation"] = json!({"superseding":identity});
    selection["evidence_ledger"] = json!("ledger.json");
    let (exit, repaired) = printed(directory.path(), "repair.json", &repair);
    assert_eq!(exit, 0, "{repaired}");
    assert!(schema.is_valid(&repaired), "{repaired}");
    let item = &repaired["items"][0];
    assert_eq!(item["result"], "tested");
    assert_eq!(item["relation"], json!({"superseding":identity}));
    assert_eq!(item["lineage"], 1);
    assert_ne!(item["result_identity"], predecessor["result_identity"]);
    assert_ne!(item["input_identity"], predecessor["input_identity"]);
    assert_eq!(original["items"][0]["lineage"], 0);

    repair["request"]["clause"]["selection"]["temporal"]["relation"] =
        json!({"superseding": "wrong-predecessor"});
    let path = write(directory.path(), "wrong.json", &repair);
    let refusal = command::run(&mut RunRequest::new(&path, &mut crate::negotiation::Fr290))
        .err()
        .expect("a wrong predecessor is refused");
    assert_eq!(refusal.category().exit_code(), 20);
    assert!(refusal
        .value()
        .unwrap()
        .to_string()
        .contains("predecessor-unknown"));
}

#[test]
#[trace("FR-985-AC-1", "FR-526-AC-31", "FR-286-AC-46")]
fn late_repair_uses_printed_predecessor_without_changing_observations() {
    let directory = tempfile::tempdir().unwrap();
    setup(directory.path());
    let mut original_request = request(0);
    let trace =
        &mut original_request["request"]["clause"]["selection"]["temporal"]["trace"]["timestamped"];
    trace["observations"] = json!([
        {"position":{"sample":{"level":{"integer":"0"}}},"stamp":0,"arrival":0},
        {"position":{"sample":{"level":{"integer":"0"}}},"stamp":4,"arrival":6},
        {"position":{"sample":{"level":{"integer":"2"}}},"stamp":3,"arrival":6}
    ]);
    trace["late_data_cutoff"] = json!({"allowed_lateness":2});
    let (exit, original) = printed(directory.path(), "late-original.json", &original_request);
    assert_eq!(exit, 10, "{original}");
    let original_bytes = serde_json::to_vec(&original).unwrap();
    let predecessor = &original["items"][0];
    let identity = predecessor["result_identity"]
        .as_str()
        .expect("printed predecessor");
    let ledger = &predecessor["evidence_ledger"];
    assert_eq!(predecessor["result"], "refuted");
    assert_eq!(predecessor["lineage"], 0);
    std::fs::write(
        directory.path().join("late-ledger.json"),
        serde_json::to_vec(ledger).unwrap(),
    )
    .unwrap();
    let mut repair = original_request.clone();
    let temporal = &mut repair["request"]["clause"]["selection"]["temporal"];
    temporal["relation"] = json!({"superseding":identity});
    temporal["evidence_ledger"] = json!("late-ledger.json");
    // Canonical stamp order is 0,3,4, so the fixture's stamp-3 sample has index1.
    // Late admission uses document_identity's length-prefixed labels: the
    // authority record-sample has13 bytes and index1 has1 byte. This is fixture
    // data, never a private predecessor result or a hidden late list.
    temporal["admit_late"] = json!(["13:record-sample1:1"]);
    assert_eq!(
        temporal["trace"],
        original_request["request"]["clause"]["selection"]["temporal"]["trace"]
    );
    let (exit, repaired) = printed(directory.path(), "late-repair.json", &repair);
    assert_eq!(exit, 0, "{repaired}");
    let item = &repaired["items"][0];
    assert_eq!(item["result"], "tested");
    assert_eq!(item["relation"], json!({"superseding":identity}));
    assert_eq!(item["lineage"], 1);
    assert_ne!(item["input_identity"], predecessor["input_identity"]);
    assert_ne!(item["result_identity"], predecessor["result_identity"]);
    let replacement = &item["evidence_ledger"]["results"][0];
    assert_eq!(replacement["key"], ledger["results"][0]["key"]);
    assert_eq!(replacement["superseded"], json!([identity]));
    assert_eq!(replacement["result_identity"], item["result_identity"]);
    assert_eq!(replacement["input_identity"], item["input_identity"]);
    assert_eq!(replacement["lineage"], 1);
    assert_eq!(serde_json::to_vec(&original).unwrap(), original_bytes);
    let schema: Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .unwrap();
    assert!(schema.is_valid(&original), "{original}");
    assert!(schema.is_valid(&repaired), "{repaired}");

    // Replacing with the same recorded input without the admission changes
    // nothing. The original printed ledger remains the predecessor file.
    repair["request"]["clause"]["selection"]["temporal"]
        .as_object_mut()
        .unwrap()
        .remove("admit_late");
    let path = write(
        directory.path(),
        "unchanged-without-admission.json",
        &repair,
    );
    let refusal = command::run(&mut RunRequest::new(&path, &mut crate::negotiation::Fr290))
        .err()
        .expect("unchanged input refuses");
    assert_eq!(refusal.category().exit_code(), 20);
    assert!(refusal
        .value()
        .unwrap()
        .to_string()
        .contains("unchanged-input"));
}

use std::num::NonZeroUsize;

use filament_exact::{Cancel, CancelCause};
use fsl_command::command::corpus_replay::{
    replay_temporal_corpus, CorpusLimits, CorpusOutcome, CorpusRefusal, CorpusRevision,
    LedgerAuthority,
};

fn corpus_row(
    directory: &Path,
    ordinal: u64,
    after: Option<u64>,
    request: &Value,
    authority: Option<LedgerAuthority>,
) -> CorpusRevision {
    let path = write(directory, &format!("corpus-{ordinal}.json"), request);
    let request =
        match command::prepare_run(&RunRequest::new(&path, &mut crate::negotiation::Fr290))
            .expect("native read")
        {
            command::PreparedRun::Clause(request) => *request,
            _ => panic!("a temporal clause selection"),
        };
    CorpusRevision {
        ordinal,
        revision: format!("trace-{ordinal}"),
        after,
        authority,
        request,
    }
}

fn corpus_limits(workers: usize) -> CorpusLimits {
    CorpusLimits {
        rows: 16,
        input_bytes: 128 * 1024,
        result_bytes: 16 * 64 * 1024,
        row_result_bytes: NonZeroUsize::new(64 * 1024).unwrap(),
        wave_rows: NonZeroUsize::new(4).unwrap(),
        workers: NonZeroUsize::new(workers).unwrap(),
    }
}

fn correction(previous: &Value, level: u8) -> Value {
    let mut row = request(level);
    row["request"]["clause"]["selection"]["temporal"]["relation"] =
        json!({"superseding": previous["items"][0]["result_identity"]});
    row
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2")]
fn replay_corpus_temporal_corrections_match_native_documents_and_widths() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let (_, original) = printed(dir, "serial-original.json", &request(0));
    let repair = correction(&original, 2);
    let mut serial_repair = repair.clone();
    serial_repair["request"]["clause"]["selection"]["temporal"]["evidence_ledger"] =
        json!("serial-ledger.json");
    write(
        dir,
        "serial-ledger.json",
        &original["items"][0]["evidence_ledger"],
    );
    let (_, repaired) = printed(dir, "serial-repair.json", &serial_repair);
    let (_, detached) = printed(dir, "serial-detached.json", &request(1));

    let mut reference = None;
    for workers in [1, 2, 4] {
        let authority = LedgerAuthority::new(None);
        let mut rows = vec![
            corpus_row(dir, 1, Some(10), &repair, Some(authority.clone())),
            corpus_row(
                dir,
                5,
                Some(10),
                &correction(&original, 3),
                Some(authority.clone()),
            ),
            corpus_row(dir, 7, Some(99), &repair, None),
            corpus_row(dir, 8, None, &request(1), None),
            corpus_row(dir, 10, None, &request(0), Some(authority)),
        ];
        if workers > 1 {
            rows.reverse();
        }
        let actual = replay_temporal_corpus(rows, &corpus_limits(workers), &Cancel::new()).unwrap();
        if let Some(reference) = &reference {
            assert_eq!(&actual, reference);
        }
        assert_eq!(
            actual.iter().map(|row| row.ordinal).collect::<Vec<_>>(),
            [1, 5, 7, 8, 10]
        );
        for (index, expected) in [(0, &repaired), (3, &detached), (4, &original)] {
            let CorpusOutcome::Published(row) = &actual[index].outcome else {
                panic!("expected native output at {}", actual[index].ordinal)
            };
            assert_eq!(
                row.outcome,
                fsl_foundation::canonical_json::encode_value(expected).unwrap()
            );
            assert_eq!(
                row.ledger.as_deref(),
                Some(
                    fsl_foundation::canonical_json::encode_value(
                        &expected["items"][0]["evidence_ledger"]
                    )
                    .unwrap()
                    .as_slice()
                )
            );
        }
        for (index, cause) in [(1, "predecessor-not-latest"), (2, "no-ledger")] {
            let CorpusOutcome::Published(row) = &actual[index].outcome else {
                panic!("expected native refusal")
            };
            let diagnostic = std::str::from_utf8(row.diagnostic.as_ref().unwrap()).unwrap();
            assert!(diagnostic.contains(cause), "{diagnostic}");
            assert!(row.ledger.is_none());
        }
        reference = Some(actual);
    }
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2")]
fn replay_corpus_temporal_budget_does_not_publish_a_predecessor() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let (_, original) = printed(dir, "serial-original.json", &request(0));
    for workers in [1, 2, 4] {
        let authority = LedgerAuthority::new(None);
        let rows = vec![
            corpus_row(
                dir,
                1,
                Some(10),
                &correction(&original, 2),
                Some(authority.clone()),
            ),
            corpus_row(dir, 10, None, &request(0), Some(authority)),
        ];
        let mut limits = corpus_limits(workers);
        // Only the lower corpus ordinal is funded, even though it waits for
        // its higher-ordinal dependency in the serial execution order.
        limits.result_bytes = limits.row_result_bytes.get();
        let actual = replay_temporal_corpus(rows, &limits, &Cancel::new()).unwrap();
        assert_eq!(actual[1].outcome, CorpusOutcome::ResultBudget);
        let CorpusOutcome::Published(row) = &actual[0].outcome else {
            panic!("expected native refusal")
        };
        assert!(std::str::from_utf8(row.diagnostic.as_ref().unwrap())
            .unwrap()
            .contains("no-ledger"));
        assert!(row.ledger.is_none());
    }
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2")]
fn replay_corpus_temporal_cancellation_and_invalid_graph_are_explicit() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    for workers in [1, 2, 4] {
        let cancelled = Cancel::new();
        cancelled.cancel(CancelCause::Requested);
        let limits = corpus_limits(workers);
        let rows = vec![corpus_row(dir, 8, None, &request(0), None)];
        let result = replay_temporal_corpus(rows, &limits, &cancelled).unwrap();
        assert_eq!(
            result[0].outcome,
            CorpusOutcome::Cancelled {
                cause: CancelCause::Requested,
                started: false
            }
        );

        let cycle = vec![
            corpus_row(dir, 8, Some(9), &request(0), None),
            corpus_row(dir, 9, Some(8), &request(0), None),
        ];
        assert_eq!(
            replay_temporal_corpus(cycle, &limits, &Cancel::new()),
            Err(CorpusRefusal::DependencyCycle)
        );
    }
}
