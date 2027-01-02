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
    replay_temporal_corpus, CorpusLimits, CorpusOutcome, CorpusPublication, CorpusRefusal,
    CorpusRevision, LedgerAuthority,
};

fn corpus_row(
    directory: &Path,
    ordinal: u64,
    after: Option<u64>,
    request: &Value,
    authority: Option<LedgerAuthority>,
) -> CorpusRevision {
    let path = write(directory, &format!("corpus-{ordinal}.json"), request);
    prepared_corpus_row(&path, ordinal, after, authority)
}

fn prepared_corpus_row(
    path: &Path,
    ordinal: u64,
    after: Option<u64>,
    authority: Option<LedgerAuthority>,
) -> CorpusRevision {
    let request = match command::prepare_run(&RunRequest::new(path, &mut crate::negotiation::Fr290))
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

fn reference_publication(
    result: Result<command::RunResult, Box<command::RunError>>,
) -> CorpusPublication {
    use fsl_foundation::canonical_json::encode_value;

    let (exit_code, outcome, native_report, diagnostic) = match result {
        Ok(result) => (
            result.exit_code,
            result.outcome.unwrap(),
            Some(encode_value(result.value.as_value()).unwrap()),
            None,
        ),
        Err(error) => (
            error.category().exit_code(),
            error.outcome_document(),
            None,
            Some(encode_value(&error.value().unwrap()).unwrap()),
        ),
    };
    let outcome = fsl_command::outcome_format::outcome_document_bytes(&outcome).unwrap();
    let document: Value = serde_json::from_slice(&outcome).unwrap();
    let ledger = document["items"][0]
        .get("evidence_ledger")
        .map(|ledger| encode_value(ledger).unwrap());
    CorpusPublication {
        exit_code,
        outcome,
        native_report,
        diagnostic,
        ledger,
    }
}

fn ordinary_publication(path: &Path) -> CorpusPublication {
    finish_serialized_publication(serialized_reference_publication(path))
}

type SerializedReferencePublication = (u8, Vec<u8>, Option<Vec<u8>>, Option<Vec<u8>>);

fn serialized_reference_publication(path: &Path) -> SerializedReferencePublication {
    use fsl_foundation::canonical_json::encode_value;

    match command::run(&mut RunRequest::new(
        path,
        &mut crate::negotiation::Fr290,
    )) {
        Ok(result) => (
            result.exit_code,
            fsl_command::outcome_format::outcome_document_bytes(
                &result.outcome.expect("a public lifecycle outcome"),
            )
            .unwrap(),
            Some(encode_value(result.value.as_value()).unwrap()),
            None,
        ),
        Err(error) => (
            error.category().exit_code(),
            fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                .unwrap(),
            None,
            Some(encode_value(&error.value().unwrap()).unwrap()),
        ),
    }
}

fn finish_serialized_publication(
    (exit_code, outcome, native_report, diagnostic): SerializedReferencePublication,
) -> CorpusPublication {
    let document: Value = serde_json::from_slice(&outcome).unwrap();
    let ledger = document["items"][0]
        .get("evidence_ledger")
        .map(|ledger| fsl_foundation::canonical_json::encode_value(ledger).unwrap());
    CorpusPublication {
        exit_code,
        outcome,
        native_report,
        diagnostic,
        ledger,
    }
}

fn serial_publications(paths: &[std::path::PathBuf]) -> (Vec<CorpusPublication>, u128) {
    let start = std::time::Instant::now();
    let serialized = paths
        .iter()
        .map(|path| serialized_reference_publication(path))
        .collect::<Vec<_>>();
    let elapsed = start.elapsed().as_micros();
    (
        serialized
            .into_iter()
            .map(finish_serialized_publication)
            .collect(),
        elapsed,
    )
}

fn timestamped(request: &mut Value) -> &mut Value {
    &mut request["request"]["clause"]["selection"]["temporal"]["trace"]["timestamped"]
}

#[trace("FR-1076-AC-4")]
#[test]
fn selected_batch_group_accepts_distinct_trace_extents_at_qualified_width() {
    let directory = tempfile::tempdir().unwrap();
    setup(directory.path());
    let rows: Vec<_> = (0..4)
        .map(|index| {
            let mut selected = request(index);
            let observations = timestamped(&mut selected)["observations"]
                .as_array_mut()
                .unwrap();
            for stamp in 5..5 + index {
                observations.push(
                    json!({"position": {"sample": {"level": {"integer": "0"}}}, "stamp": stamp}),
                );
            }
            let path = write(directory.path(), &format!("extent-{index}.json"), &selected);
            prepared_corpus_row(&path, index as u64, None, None)
        })
        .collect();

    assert_eq!(
        command::corpus_replay::selected_temporal_batch_group_sizes(
            &rows,
            NonZeroUsize::new(4).unwrap(),
        ),
        vec![4]
    );
    for width in [1, 2] {
        assert!(command::corpus_replay::selected_temporal_batch_group_sizes(
            &rows,
            NonZeroUsize::new(width).unwrap(),
        )
        .is_empty());
    }
}

#[trace("FR-1076-AC-1", "FR-1076-AC-2", "FR-1076-AC-4")]
#[test]
#[ignore = "paired end-to-end native corpus timing"]
fn paired_native_temporal_corpus_replay() {
    use std::time::Instant;

    const PAIRS: usize = 11;
    let setup_started = Instant::now();
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let paths: Vec<_> = (0..259)
        .map(|index| {
            let mut selected = request([0, 1, 2, 3][index % 4]);
            let observations = selected["request"]["clause"]["selection"]["temporal"]["trace"]
                ["timestamped"]["observations"]
                .as_array_mut()
                .unwrap();
            for stamp in 5..5 + index % 4 {
                observations.push(
                    json!({"position": {"sample": {"level": {"integer": "0"}}}, "stamp": stamp}),
                );
            }
            write(dir, &format!("timed-{index}.json"), &selected)
        })
        .collect();
    let four_distinct_extent_rows: Vec<_> = paths[..4]
        .iter()
        .enumerate()
        .map(|(index, path)| prepared_corpus_row(path, index as u64, None, None))
        .collect();
    assert_eq!(
        command::corpus_replay::selected_temporal_batch_group_sizes(
            &four_distinct_extent_rows,
            NonZeroUsize::new(4).unwrap(),
        ),
        vec![4],
        "the measured width-4 batch includes all four distinct trace extents"
    );
    eprintln!("temporal fixture setup_us={} profile={PROFILE} native_intake={:?} available_workers={:?} debug_assertions={}",
        setup_started.elapsed().as_micros(), command::RunLimits::default(),
        std::thread::available_parallelism(), cfg!(debug_assertions));
    eprintln!("temporal warm timings include request and source reads, native admission/check/replay, complete evidence and canonical bytes; immutable fixture creation, comparisons and extra baseline ledger extraction are outside timing");

    for count in [4, 259] {
        let paths = &paths[..count];
        let serial = || serial_publications(paths);
        let (expected, first_us) = serial();
        let assert_equal = |rows: &[command::corpus_replay::CorpusResult],
                            native: &[CorpusPublication]| {
            assert_eq!(rows.len(), native.len());
            for (index, (row, expected_publication)) in rows.iter().zip(native).enumerate() {
                assert_eq!(row.ordinal, index as u64);
                assert_eq!(output(row), expected_publication);
            }
        };
        let input_bytes = std::fs::metadata(dir.join("seen.native")).unwrap().len() * count as u64
            + paths
                .iter()
                .map(|path| std::fs::metadata(path).unwrap().len())
                .sum::<u64>();
        let output_bytes = expected.iter().map(|row| row.outcome.len()).sum::<usize>();
        let ledger_bytes = expected
            .iter()
            .map(|row| row.ledger.as_ref().map_or(0, Vec::len))
            .sum::<usize>();
        eprintln!("temporal rows={count} events={} length_distribution=2..5_uniform input_bytes={input_bytes} document_bytes={output_bytes} ledger_sidecars_bytes={ledger_bytes} first_serial_us={first_us}", count * 7 / 2);

        for width in [1, 2, 4] {
            let mut limits = corpus_limits(width);
            limits.rows = count;
            limits.input_bytes = 512 * 1024;
            limits.result_bytes = count * 64 * 1024;
            limits.wave_rows = NonZeroUsize::new(count).unwrap();
            let batch = || {
                let start = Instant::now();
                let rows = paths
                    .iter()
                    .enumerate()
                    .rev()
                    .map(|(index, path)| {
                        let prepared = command::prepare_run(&RunRequest::new(
                            path,
                            &mut crate::negotiation::Fr290,
                        ))
                        .unwrap();
                        let command::PreparedRun::Clause(request) = prepared else {
                            panic!("recorded temporal replay");
                        };
                        CorpusRevision {
                            ordinal: index as u64,
                            revision: format!("recorded-{index}"),
                            after: None,
                            authority: None,
                            request: *request,
                        }
                    })
                    .collect();
                let capture_us = start.elapsed().as_micros();
                let output = replay_temporal_corpus(rows, &limits, &Cancel::new()).unwrap();
                (output, start.elapsed().as_micros(), capture_us)
            };
            let (primed, first_batch_us, first_capture_us) = batch();
            assert_equal(&primed, &expected);
            let mut samples = Vec::new();
            for pair in 0..PAIRS {
                let ((native, serial_us), (rows, batch_us, capture_us)) = if pair % 2 == 0 {
                    (serial(), batch())
                } else {
                    let batch = batch();
                    (serial(), batch)
                };
                assert_eq!(native, expected);
                assert_equal(&rows, &native);
                eprintln!("temporal-pair rows={count} width={width} pair={pair} serial_us={serial_us} batch_us={batch_us} capture_us={capture_us}");
                samples.push((serial_us, batch_us, capture_us));
            }
            let median = |column: fn(&(u128, u128, u128)) -> u128| {
                let mut sorted: Vec<_> = samples.iter().map(column).collect();
                sorted.sort_unstable();
                sorted[PAIRS / 2]
            };
            eprintln!("temporal rows={count} width={width} wave_rows={} input_cap={} row_output_cap={} first_batch_us={first_batch_us} first_capture_us={first_capture_us} serial_median_us={} batch_median_us={} capture_median_us={} dispatch_and_output_median_us={}",
                limits.wave_rows, limits.input_bytes, limits.row_result_bytes,
                median(|row| row.0), median(|row| row.1), median(|row| row.2), median(|row| row.1 - row.2));
        }
    }
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        if let Some(peak) = status.lines().find(|line| line.starts_with("VmHWM:")) {
            eprintln!("temporal whole benchmark process {peak}");
        }
    }
}

#[trace("FR-1076-AC-4")]
#[test]
#[ignore = "paired long homogeneous native corpus timing"]
fn paired_long_homogeneous_temporal_corpus_replay() {
    use std::time::Instant;

    const PAIRS: usize = 11;
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let paths: Vec<_> = (0..259)
        .map(|index| {
            let mut selected = request(2);
            let observations = timestamped(&mut selected)["observations"]
                .as_array_mut()
                .unwrap();
            for stamp in 5..35 {
                observations.push(json!({
                    "position": {"sample": {"level": {"integer": "0"}}},
                    "stamp": stamp
                }));
            }
            write(dir, &format!("homogeneous-{index}.json"), &selected)
        })
        .collect();
    let serial = || serial_publications(&paths);
    let expected = serial().0;
    for width in [1, 2, 4] {
        let mut limits = corpus_limits(width);
        limits.rows = paths.len();
        limits.input_bytes = 512 * 1024;
        limits.result_bytes = paths.len() * 64 * 1024;
        limits.wave_rows = NonZeroUsize::new(paths.len()).unwrap();
        let batch = || {
            let start = Instant::now();
            let rows = paths
                .iter()
                .enumerate()
                .rev()
                .map(|(index, path)| prepared_corpus_row(path, index as u64, None, None))
                .collect();
            let capture = start.elapsed().as_micros();
            let rows = replay_temporal_corpus(rows, &limits, &Cancel::new()).unwrap();
            (rows, start.elapsed().as_micros(), capture)
        };
        let check = |actual: &[command::corpus_replay::CorpusResult]| {
            assert_eq!(actual.len(), expected.len());
            for (ordinal, (row, want)) in actual.iter().zip(&expected).enumerate() {
                assert_eq!(row.ordinal, ordinal as u64);
                assert_eq!(output(row), want, "homogeneous row {ordinal}");
            }
        };
        let (primed, _, _) = batch();
        check(&primed);
        let mut samples = Vec::with_capacity(PAIRS);
        for pair in 0..PAIRS {
            let ((native, serial_us), (actual, batch_us, capture_us)) = if pair % 2 == 0 {
                (serial(), batch())
            } else {
                let batch = batch();
                (serial(), batch)
            };
            assert_eq!(native, expected);
            check(&actual);
            eprintln!("homogeneous-pair rows=259 positions=32 width={width} pair={pair} serial_us={serial_us} batch_us={batch_us} capture_us={capture_us}");
            samples.push((serial_us, batch_us, capture_us));
        }
        let median = |column: fn(&(u128, u128, u128)) -> u128| {
            let mut sorted: Vec<_> = samples.iter().map(column).collect();
            sorted.sort_unstable();
            sorted[PAIRS / 2]
        };
        eprintln!("homogeneous_temporal rows=259 positions=32 width={width} pairs={PAIRS} serial_median_us={} batch_median_us={} capture_median_us={}",
            median(|row| row.0), median(|row| row.1), median(|row| row.2));
    }
}

fn correction(previous: &Value, level: u8) -> Value {
    let mut row = request(level);
    row["request"]["clause"]["selection"]["temporal"]["relation"] =
        json!({"superseding": previous["items"][0]["result_identity"]});
    row
}

fn setup_probe_fixture(dir: &Path) {
    setup(dir);
    let source = dir.join("seen.native");
    let authored = std::fs::read_to_string(&source).unwrap();
    std::fs::write(
        &source,
        authored.replace("eventually[0,5]", "eventually[2,32]"),
    )
    .unwrap();
}

fn probe_fixture(samples: &[(u64, u8)], complete: u64) -> Value {
    let mut selected = request(0);
    let trace = &mut selected["request"]["clause"]["selection"]["temporal"]["trace"]["timestamped"];
    trace["observations"] = Value::Array(samples.iter().map(|(stamp, level)| {
        json!({"position": {"sample": {"level": {"integer": level.to_string()}}}, "stamp": stamp})
    }).collect());
    trace["progress"]["watermark"] = json!(complete);
    trace["progress"]["completeness"]["complete"]["through"] = json!(complete);
    selected
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2", "FR-501-AC-21", "FR-522-AC-6")]
fn replay_corpus_temporal_matches_mixed_native_evidence() {
    use command::corpus_replay::replay_temporal_corpus_with_probe;
    use std::io::Write;

    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    std::fs::OpenOptions::new()
        .append(true)
        .open(dir.join("seen.native"))
        .unwrap()
        .write_all(
            br#"
temporal Other using w over (r: Reading) clock "plant-us" on origin
{ eventually[0,5] holds(r.level = 2) }
"#,
        )
        .unwrap();
    let endpoint = probe_fixture(&[(0, 0), (5, 2)], 7);
    let mut other = endpoint.clone();
    other["request"]["clause"]["selection"]["temporal"]["name"] = json!("Other");
    timestamped(&mut other)["binding"]["clock"] = json!("plant-us");
    timestamped(&mut other)["binding"]["parameters"]["timestamp_unit"] = json!("us");
    let mut mismatch = other.clone();
    timestamped(&mut mismatch)["binding"]["parameters"]["timestamp_unit"] = json!("ms");

    let mut ordered = probe_fixture(&[(0, 0); 4], 7);
    for (index, (authority, key)) in [("A", 1), ("A", 2), ("B", 1)].into_iter().enumerate() {
        timestamped(&mut ordered)["observations"][index]["order_key"] =
            json!({"authority":authority,"key":key});
    }
    timestamped(&mut ordered)["missing"] = json!([{"position":2,"atom":1}]);
    let mut order_changed = ordered.clone();
    timestamped(&mut order_changed)["observations"][2]["order_key"] =
        json!({"authority":"A","key":0});
    let mut permuted = ordered.clone();
    timestamped(&mut permuted)["observations"]
        .as_array_mut()
        .unwrap()
        .reverse();
    timestamped(&mut permuted)["missing"][0]["position"] = json!(1);

    let mut unknown = request(0);
    timestamped(&mut unknown)["missing"] = json!([{"position": 1, "atom": 1}]);
    let closed = request(0);
    let mut open = closed.clone();
    timestamped(&mut open)["progress"] = json!({"watermark":4,"completeness":{"complete":{"through":4}},"scope":"open","execution":"open"});
    let mut cutoff = request(0);
    timestamped(&mut cutoff)["observations"] = json!([
        {"position":{"sample":{"level":{"integer":"0"}}},"stamp":0,"arrival":0},
        {"position":{"sample":{"level":{"integer":"0"}}},"stamp":4,"arrival":6},
        {"position":{"sample":{"level":{"integer":"2"}}},"stamp":3,"arrival":6}
    ]);
    timestamped(&mut cutoff)["late_data_cutoff"] = json!({"allowed_lateness":2});
    let paths: Vec<_> = [
        endpoint,
        other,
        mismatch,
        ordered,
        permuted,
        order_changed,
        unknown,
        open,
        closed,
        cutoff,
    ]
    .into_iter()
    .enumerate()
    .map(|(ordinal, mut row)| {
        row["request"]["clocks"]["plant-us"] =
            json!({"kind":"timestamped_event","timestamp_unit":"us"});
        write(dir, &format!("mixed-{ordinal}.json"), &row)
    })
    .collect();
    let expected: Vec<_> = paths
        .iter()
        .map(|path| ordinary_publication(path))
        .collect();
    assert_eq!(
        (
            expected[0].exit_code,
            expected[1].exit_code,
            expected[2].exit_code
        ),
        (0, 0, 20)
    );
    assert_eq!(expected[3], expected[4]);
    for (ordinal, position) in [(3, 2), (5, 0)] {
        assert_eq!(expected[ordinal].exit_code, 11);
        let outcome: Value = serde_json::from_slice(&expected[ordinal].outcome).unwrap();
        assert_eq!(outcome["items"][0]["position"], json!(position));
    }
    assert_eq!(expected[6].exit_code, 11);
    assert_ne!(expected[7].exit_code, expected[8].exit_code);
    let report = |ordinal: usize| {
        serde_json::from_slice::<Value>(expected[ordinal].native_report.as_ref().unwrap()).unwrap()
    };
    assert!(report(2)["disposition"]
        .to_string()
        .contains("TimestampUnit"));
    assert_eq!(expected[9].exit_code, 10);
    let late = report(9)["late"].as_array().unwrap().clone();
    assert_eq!(late.len(), 1);
    assert_eq!(
        (
            late[0]["position"].clone(),
            late[0]["stamp"].clone(),
            late[0]["arrival"].clone()
        ),
        (json!(2), json!(3), json!(6))
    );

    for workers in [1, 2, 4] {
        let mut rows: Vec<_> = paths
            .iter()
            .enumerate()
            .map(|(ordinal, path)| {
                prepared_corpus_row(path, ordinal as u64, (ordinal == 8).then_some(7), None)
            })
            .collect();
        rows.rotate_left(workers);
        rows.reverse();
        let (actual, probe) = replay_temporal_corpus_with_probe(
            rows,
            &corpus_limits(workers),
            &Cancel::new(),
            NonZeroUsize::new(paths.len()).unwrap(),
        )
        .unwrap();
        for (ordinal, (row, reference)) in actual.iter().zip(&expected).enumerate() {
            assert_eq!(row.ordinal, ordinal as u64);
            assert_eq!(
                output(row),
                reference,
                "native evidence at ordinal {ordinal}"
            );
        }
        let compared = probe
            .compare(&Cancel::new(), |words, _| {
                assert_eq!(words, [2, 2, 0]);
                Ok::<_, std::convert::Infallible>(
                    words.iter().map(|&word| u32::from(word != 0)).collect(),
                )
            })
            .unwrap();
        assert!(compared.iter().map(|row| row.ordinal).eq([0, 1, 8]));
    }
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2")]
fn replay_corpus_temporal_meters_inline_samples_before_dispatch() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let mut small = probe_fixture(&[(0, 0), (5, 2)], 7);
    let authority = "event-clock";
    timestamped(&mut small)["observations"][1]["order_key"] =
        json!({"authority":authority,"key":1});
    let path = write(dir, "keyed.json", &small);
    let mut larger_key = small.clone();
    timestamped(&mut larger_key)["observations"][1]["order_key"]["authority"] =
        json!("event-clocks");
    let large = probe_fixture(&[(0, 0), (2, 0), (3, 0), (5, 2)], 7);
    let source_bytes = std::fs::read(dir.join("seen.native")).unwrap().len();
    let exact_bytes = source_bytes + "trace-0".len() + keyed_temporal_bytes(authority);
    let mut limits = corpus_limits(1);
    limits.input_bytes = exact_bytes;
    let fits = replay_temporal_corpus(
        vec![prepared_corpus_row(&path, 0, None, None)],
        &limits,
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(output(&fits[0]), &ordinary_publication(&path));
    let denied = command::corpus_replay::replay_temporal_corpus_with_test_publication(
        vec![corpus_row(dir, 0, None, &larger_key, None)],
        &limits,
        &Cancel::new(),
        |_| panic!("an over-limit keyed row reached publication"),
    );
    assert_eq!(
        denied,
        Err(CorpusRefusal::InputBytes { limit: exact_bytes })
    );
    assert_eq!(
        replay_temporal_corpus(
            vec![corpus_row(dir, 0, None, &large, None)],
            &limits,
            &Cancel::new()
        ),
        Err(CorpusRefusal::InputBytes { limit: exact_bytes })
    );
    limits.input_bytes -= 1;
    assert_eq!(
        replay_temporal_corpus(
            vec![corpus_row(dir, 0, None, &small, None)],
            &limits,
            &Cancel::new()
        ),
        Err(CorpusRefusal::InputBytes {
            limit: exact_bytes - 1
        })
    );
}

fn keyed_temporal_bytes(authority: &str) -> usize {
    let temporal_selection = 1 + "Seen".len() + 1;
    let assertion = 8 + 1 + 8 + 2;
    let observation = "record-sample".len() + r#"{"level":{"integer":"0"}}"#.len() + 8 + 1;
    let order = authority.len() + 8;
    let binding = 1 + PROFILE.len() + "plant-ms".len() + 1 + "ms".len();
    let window = 2 + 2 * 2 + 2;
    let progress_ledger_tag = 1;
    let clock_namespaces = 1 + 2 * ("plant-ms".len() + 1 + "ms".len());
    temporal_selection
        + assertion
        + 2 * observation
        + order
        + binding
        + window
        + progress_ledger_tag
        + clock_namespaces
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2")]
fn replay_corpus_temporal_meters_a_native_progress_ledger_before_dispatch() {
    use fsl_replay_spine::spine::ClauseRunSelection;

    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let authority = "event-clock";
    let mut input = probe_fixture(&[(0, 0), (5, 2)], 7);
    timestamped(&mut input)["observations"][1]["order_key"] =
        json!({"authority":authority,"key":1});
    let original = write(dir, "before-progress.json", &input);
    let expected = ordinary_publication(&original);
    let native: Value = serde_json::from_slice(expected.native_report.as_ref().unwrap()).unwrap();
    let ledger_json = &native["ledger"];
    assert_eq!(ledger_json["format"], "filament.progress-ledger/1");
    assert_eq!(ledger_json["entries"].as_array().unwrap().len(), 1);
    assert!(!ledger_json["entries"][0]["covered"]
        .as_array()
        .unwrap()
        .is_empty());
    write(dir, "native-progress.json", ledger_json);
    input["request"]["clause"]["selection"]["temporal"]["ledger"] = json!("native-progress.json");
    let path = write(dir, "with-progress.json", &input);
    let row = || prepared_corpus_row(&path, 0, None, None);
    let prepared = row();
    let ClauseRunSelection::SampledTemporal {
        ledger: Some(ledger),
        ..
    } = &prepared.request.selection
    else {
        panic!("the native reader retained the progress ledger");
    };
    let (binding, entry) = ledger.entries().next().unwrap();
    let clause_text = ledger_json["entries"][0]["binding"]["clause"]
        .as_str()
        .unwrap();
    let clause: Value = serde_json::from_str(clause_text).unwrap();
    let (clause_bytes, node_count) = progress_fixture_clause_bytes(&clause);
    assert!(node_count > 1, "native progress retains a nested clause key");
    assert!(entry.monitor_boundary().is_none());
    let covered_bytes = entry
        .covered()
        .map(|position| {
            position.identity.len()
                + 8
                + 8
                + 1
                + position.fingerprint.as_ref().map_or(0, String::len)
                + 1
        })
        .sum::<usize>();
    let ledger_bytes = binding.package.len()
        + binding.clock.len()
        + binding.profile.len()
        + 8
        + clause_bytes
        + 19
        + 1
        + covered_bytes;
    let source_bytes = std::fs::read(dir.join("seen.native")).unwrap().len();
    let mut limits = corpus_limits(1);
    limits.input_bytes =
        source_bytes + "trace-0".len() + keyed_temporal_bytes(authority) + ledger_bytes;
    let fits = replay_temporal_corpus(vec![prepared], &limits, &Cancel::new()).unwrap();
    assert_eq!(output(&fits[0]), &ordinary_publication(&path));
    limits.input_bytes -= 1;
    let denied = command::corpus_replay::replay_temporal_corpus_with_test_publication(
        vec![row()],
        &limits,
        &Cancel::new(),
        |_| panic!("the over-limit ledger reached publication"),
    );
    assert_eq!(
        denied,
        Err(CorpusRefusal::InputBytes {
            limit: limits.input_bytes
        })
    );
}

fn progress_fixture_clause_bytes(clause: &Value) -> (usize, usize) {
    let object = clause.as_object().unwrap();
    assert_eq!(object.len(), 3);
    assert!(object["ordinal"].is_u64());
    let mut bytes = object["package"].as_str().unwrap().len() + 8;
    let mut nodes = 1;
    for part in object["path"].as_array().unwrap() {
        bytes += 1;
        if let Some(text) = part.as_str() {
            bytes += text.len();
        } else {
            let (nested_bytes, nested_nodes) = progress_fixture_clause_bytes(part);
            bytes += nested_bytes;
            nodes += nested_nodes;
        }
    }
    (bytes, nodes)
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2", "FR-287-AC-15")]
fn replay_corpus_temporal_preserves_the_intake_deadline_through_publication() {
    use command::{
        corpus_replay::replay_temporal_corpus_with_test_publication, DeadlineCheckpoint,
    };
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    };
    use std::time::Duration;

    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let (_, original) = printed(dir, "deadline-origin.json", &request(0));
    let repair = correction(&original, 2);
    let mut expires = request(0);
    expires["request"]["deadline_ms"] = json!(1_000);
    let path = write(dir, "deadline.json", &expires);
    let sibling = write(dir, "funded.json", &request(2));
    let expected = reference_publication(command::run_with_test_clock(
        &mut RunRequest::new(&path, &mut crate::negotiation::Fr290),
        Arc::new(|checkpoint| {
            if checkpoint == DeadlineCheckpoint::RunPublication {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        }),
    ));
    assert_eq!(expected.exit_code, 22);
    assert!(expected.ledger.is_none());
    for expired_before_worker in [true, false] {
        let expired = Arc::new(AtomicBool::new(false));
        let clock = expired.clone();
        let command::PreparedRun::Clause(request) = command::prepare_run_with_test_clock(
            &RunRequest::new(&path, &mut crate::negotiation::Fr290),
            Arc::new(move |_| {
                if clock.load(Ordering::Acquire) {
                    Duration::from_secs(2)
                } else {
                    Duration::ZERO
                }
            }),
        )
        .unwrap() else {
            panic!("prepared temporal row")
        };
        let authority = LedgerAuthority::new(None);
        let rows = vec![
            corpus_row(dir, 2, Some(0), &repair, Some(authority.clone())),
            prepared_corpus_row(&sibling, 1, None, None),
            CorpusRevision {
                ordinal: 0,
                revision: "expiring".to_owned(),
                after: None,
                authority: Some(authority),
                request: *request,
            },
        ];
        expired.store(expired_before_worker, Ordering::Release);
        let campaign = Cancel::new();
        let result = replay_temporal_corpus_with_test_publication(
            rows,
            &corpus_limits(4),
            &campaign,
            |wave| {
                if wave == 0 {
                    expired.store(true, Ordering::Release);
                }
            },
        )
        .unwrap();
        assert_eq!(output(&result[0]), &expected);
        assert_eq!(output(&result[1]), &ordinary_publication(&sibling));
        assert_native_refusal(&result[2], "no-ledger");
        assert!(campaign.cause().is_none());
    }
}

#[trace("FR-1076-AC-1", "FR-1076-AC-2", "FR-1076-AC-5")]
#[test]
fn replay_corpus_temporal_probe_compares_only_native_settled_words() {
    use fsl_command::command::corpus_replay::{
        replay_temporal_corpus_with_probe, TemporalProbeFailure,
    };
    use std::convert::Infallible;

    let workspace = tempfile::tempdir().unwrap();
    let dir = workspace.path();
    setup_probe_fixture(dir);
    let fixture = probe_fixture;
    let lower = fixture(&[(0, 0), (2, 2)], 40);
    let upper = fixture(&[(0, 0), (32, 2)], 40);
    let empty = fixture(&[(0, 2), (33, 2)], 40);
    let wide: Vec<_> = (0..32)
        .map(|stamp| (stamp, if stamp == 31 { 2 } else { 0 }))
        .collect();
    let wide = fixture(&wide, 40);
    let mut open = lower.clone();
    open["request"]["clause"]["selection"]["temporal"]["trace"]["timestamped"]["progress"]
        ["scope"] = json!("open");
    let unestablished = fixture(&[(0, 0), (2, 2)], 2);
    let conflict = fixture(&[(0, 0), (2, 0), (2, 2)], 40);
    let mut correction = lower.clone();
    correction["request"]["clause"]["selection"]["temporal"]["relation"] =
        json!({"superseding": "absent"});
    let rows = || {
        [
            &lower,
            &upper,
            &empty,
            &wide,
            &open,
            &unestablished,
            &conflict,
            &correction,
        ]
        .into_iter()
        .enumerate()
        .rev()
        .map(|(ordinal, row)| corpus_row(dir, ordinal as u64, None, row, None))
        .collect()
    };
    let ordinary = replay_temporal_corpus(rows(), &corpus_limits(1), &Cancel::new()).unwrap();
    let (native, probe) = replay_temporal_corpus_with_probe(
        rows(),
        &corpus_limits(4),
        &Cancel::new(),
        NonZeroUsize::new(8).unwrap(),
    )
    .unwrap();
    assert_eq!(native, ordinary);
    assert!(output(&native[0]).ledger.is_some());
    assert_native_refusal(&native[7], "no-ledger");

    let cancel = Cancel::new();
    let accepted = probe
        .compare(&cancel, |words, _| {
            assert_eq!(words, [2, 2, 0, 1 << 31]);
            Ok::<_, Infallible>(words.iter().map(|word| u32::from(*word != 0)).collect())
        })
        .unwrap();
    assert_eq!(
        accepted.iter().map(|row| row.ordinal).collect::<Vec<_>>(),
        [0, 1, 2, 3]
    );
    assert!(matches!(
        probe.compare(&cancel, |_, _| Ok::<_, Infallible>(vec![1])),
        Err(TemporalProbeFailure::Malformed)
    ));
    assert!(matches!(
        probe.compare(&cancel, |_, _| Ok::<_, Infallible>(vec![1, 1, 0, 2])),
        Err(TemporalProbeFailure::Malformed)
    ));
    assert!(matches!(
        probe.compare(&cancel, |_, _| Ok::<_, Infallible>(vec![1, 0, 0, 1])),
        Err(TemporalProbeFailure::Disagreement(1))
    ));
    assert!(matches!(
        probe.compare(&cancel, |words, stop| {
            stop.cancel(CancelCause::Deadline);
            Ok::<_, Infallible>(words.iter().map(|word| u32::from(*word != 0)).collect())
        }),
        Err(TemporalProbeFailure::Cancelled(CancelCause::Deadline))
    ));
    assert_eq!(native, ordinary);

    let (_, empty) = replay_temporal_corpus_with_probe(
        vec![corpus_row(dir, 7, None, &open, None)],
        &corpus_limits(1),
        &Cancel::new(),
        NonZeroUsize::MIN,
    )
    .unwrap();
    assert!(empty
        .compare::<Infallible>(&Cancel::new(), |_, _| panic!("empty launch"))
        .unwrap()
        .is_empty());
    let (native, capped) = replay_temporal_corpus_with_probe(
        rows(),
        &corpus_limits(2),
        &Cancel::new(),
        NonZeroUsize::MIN,
    )
    .unwrap();
    assert_eq!(native, ordinary);
    assert!(matches!(
        capped.compare::<Infallible>(&Cancel::new(), |_, _| panic!("denied launch")),
        Err(TemporalProbeFailure::Capacity)
    ));
}

#[cfg(feature = "gpu-temporal-probe")]
#[test]
#[ignore = "requires a qualified CUDA device"]
#[trace(
    "FR-1076-AC-1",
    "FR-1076-AC-2",
    "FR-1084-AC-1",
    "FR-1084-AC-2",
    "FR-1084-AC-3"
)]
fn replay_corpus_temporal_probe_matches_native_on_cuda() {
    use fsl_command::command::corpus_replay::{
        replay_temporal_corpus_with_probe, TemporalProbeFailure,
    };
    use fsl_gpu::{GpuDevice, GpuError, InvalidLaunch, U32_BLOCK_THREADS};
    use std::convert::Infallible;
    use std::mem::size_of;

    let workspace = tempfile::tempdir().unwrap();
    let dir = workspace.path();
    setup_probe_fixture(dir);
    let wide: Vec<_> = (0..32)
        .map(|stamp| (stamp, if stamp == 31 { 2 } else { 0 }))
        .collect();
    let fixtures = [
        probe_fixture(&[(0, 0), (2, 2)], 40),
        probe_fixture(&[(0, 0), (32, 2)], 40),
        probe_fixture(&[(0, 2), (33, 2)], 40),
        probe_fixture(&wide, 40),
    ];
    let count = U32_BLOCK_THREADS as usize + 3;
    let rows = || {
        (0..count)
            .rev()
            .map(|ordinal| corpus_row(dir, ordinal as u64, None, &fixtures[ordinal % 4], None))
            .collect()
    };
    let mut limits = corpus_limits(1);
    limits.rows = count;
    limits.input_bytes = count * 32 * 1024;
    limits.result_bytes = count * limits.row_result_bytes.get();
    let ordinary = replay_temporal_corpus(rows(), &limits, &Cancel::new()).unwrap();
    limits.workers = NonZeroUsize::new(4).unwrap();
    let (native, probe) = replay_temporal_corpus_with_probe(
        rows(),
        &limits,
        &Cancel::new(),
        NonZeroUsize::new(count).unwrap(),
    )
    .unwrap();
    assert_eq!(native, ordinary);
    assert!(native.iter().all(|row| output(row).ledger.is_some()));
    let expected = probe
        .compare(&Cancel::new(), |words, _| {
            assert_eq!(words.len(), count);
            assert_eq!(&words[..4], &[2, 2, 0, 1 << 31]);
            Ok::<_, Infallible>(words.iter().map(|&word| u32::from(word != 0)).collect())
        })
        .unwrap();

    let device = GpuDevice::probe().expect("CUDA hardware is required for this control");
    let cancel = Cancel::new();
    let mut kernel = device.prepare_nonzero_words(&cancel).unwrap();
    let device_bytes = count * 2 * size_of::<u32>();
    assert!(matches!(
        kernel.dispatch(&[], device_bytes, &cancel),
        Err(GpuError::InvalidLaunch(InvalidLaunch::Empty))
    ));
    assert!(matches!(
        probe.compare_on_gpu(&mut kernel, device_bytes - 1, &cancel),
        Err(TemporalProbeFailure::Backend(GpuError::DeviceMemoryLimit { needed, limit }))
            if needed == device_bytes && limit == device_bytes - 1
    ));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let stopped = Cancel::new();
        stopped.cancel(cause);
        assert!(matches!(
            probe.compare_on_gpu(&mut kernel, device_bytes, &stopped),
            Err(TemporalProbeFailure::Cancelled(actual)) if actual == cause
        ));
    }
    assert_eq!(
        probe
            .compare_on_gpu(&mut kernel, device_bytes, &cancel)
            .unwrap(),
        expected
    );
    assert_eq!(native, ordinary);
    eprintln!(
        "CUDA {:?}: {count} admitted native replay comparisons",
        device.capability()
    );
}

#[cfg(feature = "gpu-temporal-probe")]
#[test]
#[ignore = "paired native replay and CUDA verification timing requires a qualified device"]
#[trace("FR-1076-AC-1", "FR-1076-AC-2", "FR-1084-AC-1")]
fn paired_temporal_corpus_cuda_verification_overhead() {
    use fsl_command::command::corpus_replay::replay_temporal_corpus_with_probe;
    use fsl_gpu::{GpuDevice, PreparedNonzeroWords, U32_BLOCK_THREADS};
    use std::mem::size_of;
    use std::time::Instant;

    const PAIRS: usize = 11;
    type PairTimings = ([u128; 2], [u128; 4], [u128; 4]);
    let sizes = [4, 64, U32_BLOCK_THREADS as usize + 3];
    let fixture_start = Instant::now();
    let workspace = tempfile::tempdir().unwrap();
    let dir = workspace.path();
    setup_probe_fixture(dir);
    let samples = [
        vec![(0, 0), (2, 2)],
        vec![(0, 0), (1, 0), (4, 0), (10, 0), (32, 2)],
        (0..16).map(|stamp| (stamp, 0)).collect(),
        (0..32)
            .map(|stamp| (stamp, if stamp == 31 { 2 } else { 0 }))
            .collect(),
    ];
    let fixtures = samples.each_ref().map(|samples| probe_fixture(samples, 40));
    let paths: Vec<_> = (0..sizes[2])
        .map(|ordinal| {
            write(
                dir,
                &format!("timed-cuda-{ordinal}.json"),
                &fixtures[ordinal % fixtures.len()],
            )
        })
        .collect();
    let fixture_us = fixture_start.elapsed().as_micros();

    let cancel = Cancel::new();
    let started = Instant::now();
    let device = GpuDevice::probe().expect("CUDA hardware is required for this timing");
    let first_probe_us = started.elapsed().as_micros();
    let started = Instant::now();
    let mut resident = device.prepare_nonzero_words(&cancel).unwrap();
    let first_prepare_us = started.elapsed().as_micros();
    eprintln!(
        "temporal CUDA verification profile={PROFILE} capability={:?} debug_assertions={} available_workers={:?} fixture_us={fixture_us} first_context_us={first_probe_us} first_module_us={first_prepare_us}",
        device.capability(), cfg!(debug_assertions), std::thread::available_parallelism(),
    );
    eprintln!("both routes include repeated native file reads, admission, replay, evidence and serialization with shared warm filesystem caches. Fresh CUDA observations include context, module and workspace setup and teardown in the same process. Resident observations reuse the context, module and warmed workspace and transfer every batch.");

    for count in sizes {
        let row_count = NonZeroUsize::new(count).unwrap();
        let mut limits = corpus_limits(4);
        limits.rows = count;
        limits.input_bytes = count * 32 * 1024;
        limits.result_bytes = count * limits.row_result_bytes.get();
        let device_bytes = count * 2 * size_of::<u32>();
        let rows = || {
            paths[..count]
                .iter()
                .enumerate()
                .rev()
                .map(|(ordinal, path)| prepared_corpus_row(path, ordinal as u64, None, None))
                .collect()
        };
        let cpu = || {
            let started = Instant::now();
            let rows = rows();
            let intake_us = started.elapsed().as_micros();
            let native = replay_temporal_corpus(rows, &limits, &Cancel::new()).unwrap();
            (native, [started.elapsed().as_micros(), intake_us])
        };
        let cuda = |prepared: Option<&mut PreparedNonzeroWords>| {
            let started = Instant::now();
            let mut fresh = prepared.is_none().then(|| {
                let device = GpuDevice::probe().unwrap();
                device.prepare_nonzero_words(&cancel).unwrap()
            });
            let kernel = prepared.unwrap_or_else(|| fresh.as_mut().unwrap());
            let setup_us = started.elapsed().as_micros();
            let intake = Instant::now();
            let rows = rows();
            let intake_us = intake.elapsed().as_micros();
            let (native, probe) =
                replay_temporal_corpus_with_probe(rows, &limits, &Cancel::new(), row_count)
                    .unwrap();
            let comparison = Instant::now();
            let compared = probe.compare_on_gpu(kernel, device_bytes, &cancel).unwrap();
            let compare_us = comparison.elapsed().as_micros();
            drop(fresh);
            let total_us = started.elapsed().as_micros();
            assert!(compared.iter().map(|row| row.ordinal).eq(0..count as u64));
            (native, [total_us, intake_us, setup_us, compare_us])
        };

        let (expected, _) = cpu();
        assert!(expected.iter().all(|row| output(row).ledger.is_some()));
        let (primed, first_resident) = cuda(Some(&mut resident));
        assert_eq!(primed, expected);
        let mut timings = Vec::with_capacity(PAIRS);
        for pair in 0..PAIRS {
            let ((native, cpu_time), (fresh, fresh_time), (warm, warm_time)) = if pair % 2 == 0 {
                (cpu(), cuda(None), cuda(Some(&mut resident)))
            } else {
                let warm = cuda(Some(&mut resident));
                let fresh = cuda(None);
                (cpu(), fresh, warm)
            };
            assert_eq!(native, expected);
            assert_eq!(fresh, native);
            assert_eq!(warm, native);
            timings.push((cpu_time, fresh_time, warm_time));
        }
        let median = |value: fn(&PairTimings) -> u128| {
            let mut sorted: Vec<_> = timings.iter().map(value).collect();
            sorted.sort_unstable();
            sorted[PAIRS / 2]
        };
        let cpu_us = median(|row| row.0[0]);
        let fresh_us = median(|row| row.1[0]);
        let warm_us = median(|row| row.2[0]);
        let source_bytes = std::fs::metadata(dir.join("seen.native")).unwrap().len();
        let input_bytes = source_bytes * count as u64
            + paths[..count]
                .iter()
                .map(|path| std::fs::metadata(path).unwrap().len())
                .sum::<u64>();
        let output_bytes = expected
            .iter()
            .map(|row| output(row).outcome.len())
            .sum::<usize>();
        let ledger_bytes = expected
            .iter()
            .map(|row| output(row).ledger.as_ref().unwrap().len())
            .sum::<usize>();
        let events: usize = (0..count)
            .map(|ordinal| samples[ordinal % samples.len()].len())
            .sum();
        eprintln!("temporal CUDA verification rows={count} events={events} lengths=2,5,16,32 workers={} wave_rows={} input_bytes={input_bytes} outcome_bytes={output_bytes} ledger_bytes={ledger_bytes} total_device_transfer_bytes={device_bytes} first_resident_us={first_resident:?}", limits.workers, limits.wave_rows);
        eprintln!("pairs={PAIRS} cpu_median_us={cpu_us} fresh_median_us={fresh_us} resident_median_us={warm_us} fresh_over_cpu={:.3} resident_over_cpu={:.3} cpu_intake_median_us={} fresh_setup_median_us={} resident_comparison_median_us={}", fresh_us as f64 / cpu_us as f64, warm_us as f64 / cpu_us as f64, median(|row| row.0[1]), median(|row| row.1[2]), median(|row| row.2[3]));
        eprintln!("paired times in us, CPU [total, intake], each CUDA [total, intake, setup, comparison] {timings:?}");
    }
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        if let Some(peak) = status.lines().find(|line| line.starts_with("VmHWM:")) {
            eprintln!("temporal CUDA verification process {peak}");
        }
    }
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

fn output(
    row: &command::corpus_replay::CorpusResult,
) -> &command::corpus_replay::CorpusPublication {
    let CorpusOutcome::Published(output) = &row.outcome else {
        panic!("expected native publication for {}", row.ordinal);
    };
    output
}

fn with_ledger(request: &Value, file: &str) -> Value {
    let mut request = request.clone();
    request["request"]["clause"]["selection"]["temporal"]["evidence_ledger"] = json!(file);
    request
}

fn assert_native_refusal(row: &command::corpus_replay::CorpusResult, cause: &str) {
    let output = output(row);
    assert_eq!(output.exit_code, 20);
    let diagnostic = std::str::from_utf8(output.diagnostic.as_ref().expect("native diagnostic"))
        .expect("canonical JSON");
    assert!(diagnostic.contains(cause), "{diagnostic}");
    assert!(output.ledger.is_none());
}

#[test]
#[trace("FR-1076-AC-2")]
fn replay_corpus_temporal_shared_ledger_preserves_distinct_keys_and_exact_snapshots() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let unit = dir.join("seen.native");
    let source = std::fs::read_to_string(&unit).unwrap();
    std::fs::write(
        &unit,
        source
            + "\ntemporal Other using w over (r: Reading) clock \"plant-ms\" on origin \
               { eventually[0,4] holds(r.level = 1) }\n",
    )
    .unwrap();
    let mut other_request = request(1);
    let other_selection = &mut other_request["request"]["clause"]["selection"]["temporal"];
    other_selection["name"] = json!("Other");
    other_selection["trace"]["timestamped"]["observations"][1]["stamp"] = json!(3);

    let (_, seen) = printed(dir, "seen-first.json", &request(0));
    write(
        dir,
        "seen-ledger.json",
        &seen["items"][0]["evidence_ledger"],
    );
    let (_, both) = printed(
        dir,
        "other-first.json",
        &with_ledger(&other_request, "seen-ledger.json"),
    );
    let seen_entry = &seen["items"][0]["evidence_ledger"]["results"][0];
    let both_entries = both["items"][0]["evidence_ledger"]["results"]
        .as_array()
        .unwrap();
    assert_eq!(both_entries.len(), 2);
    assert!(both_entries.contains(seen_entry));
    let other_entry = both_entries
        .iter()
        .find(|entry| entry["key"] != seen_entry["key"])
        .expect("Other establishes a distinct obligation key");
    assert_ne!(
        other_entry["result_identity"],
        seen_entry["result_identity"]
    );
    assert_eq!(
        other_entry["result_identity"],
        both["items"][0]["result_identity"]
    );
    write(
        dir,
        "shared-ledger.json",
        &both["items"][0]["evidence_ledger"],
    );
    let repair = correction(&seen, 2);
    let (_, corrected) = printed(
        dir,
        "seen-repair.json",
        &with_ledger(&repair, "shared-ledger.json"),
    );
    let wrong_key = correction(&both, 2);
    write(
        dir,
        "corrected-ledger.json",
        &corrected["items"][0]["evidence_ledger"],
    );
    let path = write(
        dir,
        "wrong-key.json",
        &with_ledger(&wrong_key, "corrected-ledger.json"),
    );
    let native_wrong_key =
        command::run(&mut RunRequest::new(&path, &mut crate::negotiation::Fr290))
            .expect_err("a predecessor held for Other cannot authorize a Seen correction");
    let native_diagnostic = native_wrong_key.value().expect("native diagnostic");
    assert_eq!(native_diagnostic["details"]["cause"], "predecessor-unknown");
    let native_diagnostic =
        fsl_foundation::canonical_json::encode_value(&native_diagnostic).unwrap();

    for workers in [1, 2, 4] {
        let slot = LedgerAuthority::new(None);
        let other_slot = LedgerAuthority::new(None);
        let rows = vec![
            corpus_row(dir, 6, Some(4), &repair, Some(other_slot)),
            corpus_row(dir, 5, Some(4), &wrong_key, Some(slot.clone())),
            corpus_row(dir, 3, Some(4), &repair, Some(slot.clone())),
            corpus_row(dir, 4, None, &other_request, Some(slot.clone())),
            corpus_row(dir, 2, None, &request(0), Some(slot)),
        ];
        let actual = replay_temporal_corpus(rows, &corpus_limits(workers), &Cancel::new()).unwrap();
        for (row, expected) in [
            (&actual[0], &seen),
            (&actual[1], &corrected),
            (&actual[2], &both),
        ] {
            let published = output(row);
            assert_eq!(
                published.outcome,
                fsl_foundation::canonical_json::encode_value(expected).unwrap()
            );
            assert_eq!(
                published.ledger.as_deref(),
                Some(
                    fsl_foundation::canonical_json::encode_value(
                        &expected["items"][0]["evidence_ledger"]
                    )
                    .unwrap()
                    .as_slice()
                ),
            );
        }
        assert_native_refusal(&actual[3], "predecessor-unknown");
        assert_eq!(
            output(&actual[3]).diagnostic.as_ref(),
            Some(&native_diagnostic)
        );
        assert_native_refusal(&actual[4], "no-ledger");
    }
}

#[test]
#[trace("FR-1076-AC-2")]
fn replay_corpus_temporal_output_denial_keeps_authority_absent() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let (_, original) = printed(dir, "original.json", &request(0));
    let repair = correction(&original, 2);
    let mut declined = request(0);
    declined["request"]["clause"]["selection"]["temporal"]["relation"] =
        json!({"superseding":"missing-prior-result"});
    let later_repair = correction(&original, 2);

    for workers in [1, 2, 4] {
        let mut limits = corpus_limits(workers);
        let alone = replay_temporal_corpus(
            vec![corpus_row(dir, 1, None, &repair, None)],
            &limits,
            &Cancel::new(),
        )
        .unwrap();
        let refusal = output(&alone[0]);
        let refusal_bytes = refusal.outcome.len() + refusal.diagnostic.as_ref().unwrap().len();
        let original_bytes = fsl_foundation::canonical_json::encode_value(&original)
            .unwrap()
            .len()
            + fsl_foundation::canonical_json::encode_value(
                &original["items"][0]["evidence_ledger"],
            )
            .unwrap()
            .len();
        assert!(refusal_bytes < original_bytes);
        // Both slots are fully funded. The original reaches native
        // correction settlement but its result+ledger cannot publish.
        limits.row_result_bytes = NonZeroUsize::new(refusal_bytes).unwrap();
        limits.result_bytes = 2 * refusal_bytes;
        let slot = LedgerAuthority::new(None);
        let actual = replay_temporal_corpus(
            vec![
                corpus_row(dir, 0, None, &request(0), Some(slot.clone())),
                corpus_row(dir, 1, Some(0), &repair, Some(slot)),
            ],
            &limits,
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(actual[0].outcome, CorpusOutcome::ResultBudget);
        assert_native_refusal(&actual[1], "no-ledger");

        // A native refusal is published as such, with no ledger authority
        // for a dependent revision either.
        let slot = LedgerAuthority::new(None);
        let actual = replay_temporal_corpus(
            vec![
                corpus_row(dir, 2, None, &declined, Some(slot.clone())),
                corpus_row(dir, 3, Some(2), &later_repair, Some(slot)),
            ],
            &corpus_limits(workers),
            &Cancel::new(),
        )
        .unwrap();
        assert_native_refusal(&actual[0], "no-ledger");
        assert_native_refusal(&actual[1], "no-ledger");
    }
}

#[test]
#[trace("FR-1076-AC-4", "FR-1076-AC-5", "FR-287-AC-15")]
fn replay_corpus_batch_keeps_each_deadline_live_through_settlement() {
    use command::{corpus_replay::replay_temporal_corpus, DeadlineCheckpoint};
    use std::sync::Arc;
    use std::time::Duration;

    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let mut timed = request(0);
    timed["request"]["deadline_ms"] = json!(1_000);
    let timed_path = write(dir, "batch-deadline.json", &timed);
    let command::PreparedRun::Clause(timed_request) = command::prepare_run_with_test_clock(
        &RunRequest::new(&timed_path, &mut crate::negotiation::Fr290),
        Arc::new(|checkpoint| {
            if checkpoint == DeadlineCheckpoint::RunPublication {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        }),
    )
    .unwrap()
    else {
        panic!("prepared temporal row")
    };
    let mut rows = vec![CorpusRevision {
        ordinal: 0,
        revision: "deadline-row".into(),
        after: None,
        authority: None,
        request: *timed_request,
    }];
    for ordinal in 1..4 {
        rows.push(corpus_row(dir, ordinal, None, &request(0), None));
    }
    let limits = CorpusLimits {
        wave_rows: NonZeroUsize::new(4).unwrap(),
        workers: NonZeroUsize::new(4).unwrap(),
        ..corpus_limits(4)
    };
    let actual = replay_temporal_corpus(rows, &limits, &Cancel::new()).unwrap();
    assert_eq!(actual[0].ordinal, 0);
    assert_eq!(output(&actual[0]).exit_code, 22);
    assert!(output(&actual[0]).ledger.is_none());
    for row in &actual[1..] {
        assert!(output(row).ledger.is_some());
    }
}

#[test]
#[trace("FR-1076-AC-1", "FR-1076-AC-2", "FR-1076-AC-3")]
fn replay_corpus_temporal_cancel_at_publication_keeps_only_the_committed_wave() {
    use command::corpus_replay::replay_temporal_corpus_with_test_publication;

    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let (_, original) = printed(dir, "original.json", &request(0));
    let base = fsl_foundation::canonical_json::encode_value(&original).unwrap();
    for workers in [1, 2, 4] {
        let mut limits = corpus_limits(workers);
        limits.wave_rows = NonZeroUsize::new(2).unwrap();
        let cancel = Cancel::new();
        let slot = LedgerAuthority::new(None);
        let rows = vec![
            corpus_row(dir, 4, Some(2), &request(0), Some(slot.clone())),
            corpus_row(dir, 3, None, &request(1), None),
            corpus_row(
                dir,
                2,
                Some(0),
                &correction(&original, 2),
                Some(slot.clone()),
            ),
            corpus_row(dir, 1, None, &request(1), None),
            corpus_row(dir, 0, None, &request(0), Some(slot)),
        ];
        let actual = replay_temporal_corpus_with_test_publication(rows, &limits, &cancel, |wave| {
            if wave == 1 {
                cancel.cancel(CancelCause::Deadline);
            }
        })
        .unwrap();
        assert_eq!(output(&actual[0]).outcome, base);
        assert!(output(&actual[1]).ledger.is_some());
        for index in [2, 3] {
            assert_eq!(
                actual[index].outcome,
                CorpusOutcome::Cancelled {
                    cause: CancelCause::Deadline,
                    started: true
                },
            );
        }
        assert_eq!(
            actual[4].outcome,
            CorpusOutcome::Cancelled {
                cause: CancelCause::Deadline,
                started: false
            },
        );
    }
}

#[test]
#[trace("FR-1076-AC-4", "FR-1076-AC-5")]
fn replay_corpus_batch_campaign_cancel_discards_staged_rows() {
    use command::corpus_replay::replay_temporal_corpus_with_test_publication;

    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    setup(dir);
    let rows: Vec<_> = (0..4)
        .map(|ordinal| corpus_row(dir, ordinal, None, &request(0), None))
        .collect();
    let limits = CorpusLimits {
        wave_rows: NonZeroUsize::new(4).unwrap(),
        workers: NonZeroUsize::new(4).unwrap(),
        ..corpus_limits(4)
    };
    let cancel = Cancel::new();
    let actual = replay_temporal_corpus_with_test_publication(
        rows,
        &limits,
        &cancel,
        |wave| {
            if wave == 0 {
                cancel.cancel(CancelCause::Requested);
            }
        },
    )
    .unwrap();
    assert!(actual.iter().all(|row| matches!(
        &row.outcome,
        CorpusOutcome::Cancelled {
            cause: CancelCause::Requested,
            started: true
        }
    )));
}
