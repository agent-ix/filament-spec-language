// SPDX-License-Identifier: AGPL-3.0-or-later
//! Listed source-backed native batch-monitor requests through the selected Driver host.

use std::collections::BTreeMap;
use std::path::Path;

use filament_semantic_value::catalog::Category;
use fsl_command::command::{RequestOverrides, RunLimits};
use fsl_foundation::SettingName;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{Execution, Failure, InputFile, InputKind, Inputs};

#[implements("FR-350-AC-36")]
pub(super) fn requires_host(vector: &super::Vector, root: &std::path::Path) -> bool {
    if Inputs::read(vector, root)
        .is_ok_and(|inputs| request(&inputs).is_ok_and(|found| found.is_some()))
    {
        return true;
    }
    // A missing or unreadable listed dependency must not hide the monitor
    // request from the host preflight. Peek only at listed input envelopes.
    vector.input.files.iter().any(|file| {
        if file.kind != InputKind::Input {
            return false;
        }
        let Ok(relative) = super::safe_input_path(&file.path, "/input/files") else {
            return false;
        };
        let Ok(path) = std::fs::canonicalize(root.join(relative)) else {
            return false;
        };
        if !path.starts_with(root) {
            return false;
        }
        std::fs::read(path)
            .ok()
            .and_then(|bytes| fsl_foundation::unique_json::read(&bytes).ok())
            .and_then(|document| {
                document
                    .get("format")
                    .and_then(Value::as_str)
                    .map(str::to_owned)
            })
            .is_some_and(|format| {
                format == fsl_foundation::wire_format::WireFormat::MonitorRequest.as_str()
            })
    })
}

#[implements("FR-350-AC-34")]
#[implements("FR-563-AC-22")]
#[ix_trace_rs::string_edge]
pub(super) fn request<'a>(
    inputs: &'a Inputs<'_>,
) -> Result<Option<(&'a InputFile, &'a [u8])>, Failure> {
    use fsl_foundation::wire_format::WireFormat;

    let mut candidates = Vec::new();
    let mut malformed = Vec::new();
    let mut other_native_paths = Vec::new();
    for (file, bytes) in &inputs.files {
        if file.kind == InputKind::Bytes && crate::runtime_owner_input::selects_i11_manifest(bytes)
        {
            other_native_paths.push(file.path.clone());
        }
        if file.kind != InputKind::Input {
            continue;
        }
        let document = match fsl_foundation::unique_json::read(bytes) {
            Ok(document) => document,
            Err(message) => {
                malformed.push((file, message));
                continue;
            }
        };
        if crate::runtime_owner_input::selects(&document) {
            other_native_paths.push(file.path.clone());
            continue;
        }
        match document.get("format").and_then(Value::as_str) {
            Some(format) if format == WireFormat::MonitorRequest.as_str() => {
                candidates.push((*file, bytes.as_slice(), document));
            }
            Some(format)
                if [
                    WireFormat::RunRequest,
                    WireFormat::AnalyzeRequest,
                    WireFormat::MonitorRequest,
                ]
                .iter()
                .any(|wire| wire.as_str() == format) =>
            {
                other_native_paths.push(file.path.clone());
            }
            _ => {}
        }
    }

    // Only the unique owner can name auxiliaries. A candidate cannot remove
    // itself from ambiguity checking by naming its own path as records.
    let owners: Vec<_> = candidates
        .iter()
        .filter(|(file, bytes, document)| {
            candidates.len() == 1
                || (fsl_command::command::monitor::validate_batch_request(bytes).is_ok()
                    && candidates.iter().all(|(other, _, _)| {
                        other.path == file.path
                            || auxiliary_paths(file, document).contains(&other.path)
                    }))
        })
        .collect();
    if !candidates.is_empty() && owners.len() != 1 {
        return Err(Failure::decode(
            "/input/files",
            "more than one native request",
        ));
    }
    let auxiliary = owners
        .first()
        .map(|(file, _, document)| auxiliary_paths(file, document))
        .unwrap_or_default();
    if let Some((file, message)) = malformed
        .into_iter()
        .find(|(file, _)| !auxiliary.contains(&file.path))
    {
        return Err(Failure::decode(&file.path, message));
    }
    candidates.retain(|(file, _, _)| !auxiliary.contains(&file.path));
    let other_native = other_native_paths
        .iter()
        .any(|path| !auxiliary.contains(path));
    let mut selected = None;
    for (file, bytes, _) in candidates {
        if selected.is_some() {
            return Err(Failure::decode(
                "/input/files",
                "more than one native request",
            ));
        }
        selected = Some((file, bytes));
    }

    if selected.is_some()
        && (other_native
            || inputs
                .files
                .iter()
                .any(|(file, _)| file.kind == InputKind::Call))
    {
        return Err(Failure::decode(
            "/input/files",
            "native monitor request is ambiguous with another native request or call input",
        ));
    }
    Ok(selected)
}

#[implements("FR-563-AC-22")]
fn auxiliary_paths(file: &InputFile, document: &Value) -> std::collections::BTreeSet<String> {
    let base = Path::new(&file.path).parent().unwrap_or(Path::new(""));
    listed_references(document)
        .into_iter()
        .filter(|(_, pointer)| {
            pointer == "/request/records" || pointer.starts_with("/request/observations/")
        })
        .map(|(path, _)| base.join(path).to_string_lossy().into_owned())
        .collect()
}

#[implements("FR-287-AC-15")]
#[implements("FR-350-AC-32", "FR-350-AC-33", "FR-350-AC-35", "FR-350-AC-36")]
#[implements("FR-350-AC-86")]
#[ix_trace_rs::string_edge]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    host: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    use fsl_foundation::wire_format::WireFormat;

    let document = fsl_foundation::unique_json::read(bytes)
        .map_err(|message| Failure::decode(&file.path, message))?;
    if document.get("format").and_then(Value::as_str) != Some(WireFormat::MonitorRequest.as_str()) {
        return Err(Failure::decode(
            "/format",
            "expected native-monitor/2 request",
        ));
    }
    let references = listed_references(&document);
    validate_references(inputs, file, &references)?;
    let additional_references: Vec<String> =
        references.iter().map(|(path, _)| path.clone()).collect();
    let directory = super::listed_request_directory(inputs, file, bytes, &additional_references)?;

    let parsed = fsl_foundation::setting::parse_operands(operands.iter().map(String::as_str))
        .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    let mut stages = BTreeMap::new();
    let mut accounting = BTreeMap::new();
    for (setting, bound) in parsed {
        match setting {
            SettingName::Stage(setting) => {
                stages.insert(setting, bound);
            }
            SettingName::Accounting(setting) => {
                accounting.insert(setting, bound);
            }
        }
    }
    let overrides = RequestOverrides {
        limits: (!stages.is_empty()).then_some(&stages),
        accounting: (!accounting.is_empty()).then_some(&accounting),
        ..RequestOverrides::default()
    };
    let host =
        host.ok_or_else(|| Failure::decode("", "native monitor host was not preflighted"))?;
    let result = host.run_specialized(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &overrides,
        cancel,
    );
    let (encoded, category, completed_batch) = match result {
        Ok(result) => {
            let category = Category::ALL
                .into_iter()
                .find(|category| category.exit_code() == result.exit_code)
                .ok_or_else(|| {
                    Failure::decode("", "native monitor returned an unknown exit category")
                })?;
            let bytes = result
                .value
                .to_bytes()
                .map_err(|error| Failure::decode("", error.to_string()))?;
            (bytes, category, true)
        }
        Err(error) => {
            let outcome = error.outcome_document();
            let category = outcome.category();
            let bytes = fsl_command::outcome_format::outcome_document_bytes(&outcome)
                .map_err(|error| Failure::decode("", error.to_string()))?;
            (bytes, category, false)
        }
    };
    let actual = fsl_foundation::unique_json::read(&encoded)
        .map_err(|message| Failure::decode("", message))?;
    if completed_batch
        && actual.get("format").and_then(Value::as_str)
            != Some(fsl_foundation::wire_format::WireFormat::MonitorRun.as_str())
    {
        return Err(Failure::decode(
            "",
            "native monitor route returned no monitor-run document",
        ));
    }
    Ok(Execution {
        actual,
        bytes: Some(encoded),
        partition: super::partition(category),
    })
}

#[implements("FR-563-AC-22")]
pub(super) fn is_valid_batch(inputs: &Inputs<'_>) -> bool {
    let Ok(Some((file, bytes))) = request(inputs) else {
        return false;
    };
    if fsl_command::command::monitor::validate_batch_request(bytes).is_err() {
        return false;
    }
    let Ok(document) = fsl_foundation::unique_json::read(bytes) else {
        return false;
    };
    validate_references(inputs, file, &listed_references(&document)).is_ok()
}

#[implements("FR-350-AC-83")]
#[implements("FR-350-AC-34", "FR-563-AC-22")]
#[ix_trace_rs::string_edge]
pub(super) fn listed_references(document: &Value) -> Vec<(String, String)> {
    let request = document.get("request").and_then(Value::as_object);
    let mut references = Vec::new();
    for member in ["records", "ledger", "state"] {
        if let Some(path) = request
            .and_then(|request| request.get(member))
            .and_then(Value::as_str)
        {
            references.push((path.to_owned(), format!("/request/{member}")));
        }
    }
    if let Some(observations) = request
        .and_then(|request| request.get("observations"))
        .and_then(Value::as_object)
    {
        for (key, value) in observations {
            let Some(path) = value.as_str() else {
                continue;
            };
            references.push((
                path.to_owned(),
                format!("/request/observations/{}", pointer_segment(key)),
            ));
        }
    }
    let mut file_references = Vec::new();
    collect_file_references_with_pointers(document, "", &mut file_references);
    references.extend(file_references);
    references
}

#[implements("FR-350-AC-83")]
#[implements("FR-350-AC-34")]
#[implements("FR-563-AC-22")]
pub(super) fn validate_references(
    inputs: &Inputs<'_>,
    request_file: &InputFile,
    references: &[(String, String)],
) -> Result<(), Failure> {
    let mut available = std::collections::BTreeSet::new();
    for (file, _) in &inputs.files {
        let path = super::safe_input_path(&file.path, "/input/files")?;
        if !available.insert(path) {
            return Err(Failure::decode(
                "/input/files",
                "duplicate listed input path",
            ));
        }
    }
    let request_path = super::safe_input_path(&request_file.path, "/input/files")?;
    let directory = request_path.parent().unwrap_or(Path::new(""));
    for (reference, pointer) in references {
        let relative = super::safe_input_path(reference, pointer)?;
        let resolved = directory.join(relative);
        if !available.contains(&resolved) {
            return Err(Failure::decode(
                pointer,
                format!(
                    "native monitor request references unlisted input {}",
                    resolved.display()
                ),
            ));
        }
    }
    Ok(())
}

#[implements("FR-350-AC-34")]
fn collect_file_references_with_pointers(
    value: &Value,
    pointer: &str,
    references: &mut Vec<(String, String)>,
) {
    let mut pending = vec![(pointer.to_owned(), value)];
    while let Some((pointer, value)) = pending.pop() {
        match value {
            Value::Object(members) => {
                for (name, child) in members {
                    let child_pointer = format!("{pointer}/{}", pointer_segment(name));
                    if name == "file" {
                        if let Some(path) = child.as_str() {
                            references.push((path.to_owned(), child_pointer.clone()));
                        }
                    }
                    pending.push((child_pointer, child));
                }
            }
            Value::Array(values) => {
                for (index, child) in values.iter().enumerate() {
                    pending.push((format!("{pointer}/{index}"), child));
                }
            }
            _ => {}
        }
    }
}

fn pointer_segment(value: &str) -> String {
    value.replace('~', "~0").replace('/', "~1")
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_analyze::analyze::document::Negotiate;
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::cell::Cell;

    struct RefuseItems;

    impl Negotiate for RefuseItems {
        fn negotiate(
            &self,
            _item: &fsl_analyze::analyze::ClaimItem,
            _candidates: &fsl_route::CandidateOutcome,
        ) -> (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ) {
            (fsl_route::routing::RouteDisposition::InvalidRequest, None)
        }
    }

    struct Host(Cell<usize>);

    impl crate::qualify::NativeAnalysis for Host {
        fn classify_expected(
            &self,
            _subject: &crate::qualification::Subject,
            _expected: &crate::qualification::Expected,
        ) -> Option<bool> {
            Some(false)
        }

        fn analyze(
            &self,
            _path: &std::path::Path,
            _limits: RunLimits,
            _caller: &fsl_command::command::CommandLimits,
            _cancel: &fsl_replay::Cancel,
        ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
            unreachable!("the native monitor fixture uses the run host")
        }

        fn run_specialized(
            &self,
            path: &std::path::Path,
            limits: RunLimits,
            overrides: &RequestOverrides<'_>,
            cancel: &fsl_replay::Cancel,
        ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
            self.0.set(self.0.get() + 1);
            fsl_command::command::run(&fsl_command::command::RunRequest {
                limits,
                overrides: *overrides,
                providers: Vec::new(),
                options: fsl_analyze::provider::ProviderOptions::default(),
                cancel: Some(cancel),
                execution_cancel: Some(cancel),
                ..fsl_command::command::RunRequest::new(path, &RefuseItems)
            })
        }
    }

    const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.event-position.false-extension/v1";
record Sample { x: Int[0, 2]; }
temporal TrueAtEnd using t over (s: Sample) clock "steps" on origin {
    eventually[0,2] holds(s.x = 2)
}
temporal FalseBounded using t over (s: Sample) clock "steps" on origin {
    eventually[0,1] holds(s.x = 2)
}
"#;

    fn fixture(records: &[u8], records_path: &str) -> (Vec<InputFile>, Vec<Vec<u8>>) {
        let request = json!({"format":"native-monitor/2","accounting_policy":"filament.value.accounting/v2","request":{
            "program":{"source":{"file":"source.native","authority":"test","identity":"trace","document":"Trace","formal_revision":1}},
            "models":[],"clauses":[{"name":"TrueAtEnd"},{"name":"FalseBounded"}],
            "clocks":{"steps":{"kind":"event_position","sequence_authority":"steps"}},
            "trace":{"kind":"finite"},"records":records_path
        }});
        (
            vec![
                InputFile {
                    kind: InputKind::Input,
                    path: "monitor.json".into(),
                },
                InputFile {
                    kind: InputKind::Source,
                    path: "source.native".into(),
                },
                InputFile {
                    kind: InputKind::Input,
                    path: records_path.into(),
                },
            ],
            vec![
                serde_json::to_vec(&request).unwrap(),
                SOURCE.as_bytes().to_vec(),
                records.to_vec(),
            ],
        )
    }

    fn snapshot_fixture() -> (Vec<InputFile>, Vec<Vec<u8>>) {
        const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.event-position.false-extension/v1";
model M = "test/counter";
function Noop using v(): Boolean pure { true }
temporal Reach using t0 over (c: M::Counter) clock "model-steps" on origin {
    eventually[0,2] holds(c.value = 2)
}
temporal Short using t0 over (c: M::Counter) clock "model-steps" on origin {
    eventually[0,1] holds(c.value = 2)
}
"#;
        let records =
            b"{\"observation\":\"s0\"}\n{\"observation\":\"s1\"}\n{\"observation\":\"s2\"}\n";
        let request = json!({"format":"native-monitor/2","accounting_policy":"filament.value.accounting/v2","request":{
            "program":{"source":{"file":"source.native","authority":"test","identity":"counter-monitor","document":"CounterMonitor","formal_revision":1}},
            "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter-model.json","authority":"test","identity":"counter-model","document":"CounterModel","formal_revision":1}}],
            "clauses":[{"name":"Reach","over":{"reference":{"population":"ix://test/counter/counters","key":"c1"}}}],
            "trace":{"kind":"finite"},
            "observations":{"s0":"s0.json","s1":"s1.json","s2":"s2.json"},
            "records":"records.jsonl"
        }});
        let mut files = vec![
            InputFile {
                kind: InputKind::Input,
                path: "monitor.json".into(),
            },
            InputFile {
                kind: InputKind::Source,
                path: "source.native".into(),
            },
            InputFile {
                kind: InputKind::Model,
                path: "counter-model.json".into(),
            },
            InputFile {
                kind: InputKind::Input,
                path: "records.jsonl".into(),
            },
        ];
        let mut contents = vec![
            serde_json::to_vec(&request).unwrap(),
            SOURCE.as_bytes().to_vec(),
            include_bytes!(
                "../../../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"
            )
            .to_vec(),
            records.to_vec(),
        ];
        for (index, value) in [0, 1, 2].into_iter().enumerate() {
            let path = format!("s{index}.json");
            let mut snapshot = json!({
                "format":"filament.state.snapshot/v1",
                "identity":{"authority":"test","identity":format!("f-{index}")},
                "observation":"current",
                "model":{"identity":"test/counter"},
                "anchor":{"kind":"initialization","name":"start"},
                "populations":[{"population":"ix://test/counter/counters","complete":true,
                    "objects":[{"key":"c1","type":"ix://test/counter/Counter",
                        "fields":{"value":{"integer":value.to_string()}}}]}]
            });
            if index == 1 {
                snapshot["populations"][0]["objects"][0]["fields"]["value"]["integer"] =
                    json!("not-an-integer");
            }
            files.push(InputFile {
                kind: InputKind::Input,
                path,
            });
            contents.push(serde_json::to_vec(&snapshot).unwrap());
        }
        (files, contents)
    }

    fn inputs<'a>(files: &'a [InputFile], contents: &'a [Vec<u8>]) -> Inputs<'a> {
        Inputs {
            files: files
                .iter()
                .zip(contents)
                .map(|(file, bytes)| (file, bytes.clone()))
                .collect(),
            unreadable_bytes: Vec::new(),
        }
    }

    #[test]
    #[trace("FR-350-AC-32", "FR-350-AC-33")]
    fn batch_monitor_keeps_the_complete_document_and_three_record_positions() {
        let records = (0..=2)
            .map(|value| {
                json!({"observation":{"sample":{"x":{"integer":value.to_string()}}}}).to_string()
            })
            .collect::<Vec<_>>()
            .join("\n")
            + "\n";
        let (files, contents) = fixture(records.as_bytes(), "records.jsonl");
        let inputs = inputs(&files, &contents);
        let (file, bytes) = request(&inputs).unwrap().expect("monitor request selected");
        let host = Host(Cell::new(0));
        let result = execute(
            &inputs,
            file,
            bytes,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .unwrap();

        assert_eq!(host.0.get(), 1, "the public host runs once");
        let document = result.actual.into_inner();
        assert_eq!(document["format"], "filament.monitor-run/1", "{document}");
        let bytes = result
            .bytes
            .expect("the adapter retains the operation bytes");
        assert_eq!(
            fsl_foundation::unique_json::read(&bytes)
                .unwrap()
                .into_inner(),
            document,
            "the entire monitor-run document is the comparison value"
        );
        let events = document["events"].as_array().expect("ordered events");
        assert_eq!(events.first().unwrap()["position"], 0, "{document}");
        assert_eq!(events.last().unwrap()["position"], 2, "{document}");
        assert!(
            events
                .iter()
                .any(|event| { event["clause"] == "TrueAtEnd" && event["category"] == "success" }),
            "{document}"
        );
        assert!(
            events.iter().any(|event| {
                event["clause"] == "FalseBounded" && event["category"] == "violation"
            }),
            "{document}"
        );
        assert_eq!(document["summary"]["records"], 3, "{document}");

        let expected = crate::qualification::Expected::Value {
            value: fsl_foundation::unique_json::Deep::new(document.clone()),
        };
        assert_eq!(
            crate::qualification::settle_vector(&expected, &document),
            crate::qualification::VectorOutcome::Passed
        );
        for mutation in ["position", "category"] {
            let mut changed = document.clone();
            if mutation == "position" {
                changed["events"][0][mutation] = json!(99);
            } else {
                changed["events"][0][mutation] = json!("refusal");
            }
            assert_eq!(
                crate::qualification::settle_vector(&expected, &changed),
                crate::qualification::VectorOutcome::Failed,
                "changing event {mutation} changes the complete-document comparison"
            );
        }
    }

    #[test]
    #[trace("FR-350-AC-32", "FR-350-AC-34")]
    fn unlisted_records_are_refused_before_the_host_and_record_refusals_stay_local() {
        let (files, contents) = fixture(b"{\"end\":true}\n", "missing.jsonl");
        let input_set = inputs(&files[..2], &contents[..2]);
        let (file, bytes) = request(&input_set)
            .unwrap()
            .expect("monitor request selected");
        let host = Host(Cell::new(0));
        let error = execute(
            &input_set,
            file,
            bytes,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .unwrap_err();
        assert_eq!(error.cause, Some("corpus-decode"));
        assert!(error.message.contains("records.jsonl") || error.message.contains("missing.jsonl"));
        assert_eq!(host.0.get(), 0, "closure failure occurs before execution");

        let records = b"{\"observation\":{\"sample\":{\"x\":{\"integer\":\"0\"}}}}\nnot-json\n{\"observation\":{\"sample\":{\"x\":{\"integer\":\"2\"}}}}\n";
        let (files, contents) = fixture(records, "records.jsonl");
        let input_set = inputs(&files, &contents);
        let (file, bytes) = request(&input_set)
            .unwrap()
            .expect("monitor request selected");
        let result = execute(
            &input_set,
            file,
            bytes,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .unwrap();
        let document = result.actual.into_inner();
        assert!(
            document["events"]
                .as_array()
                .unwrap()
                .iter()
                .any(|event| { event["record"] == 1 && event["category"] == "refusal" }),
            "{document}"
        );
        assert_eq!(
            host.0.get(),
            1,
            "record defects are handled by the monitor route"
        );
    }

    #[test]
    #[trace("FR-350-AC-35")]
    fn an_invalid_snapshot_retains_its_record_position_and_member() {
        let (files, contents) = snapshot_fixture();
        let inputs = inputs(&files, &contents);
        let (file, bytes) = request(&inputs).unwrap().expect("monitor request selected");
        let host = Host(Cell::new(0));
        let result = execute(
            &inputs,
            file,
            bytes,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .unwrap();
        let document = result.actual.into_inner();
        let refusal = document["events"]
            .as_array()
            .unwrap()
            .iter()
            .find(|event| event["record"] == 1 && event["category"] == "refusal")
            .expect("the invalid second snapshot is a record-local refusal");
        assert_eq!(refusal["record"], 1, "{document}");
        assert_eq!(
            refusal["disposition"]["diagnostics"][0]["details"]["field"], "value",
            "{document}"
        );
        assert_eq!(document["format"], "filament.monitor-run/1", "{document}");
        assert_eq!(
            host.0.get(),
            1,
            "snapshot admission occurs inside the host route"
        );
    }

    #[test]
    #[trace("FR-350-AC-34")]
    fn multiple_monitor_requests_and_malformed_input_do_not_fall_back() {
        let (files, contents) = fixture(b"", "records.jsonl");
        let mut duplicate_files: Vec<InputFile> = files
            .iter()
            .map(|file| InputFile {
                kind: file.kind,
                path: file.path.clone(),
            })
            .collect();
        let mut duplicate_contents = contents.clone();
        duplicate_files.push(InputFile {
            kind: InputKind::Input,
            path: "monitor-copy.json".into(),
        });
        duplicate_contents.push(contents[0].clone());
        assert!(request(&inputs(&duplicate_files, &duplicate_contents)).is_err());

        let mut malformed_contents = contents;
        malformed_contents[0] = b"{".to_vec();
        let error = request(&inputs(&files, &malformed_contents)).unwrap_err();
        assert_eq!(error.cause, Some("corpus-decode"));
    }
}
