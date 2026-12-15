// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350 incremental clause streams over the vector's listed files only.

use std::cell::Cell;
use std::io::BufRead;
use std::path::{Component, Path};

use fsl_command::command::{
    self, CommandLimits, MonitorPreparationLimits, MonitorProviders, RunLimits,
};
use fsl_foundation::unique_json::{self, Deep};
use fsl_foundation::wire_format::WireFormat;
use fsl_foundation::SettingName;
use fsl_replay::Cancel;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::{native_monitor, native_run::NoAnalysis, Execution, Failure, InputKind, Inputs};

#[implements("FR-350-AC-82")]
fn caller_limits(operands: &[String]) -> Result<CommandLimits, Failure> {
    // Same unused plan preparation as the public batch entry. A target
    // would need Driver's preparer and is excluded before dispatch.
    let mut caller = CommandLimits::monitor(MonitorPreparationLimits {
        work: u64::MAX,
        storage: u64::MAX,
    });
    let parsed = fsl_foundation::setting::parse_operands(operands.iter().map(String::as_str))
        .map_err(|error| Failure::decode("/limits", error))?;
    for (setting, bound) in parsed {
        if matches!(setting, SettingName::Stage(stage) if !caller.exposes(stage)) {
            continue;
        }
        // The command owns which limits require items or a target. Such
        // stages never run for this self-contained clause stream.
        let mut candidate = caller.clone();
        candidate
            .set(setting, bound)
            .map_err(|error| Failure::decode("/limits", error))?;
        if candidate.require_no_routed_only().is_ok() {
            caller = candidate;
        }
    }
    Ok(caller)
}

#[implements("FR-350-AC-83")]
#[ix_trace_rs::string_edge]
fn check_records(stream: &[u8]) -> Result<(), Failure> {
    // FR-644 reads observation strings as keys in request.observations.
    // Its only record-level filesystem operation is a checkpoint write.
    // Leave malformed records to the owner for its record-local refusal.
    for (index, line) in stream.split(|byte| *byte == b'\n').enumerate() {
        let Ok(record) = unique_json::read(line) else {
            continue;
        };
        let Some(path) = record.get("checkpoint").and_then(Value::as_str) else {
            continue;
        };
        if record.as_object().is_some_and(|object| object.len() == 1)
            && !path.is_empty()
            && Path::new(path)
                .components()
                .all(|part| matches!(part, Component::Normal(_) | Component::CurDir))
        {
            return Err(Failure::decode(
                format!("/records/{index}/checkpoint"),
                "an incremental monitor vector cannot write a checkpoint",
            ));
        }
    }
    Ok(())
}

#[implements("FR-350-AC-83")]
#[ix_trace_rs::string_edge]
fn stage(
    inputs: &Inputs<'_>,
    file: &super::InputFile,
    bytes: &[u8],
) -> Result<tempfile::TempDir, Failure> {
    let document = unique_json::read(bytes).map_err(|error| Failure::decode(&file.path, error))?;
    if document.get("format").and_then(Value::as_str) != Some(WireFormat::MonitorRequest.as_str()) {
        return Err(Failure::decode("/format", "expected native-monitor/1"));
    }
    for (pointer, reason) in [
        (
            "/request/records",
            "a batch records member is outside incremental monitoring",
        ),
        ("/request/target", "target preparation requires Driver"),
        ("/request/items", "provider negotiation requires Driver"),
        (
            "/request/protocol",
            "incremental qualification selects clause streams",
        ),
    ] {
        if document.pointer(pointer).is_some() {
            return Err(Failure::decode(pointer, reason));
        }
    }
    let (source, _) = inputs.one(InputKind::Source)?;
    let references = native_monitor::listed_references(&document);
    native_monitor::validate_references(inputs, file, &references)?;
    let pointer = "/request/program/source/file";
    let named = document
        .pointer(pointer)
        .and_then(Value::as_str)
        .ok_or_else(|| Failure::decode(pointer, "expected the listed source file"))?;
    let base = Path::new(&file.path).parent().unwrap_or(Path::new(""));
    if base.join(named) != Path::new(&source.path) {
        return Err(Failure::decode(
            pointer,
            "request must name the listed source",
        ));
    }
    if let Some((_, locus)) = references.iter().find(|(_, member)| member != pointer) {
        return Err(Failure::decode(
            locus,
            "unexpected dependency in a self-contained clause stream",
        ));
    }
    super::listed_request_directory(inputs, file, bytes, &[])
}

#[implements("FR-350-AC-82", "FR-350-AC-84", "FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    operands: &[String],
    cancel: &Cancel,
) -> Result<Execution, Failure> {
    if inputs.files.len() != 3 {
        return Err(Failure::decode(
            "/input/files",
            "expected one source, request and stream",
        ));
    }
    let (file, bytes) = inputs.one(InputKind::Input)?;
    let (_, stream) = inputs.one(InputKind::Bytes)?;
    let directory = stage(inputs, file, bytes)?;
    check_records(stream)?;
    let caller = caller_limits(operands)?;
    let negotiation = NoAnalysis(Cell::new(false));
    let mut output = Vec::new();
    let mut encoding = Ok(());
    let result = command::monitor(
        &directory.path().join(&file.path),
        BufRead::split(stream, b'\n'),
        &mut |event| {
            if encoding.is_ok() {
                encoding = event.to_bytes().map(|line| {
                    output.extend(line);
                    output.push(b'\n');
                });
            }
        },
        MonitorProviders {
            negotiate: &negotiation,
            providers: Vec::new(),
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &caller,
        cancel,
    );
    if negotiation.0.get() {
        return Err(Failure::decode(
            "/request/items",
            "unexpected analysis negotiation",
        ));
    }
    let summary = match result {
        Ok(summary) => summary,
        Err(error) => {
            let outcome = error.outcome_document();
            let bytes = fsl_command::outcome_format::outcome_document_bytes(&outcome)
                .map_err(|error| Failure::decode("", error))?;
            return Ok(Execution {
                actual: unique_json::read(&bytes).map_err(|error| Failure::decode("", error))?,
                bytes: Some(bytes),
                partition: super::partition(outcome.category()),
            });
        }
    };
    encoding.map_err(|error| Failure::decode("", error))?;
    output.extend(
        summary
            .to_bytes()
            .map_err(|error| Failure::decode("", error))?,
    );
    output.push(b'\n');
    let text = std::str::from_utf8(&output).map_err(|error| Failure::decode("", error))?;
    Ok(Execution {
        actual: Deep::new(json!({"exit_code":summary.exit_code,"jsonl":text})),
        bytes: Some(output),
        partition: super::partition(summary.outcome().category()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-350-AC-83")]
    fn escaped_checkpoint_is_a_write_but_malformed_records_stay_local() {
        let records = br#"{"checkpoint":"first","check\u0070oint":"second"}
{"checkpoint":"third","end":true}
{"check\u0070oint":"fourth"}
"#;
        // The owner refuses the duplicate and the mixed record locally.
        // Only the third line can reach the checkpoint write.
        let error = check_records(records).unwrap_err();
        assert_eq!(error.cause, Some("corpus-decode"));
        assert_eq!(error.pointer, "/records/2/checkpoint");
    }

    #[test]
    #[trace("FR-350-AC-83")]
    fn a_funded_driver_target_is_still_outside_the_clause_stream() {
        let published = |name: &str| {
            filament_specification::published_file(&format!(
                "proposals/conformance-corpus-v1/fixtures/inputs/{name}"
            ))
            .unwrap()
        };
        let source = super::super::InputFile {
            kind: InputKind::Source,
            path: "run-004-positive.native".into(),
        };
        let file = super::super::InputFile {
            kind: InputKind::Input,
            path: "run-004-positive-stream.json".into(),
        };
        let stream = super::super::InputFile {
            kind: InputKind::Bytes,
            path: "run-004-positive-records.jsonl".into(),
        };
        let mut request: Value = serde_json::from_slice(published(&file.path)).unwrap();
        request["request"]["target"] = json!({
            "counter":"tick","unit":"step","width_bits":16,
            "uncertainty":{"kind":"rational","numerator":"0","denominator":"1"},
            "max_event_rate":null,"max_reading_gap":1
        });
        let inputs = Inputs {
            files: vec![
                (&source, published(&source.path).to_vec()),
                (&file, serde_json::to_vec(&request).unwrap()),
                (&stream, published(&stream.path).to_vec()),
            ],
            unreadable_bytes: Vec::new(),
        };
        let error = execute(
            &inputs,
            &["monitor.max_activations=8".into()],
            &Cancel::new(),
        )
        .unwrap_err();
        assert_eq!(error.cause, Some("corpus-decode"));
        assert_eq!(error.pointer, "/request/target");
    }
}
