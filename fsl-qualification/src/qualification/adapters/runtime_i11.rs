// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit native caller execution inside the shared vector settlement scope.

use std::path::Path;

use filament_exact::Cancel;
use fsl_foundation::unique_json;
use ix_trace_rs::implements;

use super::super::runtime_i11::NativeI11Caller;
use super::super::{ConsumerType, Expected, Operation, Vector};
use super::{panic_to_tool, Execution, Failure, InputFile, InputKind, Inputs, Partition};

#[implements("FR-1061-AC-6")]
#[implements("FR-563-AC-22")]
fn request<'a>(inputs: &'a Inputs<'_>) -> Result<Option<(&'a InputFile, &'a [u8])>, Failure> {
    // This named manifest selects only the host route. Native preparation is
    // the sole descriptor decoder and validates every policy fact afterward.
    if !inputs.files.iter().any(|(file, bytes)| {
        file.kind == InputKind::Bytes && crate::runtime_owner_input::selects_i11_manifest(bytes)
    }) {
        return Ok(None);
    }
    if inputs.files.iter().any(|(file, bytes)| {
        file.kind == InputKind::Input
            && unique_json::read(bytes).is_ok_and(|document| {
                document.get("format").and_then(serde_json::Value::as_str)
                    == Some(fsl_foundation::wire_format::WireFormat::MonitorRequest.as_str())
            })
    }) {
        super::native_monitor::request(inputs)?;
        return Ok(None);
    }
    if inputs
        .files
        .iter()
        .any(|(file, _)| file.kind == InputKind::Call)
    {
        return Err(Failure::decode(
            "/input/files",
            "I11 descriptor mixed with a call",
        ));
    }
    inputs.one(InputKind::Input).map(Some)
}

#[implements("FR-1061-AC-6")]
pub(in crate::qualification) fn requires_caller(vector: &Vector, root: &Path) -> bool {
    vector.subject.consumer_type == ConsumerType::Runtime
        && vector.subject.operation == Operation::Run
        && Inputs::read(vector, root)
            .is_ok_and(|inputs| request(&inputs).is_ok_and(|request| request.is_some()))
}

/// The callback builds the complete VectorReport while the native result,
/// original prepared input and both directory handles remain owned here.
#[implements("FR-1061-AC-5", "FR-1061-AC-6")]
#[implements("FR-350-AC-86")]
pub(in crate::qualification) fn with_settlement<C: NativeI11Caller, R>(
    vector: &Vector,
    root: &Path,
    caller: &C,
    cancel: &Cancel,
    settle: impl Fn(Result<Execution, Failure>) -> R,
) -> Option<R> {
    if vector.subject.consumer_type != ConsumerType::Runtime
        || vector.subject.operation != Operation::Run
    {
        return None;
    }
    let inputs = Inputs::read(vector, root).ok()?;
    let (file, bytes) = match request(&inputs) {
        Ok(Some(request)) => request,
        Ok(None) => return None,
        Err(failure) => return Some(settle(Err(failure))),
    };
    if !matches!(&vector.expected, Expected::Value { .. }) {
        return Some(settle(Err(Failure::decode(
            "/expected",
            "I11 requires a complete expected value",
        ))));
    }
    let prepared = match panic_to_tool(|| {
        caller
            .prepare(bytes, cancel)
            .map_err(|error| Failure::decode("/fixture/preparation", error.to_string()))
    }) {
        Ok(prepared) => prepared,
        Err(failure) => return Some(settle(Err(failure))),
    };
    let admitted_inputs = match panic_to_tool(|| {
        super::listed_request_directory(&inputs, file, bytes, caller.references(&prepared))
    }) {
        Ok(directory) => directory,
        Err(failure) => return Some(settle(Err(failure))),
    };
    let history = match tempfile::tempdir() {
        Ok(directory) => directory,
        Err(error) => {
            return Some(settle(Err(Failure::io(
                "I11 owned history root",
                error.to_string(),
            ))))
        }
    };
    let request_path = match super::safe_input_path(&file.path, "/input/files") {
        Ok(path) => path,
        Err(failure) => return Some(settle(Err(failure))),
    };
    let input_root = admitted_inputs
        .path()
        .join(request_path.parent().unwrap_or(Path::new("")));
    let invocation =
        panic_to_tool(|| Ok(caller.invoke(&prepared, &input_root, history.path(), cancel)));
    let report = match invocation {
        Err(failure) => settle(Err(failure)),
        Ok(native) => {
            let report = match &native {
                Err(fault) => settle(panic_to_tool(|| {
                    Err(Failure::decode("/fixture/invocation", fault.to_string()))
                })),
                Ok(semantic) => {
                    let observation = panic_to_tool(|| Ok(caller.observation(semantic)));
                    match observation {
                        Err(failure) => settle(Err(failure)),
                        Ok(observation) => {
                            let projected = panic_to_tool(|| match &observation {
                                Err(error) => {
                                    Err(Failure::decode("/fixture/comparison", error.to_string()))
                                }
                                Ok(observation) => serialize_observation(observation),
                            });
                            let report = settle(projected);
                            drop(observation);
                            report
                        }
                    }
                }
            };
            drop(native);
            report
        }
    };
    // Both roots and original preparation outlive the final full VectorReport,
    // including native operational faults and guarded invocation/projection panics.
    drop(history);
    drop(admitted_inputs);
    drop(prepared);
    Some(report)
}

#[implements("FR-1061-AC-5", "FR-1061-AC-6")]
fn serialize_observation(observation: &impl serde::Serialize) -> Result<Execution, Failure> {
    let bytes = serde_json::to_vec(observation).map_err(|error| {
        Failure::decode(
            "/fixture/comparison",
            format!("native observation serialization failed: {error}"),
        )
    })?;
    let value =
        unique_json::read(&bytes).map_err(|error| Failure::decode("/fixture/comparison", error))?;
    Ok(Execution {
        actual: value,
        bytes: Some(bytes),
        partition: Partition::Result,
    })
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    fn select(files: &[(InputKind, &[u8])]) -> Result<Option<Vec<u8>>, Failure> {
        let declarations: Vec<_> = files
            .iter()
            .enumerate()
            .map(|(index, (kind, _))| InputFile {
                kind: *kind,
                path: format!("inputs/{index}"),
            })
            .collect();
        let inputs = Inputs {
            files: declarations
                .iter()
                .zip(files)
                .map(|(file, (_, bytes))| (file, bytes.to_vec()))
                .collect(),
            unreadable_bytes: Vec::new(),
        };
        request(&inputs).map(|request| request.map(|(_, bytes)| bytes.to_vec()))
    }

    #[test]
    #[trace("FR-1061-AC-6")]
    fn named_manifest_routes_original_opaque_descriptor_with_owner_terminal_newlines() {
        let original = include_bytes!("../../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/descriptor.json");
        for manifest in [
            b"refund-fixture/1".as_slice(),
            b"refund-fixture/1\n",
            b"refund-fixture/1\n\n",
        ] {
            let selected = select(&[(InputKind::Bytes, manifest), (InputKind::Input, original)])
                .unwrap_or_else(|failure| panic!("{}", serde_json::to_string(&failure).unwrap()));
            assert_eq!(selected.as_deref(), Some(original.as_slice()));
        }
        // A malformed or duplicate-member descriptor is still opaque here;
        // only the native owner can decode/refuse it after this route decision.
        for original in [
            b"not JSON".as_slice(),
            br#"{"steps":[],"steps":[],"producer":"p"}"#,
        ] {
            let selected = select(&[
                (InputKind::Bytes, b"refund-fixture/1"),
                (InputKind::Input, original),
            ])
            .unwrap_or_else(|failure| panic!("{}", serde_json::to_string(&failure).unwrap()));
            assert_eq!(selected.as_deref(), Some(original));
        }
    }

    #[test]
    #[trace("FR-1061-AC-6")]
    fn named_manifest_rejects_missing_duplicate_input_and_mixed_call_ingress() {
        let manifest = (InputKind::Bytes, b"refund-fixture/1".as_slice());
        let input = (InputKind::Input, b"descriptor".as_slice());
        for (files, message) in [
            (vec![manifest], "missing Input input"),
            (vec![manifest, input, input], "more than one Input input"),
            (
                vec![manifest, input, (InputKind::Call, b"{}")],
                "I11 descriptor mixed with a call",
            ),
        ] {
            let failure = match select(&files) {
                Err(failure) => failure,
                Ok(_) => panic!("ambiguous descriptor ingress must fail before native preparation"),
            };
            assert_eq!(failure.pointer, "/input/files");
            assert_eq!(failure.cause, Some("corpus-decode"));
            assert_eq!(failure.message, message);
        }
    }

    #[test]
    #[trace("FR-1061-AC-6")]
    fn ordinary_native_authority_and_query_inputs_do_not_select_without_named_manifest() {
        for original in [
            br#"{"format":"native-run/2","accounting_policy":"filament.value.accounting/v2"}"#.as_slice(),
            br#"{"fixture":"plan-authority"}"#,
            br#"{"fixture":"closed-population-query"}"#,
            br#"{"contract_version":"filament.effect-decision/v1"}"#,
        ] {
            for manifest in [
                b"different-fixture/1".as_slice(),
                b"refund-fixture/1 ",
                b"refund-fixture/1\r\n",
            ] {
                assert!(matches!(
                    select(&[(InputKind::Input, original), (InputKind::Bytes, manifest)]),
                    Ok(None)
                ));
            }
            assert!(matches!(select(&[(InputKind::Input, original)]), Ok(None)));
        }
    }
}
