// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit native caller execution inside the shared vector settlement scope.

use std::path::Path;

use filament_exact::Cancel;
use fsl_command::unique_json::{self, Deep};
use ix_trace_rs::implements;

use super::super::runtime_i11::NativeI11Caller;
use super::super::{ConsumerType, Expected, Operation, Vector};
use super::{Execution, Failure, InputFile, InputKind, Inputs, Partition};

#[implements("FR-1061-AC-6")]
fn request<'a>(inputs: &'a Inputs<'_>) -> Result<Option<(&'a InputFile, &'a [u8])>, Failure> {
    // This literal selects only the named host route. The real caller validates
    // the manifest and all policy facts; this grants no effect authority.
    if !inputs.files.iter().any(|(file, bytes)| {
        file.kind == InputKind::Bytes && bytes.as_slice() == b"refund-fixture/1"
    }) {
        return Ok(None);
    }
    let mut selected = None;
    let mut other = false;
    let mut malformed = None;
    for (file, bytes) in &inputs.files {
        if file.kind != InputKind::Input {
            continue;
        }
        let document = match unique_json::read(bytes) {
            Ok(document) => document,
            Err(message) => {
                malformed = Some(Failure::decode(&file.path, message));
                continue;
            }
        };
        if document
            .get("contract_version")
            .and_then(serde_json::Value::as_str)
            == Some("filament.effect-decision/v1")
        {
            if selected.replace((*file, bytes.as_slice())).is_some() {
                return Err(Failure::decode(
                    "/input/files",
                    "multiple I11 input documents",
                ));
            }
        } else {
            other = true;
        }
    }
    if selected.is_some() {
        if let Some(failure) = malformed {
            return Err(failure);
        }
        if other
            || inputs
                .files
                .iter()
                .any(|(file, _)| file.kind == InputKind::Call)
        {
            return Err(Failure::decode(
                "/input/files",
                "I11 input mixed with another request or call",
            ));
        }
    }
    Ok(selected)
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
pub(in crate::qualification) fn with_settlement<C: NativeI11Caller, R>(
    vector: &Vector,
    root: &Path,
    caller: &C,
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
    let cancel = Cancel::new();
    let prepared = match panic_to_tool(|| {
        caller
            .prepare(bytes, &cancel)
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
        panic_to_tool(|| Ok(caller.invoke(&prepared, &input_root, history.path(), &cancel)));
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
        actual: Deep::new(value),
        bytes: Some(bytes),
        partition: Partition::Result,
    })
}

#[implements("FR-1061-AC-6")]
fn panic_to_tool<T>(run: impl FnOnce() -> Result<T, Failure>) -> Result<T, Failure> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run))
        .unwrap_or_else(|payload| Err(Failure::panic(payload)))
}
