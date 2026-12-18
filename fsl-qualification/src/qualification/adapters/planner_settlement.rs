// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full planner requests settled by the host's original admitted operation.

use fsl_analyze::analyze::document::CompositionSettlementRefusal;
use fsl_command::command::{RunCause, RunLimits};
use fsl_foundation::unique_json::Deep;
use fsl_replay::planner::{Budget, DischargeSource, PlannerResult, ReadLimits};
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::Value;

use super::{Execution, Failure, InputKind, Inputs, Partition};
use crate::qualify::NativeCompositionRequest;

#[derive(Serialize)]
struct Projection<'a> {
    value: &'static str,
    basis: &'static str,
    certification: Option<&'static str>,
    slots: Vec<SlotProjection>,
    discharge: Vec<DischargeProjection<'a>>,
}

#[derive(Serialize)]
struct SlotProjection {
    slot: usize,
    value: &'static str,
}

#[derive(Serialize)]
struct DischargeProjection<'a> {
    slot: usize,
    role: &'static str,
    source: SourceProjection<'a>,
    relation: &'static str,
}

#[derive(Serialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
enum SourceProjection<'a> {
    OwnResult,
    Pool { index: usize },
    Peer { slot: Option<usize> },
    Supplied { constraint: Value },
    Environment { name: &'a str },
}

#[derive(Serialize)]
struct RefusalProjection<'a> {
    code: &'a str,
    cause: &'a str,
    pointer: String,
}

#[implements("FR-350-AC-70")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (file, bytes) = super::native_run::request(
        inputs,
        fsl_foundation::wire_format::WireFormat::AnalyzeRequest,
    )?
    .ok_or_else(|| Failure::decode("/input/files", "requires one native-analyze/2 context"))?;
    let context = fsl_foundation::unique_json::read(bytes)
        .map_err(|error| Failure::decode("/request", error))?;
    let items = super::array(&context["request"]["items"], "/request/items")?;
    let [item] = items else {
        return Err(Failure::decode(
            "/request/items",
            "requires one explicit composition selection",
        ));
    };
    if item["kind"] != "composition" {
        return Err(Failure::decode(
            "/request/items/0/kind",
            "requires an original composition selection",
        ));
    }
    let mut settlement = None;
    for (listed, content) in &inputs.files {
        if listed.kind != InputKind::Input {
            continue;
        }
        let offered = fsl_foundation::unique_json::read(content)
            .map_err(|error| Failure::decode(&listed.path, error))?;
        if offered["format"] == fsl_replay::planner::FORMAT
            && settlement.replace(content.as_slice()).is_some() {
                return Err(Failure::decode(
                    "/input/files",
                    "multiple full planner-settlement requests",
                ));
            }
    }
    let settlement = settlement.ok_or_else(|| {
        Failure::decode(
            "/input/files",
            "requires one full planner-settlement request",
        )
    })?;
    let directory = super::listed_request_directory(inputs, file, bytes, &[])?;
    let caller = super::native_analyze::command_limits(operands)?;
    let read_limits = ReadLimits {
        input_bytes: caller.replay_input_bytes(),
    };
    let host = analysis.ok_or_else(|| Failure::decode("", "analysis host was not preflighted"))?;
    // The resolver assigns this sole explicit root before its derived items.
    // The operation revalidates that index as its own effective composition.
    let result = host.settle_composition(NativeCompositionRequest {
        path: &directory.path().join(&file.path),
        limits: RunLimits::default(),
        caller: &caller,
        cancel,
        request_index: 0,
        settlement,
        read_limits: &read_limits,
        budget: Budget::default(),
    });
    match result {
        Ok(result) => project(&result, read_limits.input_bytes),
        Err(error) => match &error.cause {
            RunCause::AnalyzeComposition(refusal) => match refusal.as_ref() {
                CompositionSettlementRefusal::Request(refusal) => value(RefusalProjection {
                    code: refusal.code(),
                    cause: refusal.cause(),
                    pointer: refusal.pointer(),
                }),
                _ => Err(Failure::decode("/request", error.to_string())),
            },
            _ => Err(Failure::decode("/request", error.to_string())),
        },
    }
}

#[implements("FR-350-AC-70")]
fn project(result: &PlannerResult, max_bytes: u64) -> Result<Execution, Failure> {
    let mut discharge = Vec::new();
    if let Some(record) = &result.discharge {
        for entry in &record.entries {
            let source = match &entry.source {
                DischargeSource::OwnResult => SourceProjection::OwnResult,
                DischargeSource::Pool(index) => SourceProjection::Pool { index: *index },
                DischargeSource::Peer => SourceProjection::Peer {
                    slot: entry.peer_slot,
                },
                DischargeSource::Environment(name) => SourceProjection::Environment { name },
                DischargeSource::Supplied(constraint) => {
                    let bytes = filament_canonical::to_vec(
                        constraint,
                        filament_canonical::Limits::new(max_bytes),
                    )
                    .map_err(|error| Failure::decode("/discharge", error.to_string()))?;
                    SourceProjection::Supplied {
                        constraint: serde_json::from_slice(&bytes)
                            .map_err(|error| Failure::decode("/discharge", error.to_string()))?,
                    }
                }
            };
            discharge.push(DischargeProjection {
                slot: entry.slot,
                role: entry.role.as_str(),
                source,
                relation: entry.relation.as_str(),
            });
        }
    }
    value(Projection {
        value: result.value.as_str(),
        basis: result.value.basis().as_str(),
        certification: result
            .certification
            .map(|certification| certification.as_str()),
        slots: result
            .slots
            .iter()
            .map(|slot| SlotProjection {
                slot: slot.slot,
                value: slot.value.as_str(),
            })
            .collect(),
        discharge,
    })
}

#[implements("FR-350-AC-70")]
fn value(value: impl Serialize) -> Result<Execution, Failure> {
    let actual =
        serde_json::to_value(value).map_err(|error| Failure::decode("", error.to_string()))?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: None,
        partition: Partition::Result,
    })
}
