// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public native composition disposition and independent control projection.

use fsl_foundation::unique_json::Deep;
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::Value;

use super::{Execution, Failure, Inputs, Partition};

#[derive(Serialize)]
struct Projection<'a> {
    items: Vec<ItemProjection<'a>>,
}

#[derive(Serialize)]
#[serde(untagged)]
enum ItemProjection<'a> {
    Composition {
        claim_name: &'a str,
        label: &'a str,
        settled_by: &'a str,
        backend: Option<&'a Value>,
        basis: Option<&'a Value>,
        diagnostic: Option<&'a Value>,
    },
    Control {
        claim_name: &'a str,
        label: &'a str,
    },
}

#[implements("FR-350-AC-71")]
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
    .ok_or_else(|| Failure::decode("/input/files", "requires one native-analyze/1 request"))?;
    let request = fsl_foundation::unique_json::read(bytes)
        .map_err(|error| Failure::decode("/request", error))?;
    let requested = super::array(&request["request"]["items"], "/request/items")?;
    if requested.len() != 2
        || requested
            .iter()
            .filter(|item| item["kind"] == "composition")
            .count()
            != 1
    {
        return Err(Failure::decode(
            "/request/items",
            "requires a composition and one independent control",
        ));
    }
    let execution =
        super::native_analyze::execute(inputs, file, bytes, operands, analysis, cancel)?;
    let mut projected = Vec::new();
    for item in super::array(&execution.actual["items"], "/items")? {
        let claim_name = super::text(&item["claim_name"], "/items/claim_name")?;
        let record = super::object(&item["record"], "/items/record")?;
        let label = record
            .get("result")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                Failure::decode(
                    "/items/record/result",
                    "native composition returned no result label",
                )
            })?;
        let authored = requested
            .iter()
            .find(|request| request["claim"] == claim_name)
            .ok_or_else(|| {
                Failure::decode(
                    "/items/claim_name",
                    "native output names an unselected item",
                )
            })?;
        projected.push(if authored["kind"] == "composition" {
            ItemProjection::Composition {
                claim_name,
                label,
                settled_by: record
                    .get("settled_by")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        Failure::decode(
                            "/items/record/settled_by",
                            "native output names no settlement owner",
                        )
                    })?,
                backend: record.get("backend"),
                basis: record.get("basis"),
                diagnostic: record.get("diagnostic"),
            }
        } else {
            ItemProjection::Control { claim_name, label }
        });
    }
    if projected.len() != 2 {
        return Err(Failure::decode(
            "/items",
            "native output lost the composition or independent control",
        ));
    }
    let actual = serde_json::to_value(Projection { items: projected })
        .map_err(|error| Failure::decode("", error.to_string()))?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: execution.bytes,
        partition: Partition::Result,
    })
}
