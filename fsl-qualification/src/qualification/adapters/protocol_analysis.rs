// SPDX-License-Identifier: AGPL-3.0-or-later
//! Corpus projection of one public native protocol-analysis outcome item.

use fsl_foundation::unique_json::Deep;
use fsl_foundation::wire_format::WireFormat;
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::Value;

use super::{Execution, Failure, Inputs, Partition};

#[derive(Serialize)]
struct ItemProjection<'a> {
    label: &'a str,
    counterexample_kind: Option<&'a str>,
    deciding_element: Option<&'a str>,
    trace_position: Option<&'a str>,
    cause: Option<&'a Value>,
}

#[ix_trace_rs::string_edge]
#[implements("FR-350-AC-66", "FR-350-AC-67")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    overrides: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (file, bytes) = super::native_run::request(inputs, WireFormat::AnalyzeRequest)?
        .ok_or_else(|| Failure::decode("/input/files", "requires one native-analyze/1 request"))?;
    let document = fsl_foundation::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/input/files", message))?;
    let items = super::array(&document["request"]["items"], "/request/items")?;
    let [item] = items else {
        return Err(Failure::decode(
            "/request/items",
            "requires exactly one protocol-analysis item",
        ));
    };
    if !matches!(
        item["kind"].as_str(),
        Some("local-projection" | "realizability")
    ) {
        return Err(Failure::decode(
            "/request/items/0/kind",
            "requires local-projection or realizability",
        ));
    }
    let execution =
        super::native_analyze::execute(inputs, file, bytes, overrides, analysis, cancel)?;
    let actual = project(&execution.actual)?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: execution.bytes,
        partition: Partition::Result,
    })
}

#[implements("FR-350-AC-66", "FR-350-AC-67")]
#[ix_trace_rs::string_edge]
fn project(outcome: &Value) -> Result<Value, Failure> {
    let items = super::array(&outcome["items"], "/items")?;
    let [item] = items else {
        return Err(Failure::decode(
            "/items",
            "analysis returned no unique outcome item",
        ));
    };
    let record = super::object(&item["record"], "/items/0/record")?;
    let label = record
        .get("result")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            Failure::decode(
                "/items/0/record/result",
                "analysis returned no result label",
            )
        })?;
    let (counterexample_kind, deciding_element, trace_position) = match item.get("counterexample") {
        Some(found) => {
            let kind = super::text(&found["kind"], "/items/0/counterexample/kind")?;
            let witness = &found["separating_witness"];
            let deciding = super::text(
                &witness["deciding_element"],
                "/items/0/counterexample/separating_witness/deciding_element",
            )?;
            let position = super::text(
                &witness["trace_position"],
                "/items/0/counterexample/separating_witness/trace_position",
            )?;
            (Some(kind), Some(deciding), Some(position))
        }
        None => (None, None, None),
    };
    serde_json::to_value(ItemProjection {
        label,
        counterexample_kind,
        deciding_element,
        trace_position,
        cause: record.get("cause"),
    })
    .map_err(|error| Failure::decode("", error.to_string()))
}
