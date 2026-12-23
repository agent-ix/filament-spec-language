// SPDX-License-Identifier: AGPL-3.0-or-later
//! Semantic corpus projection of native protocol refinement and actual replay.

use fsl_foundation::unique_json::Deep;
use fsl_replay::outcome::RefinementReplayOutput;
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::Value;

use super::{Execution, Failure, Inputs, Partition};

#[derive(Serialize)]
struct Projection<'a> {
    label: &'a str,
    proof_basis: Option<&'a str>,
    certification: Option<&'a str>,
    settlement_basis: Option<&'a str>,
    failure: Option<FailureProjection<'a>>,
    replay: Option<ReplayProjection>,
}

#[derive(Serialize)]
struct FailureProjection<'a> {
    kind: &'a str,
    position: Option<&'a str>,
}

#[derive(Serialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
enum ReplayProjection {
    ReproducedWithEvaluatedWitness,
    Inconclusive {
        cause: Value,
    },
    Stopped {
        cause: String,
        setting: Option<String>,
        bound: Option<u64>,
        needed: Option<String>,
    },
}

#[implements("FR-350-AC-72")]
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
    let items = super::array(&request["request"]["items"], "/request/items")?;
    let [item] = items else {
        return Err(Failure::decode(
            "/request/items",
            "requires exactly one protocol-refinement item",
        ));
    };
    if item["kind"] != "refinement" || !item["temporal"]["abstract_subject"]["protocol"].is_object()
    {
        return Err(Failure::decode(
            "/request/items/0",
            "requires a refinement with its native abstract protocol selection",
        ));
    }
    let execution =
        super::native_analyze::execute(inputs, file, bytes, operands, analysis, cancel)?;
    let actual = project(&execution.actual)?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: execution.bytes,
        partition: Partition::Result,
    })
}

#[implements("FR-350-AC-72")]
pub(super) fn project(outcome: &Value) -> Result<Value, Failure> {
    let items = super::array(&outcome["items"], "/items")?;
    let [item] = items else {
        return Err(Failure::decode(
            "/items",
            "native refinement returned no unique outcome item",
        ));
    };
    let record = super::object(&item["record"], "/items/0/record")?;
    let label = record
        .get("result")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            Failure::decode(
                "/items/0/record/result",
                "native refinement returned no result label",
            )
        })?;
    let failure = item
        .get("counterexample")
        .and_then(|counterexample| counterexample.get("refinement_failure"))
        .map(|failure| {
            let kind = super::text(
                &failure["kind"],
                "/items/0/counterexample/refinement_failure/kind",
            )?;
            Ok::<_, Failure>(FailureProjection {
                kind: match kind {
                    "NoAbstractMatch" => "no-abstract-match",
                    other => other,
                },
                position: failure.get("position").and_then(Value::as_str),
            })
        })
        .transpose()?;
    let replay = item
        .get("replay")
        .filter(|replay| !replay.is_null())
        .map(|replay| {
            let actual: RefinementReplayOutput = serde_json::from_value(replay.clone())
                .map_err(|error| Failure::decode("/items/0/replay", error.to_string()))?;
            actual
                .validate_shape()
                .map_err(|error| Failure::decode("/items/0/replay", error.to_string()))?;
            Ok::<_, Failure>(match actual {
                RefinementReplayOutput::ReproducedWithEvaluatedWitness { .. } => {
                    ReplayProjection::ReproducedWithEvaluatedWitness
                }
                RefinementReplayOutput::Inconclusive { cause, .. } => {
                    ReplayProjection::Inconclusive { cause }
                }
                RefinementReplayOutput::Stopped {
                    cause,
                    setting,
                    bound,
                    needed,
                    ..
                } => ReplayProjection::Stopped {
                    cause,
                    setting,
                    bound,
                    needed,
                },
            })
        })
        .transpose()?;
    let actual = serde_json::to_value(Projection {
        label,
        proof_basis: record
            .get("basis")
            .and_then(|basis| basis.get("type"))
            .and_then(Value::as_str),
        certification: record.get("certification").and_then(Value::as_str),
        settlement_basis: item["axes"].get("settlement").and_then(Value::as_str),
        failure,
        replay,
    })
    .map_err(|error| Failure::decode("", error.to_string()))?;
    Ok(actual)
}
