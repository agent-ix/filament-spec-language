// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-323 "Replay result rows" for the replay arms beyond a function
//! replay: the observed-temporal, model-graph and protocol-analysis rows.

use filament_checked::model::protocol::Port;
use filament_checked::model::state_graph::PredicateRole;
use fsl_eval::temporal::TemporalOutcome;
use fsl_package::protocol_view::PortRef;
use serde::Serialize;
use serde_json::value::RawValue;
use serde_json::Value;

use super::{limit_wire, LimitWire};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::model_check::counterexample::ObservedTemporalKind;
use fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::result::replay_values::{
    GraphReplayResult, GraphReplaySettlement, ProtocolReplayResult, ProtocolReplaySettlement,
    WalkDisagreement,
};
use fsl_replay_base::result::wire::temporal::{replay_locus_wire, replay_outcome_wire};
use fsl_replay_base::result::wire::CauseWire;
use fsl_replay_base::result::CauseCodecError;
use fsl_replay_base::result::{
    HybridReplayResult, HybridReplaySettlement, ObservedTemporalResult, ObservedTemporalSettlement,
};

const REPRODUCED: &str = "reproduced-with-evaluated-witness";
const INCONCLUSIVE: &str = "inconclusive";

#[derive(Serialize)]
struct HybridWire {
    arm: &'static str,
    settlement: &'static str,
    category: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    replay: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    disagreement: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<HybridLimitWire>,
}

#[derive(Serialize)]
struct HybridLimitWire {
    limit: &'static str,
    value: String,
    setting: &'static str,
}

fn static_wire(outcome: &fsl_replay_base::hybrid_replay::record::StaticReplay) -> Value {
    match outcome {
        fsl_replay_base::hybrid_replay::record::StaticReplay::Consistent => {
            serde_json::json!({"outcome": "consistent"})
        }
        fsl_replay_base::hybrid_replay::record::StaticReplay::Inconsistent { at, check } => {
            serde_json::json!({
                "outcome": "inconsistent",
                "at": at.to_string(),
                "check": check.number(),
            })
        }
    }
}

fn exact_wire(outcome: &fsl_replay_base::hybrid_replay::record::ExactRecord) -> Value {
    match outcome {
        fsl_replay_base::hybrid_replay::record::ExactRecord::NotExact => {
            serde_json::json!({"outcome": "not-exact"})
        }
        fsl_replay_base::hybrid_replay::record::ExactRecord::NotReproduced { at, check } => {
            serde_json::json!({
                "outcome": "not-reproduced",
                "at": at.to_string(),
                "check": check.number(),
            })
        }
    }
}

/// The FR-323 `hybrid` result row.
pub(super) fn hybrid(result: &HybridReplayResult) -> Result<String, CauseCodecError> {
    let (settlement, replay, counterexample, disagreement, limit) = match &result.settlement {
        HybridReplaySettlement::Reproduced {
            replay,
            counterexample: _,
        } => (
            "reproduced-with-evaluated-witness",
            Some(serde_json::json!({
                "static": static_wire(&replay.static_outcome),
                "exact": {"outcome": "reproduced"},
            })),
            fsl_replay_base::result::hybrid_counterexample(result).cloned(),
            None,
            None,
        ),
        HybridReplaySettlement::ReproducedWithValidatedWitness { replay } => (
            "reproduced-with-validated-witness",
            Some(serde_json::json!({
                "static": static_wire(&replay.static_outcome),
                "exact": {"outcome": "not-exact"},
            })),
            fsl_replay_base::result::hybrid_counterexample(result).cloned(),
            None,
            None,
        ),
        HybridReplaySettlement::Inconclusive {
            replay,
            disagreement,
        } => {
            let disagreement_type = match disagreement {
                fsl_replay_base::result::HybridTraceDisagreement::NotReproduced { .. } => {
                    "not-reproduced"
                }
                fsl_replay_base::result::HybridTraceDisagreement::NotExact { .. } => "not-exact",
            };
            (
                INCONCLUSIVE,
                Some(serde_json::json!({
                    "static": static_wire(&replay.static_outcome),
                    "exact": replay.exact.as_ref().map(exact_wire),
                })),
                None,
                Some(serde_json::json!({
                    "cause": "hybrid-trace",
                    "disagreement": {
                        "type": disagreement_type,
                        "counterexample": fsl_replay_base::result::hybrid_counterexample(result).cloned().unwrap_or(Value::Null),
                    }
                })),
                None,
            )
        }
        HybridReplaySettlement::Incomplete { stop } => (
            "incomplete",
            None,
            None,
            None,
            Some(HybridLimitWire {
                limit: stop.cause.as_str(),
                value: match stop.needed.map(|needed| needed.amount) {
                    Some(
                        filament_exact::Needed::Exact(amount)
                        | filament_exact::Needed::AtLeast(amount),
                    ) => amount.to_string(),
                    Some(filament_exact::Needed::Unrepresentable) => "unrepresentable".to_owned(),
                    None => String::new(),
                },
                setting: stop.setting.unwrap_or(""),
            }),
        ),
    };
    let row = HybridWire {
        arm: "hybrid",
        settlement,
        category: match &result.settlement {
            HybridReplaySettlement::Reproduced { .. }
            | HybridReplaySettlement::ReproducedWithValidatedWitness { .. } => "success",
            HybridReplaySettlement::Inconclusive { .. } => "inconclusive",
            HybridReplaySettlement::Incomplete { .. } => "incomplete",
        },
        replay,
        counterexample,
        disagreement,
        limit,
    };
    Ok(serde_json::to_string(&row)?)
}

#[derive(Serialize)]
struct ObservedWire {
    arm: &'static str,
    settlement: &'static str,
    category: &'static str,
    position: String,
    outcome: Value,
    undefined_locus: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    parity: Option<ParityWire>,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<LimitWire>,
}

#[derive(Serialize)]
struct ParityWire {
    expected: ExpectedWire,
    expected_position: String,
    actual_locus: Option<usize>,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
enum ExpectedWire {
    Formula,
    UndefinedEvaluation {
        locus: Value,
        cause: &'static str,
        #[serde(skip_serializing_if = "Option::is_none")]
        detail: Option<MalformedNumberDetail>,
    },
}

fn expected_wire(expected: &ObservedTemporalKind) -> Result<ExpectedWire, CauseCodecError> {
    Ok(match expected {
        ObservedTemporalKind::Formula => ExpectedWire::Formula,
        ObservedTemporalKind::UndefinedEvaluation { locus, cause } => {
            ExpectedWire::UndefinedEvaluation {
                locus: replay_locus_wire(locus)?,
                cause: fsl_replay_base::outcome::label::undefined_reason(cause),
                detail: MalformedNumberDetail::from_cause(cause),
            }
        }
    })
}

/// The `observed-temporal` row of `result`.
pub(super) fn observed(
    row_category: &'static str,
    result: &ObservedTemporalResult,
    owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
    w: &fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<String, CauseCodecError> {
    let outcome = replay_outcome_wire(result.outcome(), owner, *w)?;
    let category = if matches!(result.outcome(), TemporalOutcome::Pending) {
        "pending"
    } else {
        row_category
    };
    let parity = result
        .parity()
        .map(|parity| {
            Ok::<_, CauseCodecError>(ParityWire {
                expected: expected_wire(parity.expected())?,
                expected_position: parity.expected_position().index().to_string(),
                actual_locus: parity.actual_locus().map(|locus| locus.index()),
            })
        })
        .transpose()?;
    let wire = ObservedWire {
        arm: "observed-temporal",
        settlement: match result.settlement() {
            ObservedTemporalSettlement::ReproducedWithEvaluatedWitness => REPRODUCED,
            ObservedTemporalSettlement::Inconclusive => INCONCLUSIVE,
        },
        category,
        position: result.position().index().to_string(),
        outcome,
        undefined_locus: result.undefined_locus().map(|locus| locus.index()),
        parity,
        limit: result.stop().map(limit_wire),
    };
    Ok(serde_json::to_string(&wire)?)
}

#[derive(Serialize)]
struct GraphWire {
    arm: &'static str,
    settlement: &'static str,
    category: &'static str,
    evaluated_predicates: Vec<PredicateWire>,
    closure_nodes: Option<String>,
    first_target: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    disagreement: Option<CauseWire<Box<RawValue>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<ReachedWire>,
}

#[derive(Serialize)]
struct PredicateWire {
    role: &'static str,
    value: bool,
}

#[derive(Serialize)]
struct ReachedWire {
    limit: &'static str,
    value: String,
    setting: &'static str,
}

impl TryFrom<&StopRecord> for ReachedWire {
    type Error = CauseCodecError;

    fn try_from(record: &StopRecord) -> Result<Self, Self::Error> {
        let (limit, value) =
            ModelCheckLimit::reached(record).ok_or(CauseCodecError::Shape("replay limit"))?;
        Ok(Self {
            limit: limit.as_str(),
            value: value.to_string(),
            setting: limit.setting(),
        })
    }
}

/// The `model-graph` row of `result`.
pub(super) fn model_graph(
    row_category: &'static str,
    result: &GraphReplayResult,
    w: &fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<String, CauseCodecError> {
    let wire = GraphWire {
        arm: "model-graph",
        settlement: match &result.settlement {
            GraphReplaySettlement::Reproduced => REPRODUCED,
            GraphReplaySettlement::Inconclusive(_) => INCONCLUSIVE,
            GraphReplaySettlement::Stopped(_) => "incomplete",
        },
        category: row_category,
        evaluated_predicates: result
            .evaluated_predicates
            .iter()
            .map(|(role, value)| PredicateWire {
                role: match role {
                    PredicateRole::Target if result.unique_path => "to",
                    PredicateRole::Target => "target",
                    PredicateRole::From => "from",
                },
                value: *value,
            })
            .collect(),
        closure_nodes: result.closure_nodes.map(|nodes| nodes.to_string()),
        first_target: result
            .first_target
            .as_ref()
            .map(fsl_replay_base::shared_wire::state_key_text),
        disagreement: match &result.settlement {
            GraphReplaySettlement::Inconclusive(cause) => Some(CauseWire::of(cause, None, w)?),
            GraphReplaySettlement::Reproduced | GraphReplaySettlement::Stopped(_) => None,
        },
        limit: match &result.settlement {
            GraphReplaySettlement::Stopped(reached) => Some(ReachedWire::try_from(reached)?),
            GraphReplaySettlement::Reproduced | GraphReplaySettlement::Inconclusive(_) => None,
        },
    };
    Ok(serde_json::to_string(&wire)?)
}

#[derive(Serialize)]
struct ProtocolWire<'a> {
    arm: &'static str,
    settlement: &'static str,
    category: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    disagreement: Option<WalkWire<'a>>,
}

#[derive(Serialize)]
struct WalkWire<'a> {
    kind: &'static str,
    reason: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    port: Option<PortWire<'a>>,
}

#[derive(Serialize)]
struct PortWire<'a> {
    node: &'a filament_contract_model::CheckedNodeId,
    port: &'static str,
}

impl<'a> From<&'a PortRef> for PortWire<'a> {
    fn from(port: &'a PortRef) -> Self {
        Self {
            node: &port.node,
            port: match port.port {
                Port::Enter => "enter",
                Port::Exit => "exit",
            },
        }
    }
}

impl<'a> From<&'a WalkDisagreement> for WalkWire<'a> {
    fn from(disagreement: &'a WalkDisagreement) -> Self {
        let (reason, port) = match disagreement {
            WalkDisagreement::UnknownChoice => ("unknown-choice", None),
            WalkDisagreement::NotMustMerge => ("not-must-merge", None),
            WalkDisagreement::StepNotSuccessor(port) => {
                ("step-not-successor", Some(PortWire::from(port)))
            }
            WalkDisagreement::ActionMismatch => ("action-mismatch", None),
            WalkDisagreement::WrongBranch => ("wrong-branch", None),
            WalkDisagreement::NotTheStatedDivergence => ("not-the-stated-divergence", None),
            WalkDisagreement::Cut => ("cut", None),
        };
        Self {
            kind: "walk",
            reason,
            port,
        }
    }
}

/// The `protocol-analysis` row of `result`.
pub(super) fn protocol_analysis(
    row_category: &'static str,
    result: &ProtocolReplayResult,
) -> Result<String, CauseCodecError> {
    let wire = ProtocolWire {
        arm: "protocol-analysis",
        settlement: match &result.settlement {
            ProtocolReplaySettlement::Reproduced => REPRODUCED,
            ProtocolReplaySettlement::Inconclusive(_) => INCONCLUSIVE,
        },
        category: row_category,
        disagreement: match &result.settlement {
            ProtocolReplaySettlement::Reproduced => None,
            ProtocolReplaySettlement::Inconclusive(walk) => Some(WalkWire::from(walk)),
        },
    };
    Ok(serde_json::to_string(&wire)?)
}
