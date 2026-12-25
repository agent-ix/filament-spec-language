// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-24, FSpec FR-352 "Protocol-analysis result": the closed shapes
//! of a protocol-analysis record's `kind` and `settlement` members, the
//! settlement a record is built from, and why a result was not written as a
//! record. The record itself, with its writer and strict reader, is
//! `protocol`.

use filament_contract_model::CheckedNodeId;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use super::wire::present;
use super::NativeRunReadError;
use crate::proof_result::protocol_causes::{self, UnsupportedSlug};
use crate::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use crate::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis, TerminalValue,
    UnavailabilityCause,
};
use crate::result::terminal_data::{IncompleteCause, ModelCheckLimit};
use crate::result::CauseCodecError;
use crate::shared_wire::node_id_text::{node_text, read_node_text, NodeTextError};

/// One settled protocol analysis: the FR-331 terminal value and the FR-360
/// label with its execution, truth and basis axes.
#[derive(Debug)]
pub struct ProtocolAnalysisSettlement {
    /// The FR-331 terminal value; a `proved` one is `Uncertified`.
    pub value: TerminalValue,
    /// The FR-360 label.
    pub label: ResultLabel,
    /// The FR-243 basis.
    pub basis: SettlementBasis,
    /// The FR-241 execution.
    pub execution: Execution,
    /// The FR-242 truth.
    pub truth: Truth,
}

/// The FSpec FR-290 kind a protocol-analysis record reports. It is the kind
/// of the record's key, so the two cannot disagree in a written record.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProtocolAnalysisKind {
    /// `local-projection` (FSpec FR-174).
    LocalProjection,
    /// `realizability` (FSpec FR-175).
    Realizability,
}

/// The proof basis of a protocol analysis's `proved` entry: FR-331's
/// `exhaustive`, the only basis either kind settles with (FR-573).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ProtocolProofBasis {
    /// `exhaustive`.
    Exhaustive {},
}

/// A closed FR-331 inconclusive cause of a protocol analysis (FSpec FR-331
/// "Result entries", FSL FR-573).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ProtocolInconclusiveCause {
    /// A horizon was reached with no counterexample; `depth` is the key's
    /// `max_depth`.
    BoundReached {
        /// The key's `max_depth`.
        depth: u64,
    },
    /// Realizability only: an enabled protocol activation reached the
    /// authored live-instance cap.
    InstanceBoundReached {
        /// The authored `max_live_instances` request bound.
        max_live_instances: u64,
    },
    /// The counterexample did not replay.
    ReplayDisagreed {},
    /// Realizability only: a premise the claim does not state.
    PremiseNotStated {},
    /// Realizability only: no refutation is forced.
    UnforcedRefutation {},
    /// Realizability only: the strategy table failed its replay walk.
    StrategyReplayFailed {},
    /// Realizability only: an open delivery range was cut.
    CutCount {},
    /// Realizability only: an evaluation was left undecided.
    UndecidedEvaluation {},
}

impl ProtocolInconclusiveCause {
    /// Whether the cause is admitted for `kind` (FSpec FR-331: the
    /// realizability-only causes are refused on another kind's entry).
    pub(super) fn admitted_for(self, kind: ProtocolAnalysisKind) -> bool {
        match self {
            Self::BoundReached { .. } | Self::ReplayDisagreed {} => true,
            Self::PremiseNotStated {}
            | Self::UnforcedRefutation {}
            | Self::StrategyReplayFailed {}
            | Self::CutCount {}
            | Self::UndecidedEvaluation {}
            | Self::InstanceBoundReached { .. } => kind == ProtocolAnalysisKind::Realizability,
        }
    }

    fn of(cause: &protocol_causes::InconclusiveCause, max_depth: u64) -> Self {
        match cause {
            protocol_causes::InconclusiveCause::Horizon => Self::BoundReached { depth: max_depth },
            protocol_causes::InconclusiveCause::PremiseNotStated { .. } => {
                Self::PremiseNotStated {}
            }
            protocol_causes::InconclusiveCause::ReplayDisagreed => Self::ReplayDisagreed {},
            protocol_causes::InconclusiveCause::Unforced => Self::UnforcedRefutation {},
            protocol_causes::InconclusiveCause::StrategyReplayFailed => {
                Self::StrategyReplayFailed {}
            }
            protocol_causes::InconclusiveCause::CutCount => Self::CutCount {},
            protocol_causes::InconclusiveCause::Undecided => Self::UndecidedEvaluation {},
            protocol_causes::InconclusiveCause::InstanceBoundReached { max_live_instances } => {
                Self::InstanceBoundReached {
                    max_live_instances: *max_live_instances,
                }
            }
        }
    }
}

/// The catalog code every FR-575 slug sits under.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum UnsupportedCode {
    UnsupportedProjection,
}

/// The `detail` of an `unsupported` diagnostic (FSL FR-574 Outputs).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UnsupportedDetail {
    /// The construct's checked node id, as its canonical text.
    node: String,
    /// The named policy of an `unsupported-join`, or the `fsl-eval` cause.
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    reason: Option<String>,
}

/// The FR-272 diagnostic of an `unsupported` entry: an FR-575 slug under
/// `unsupported_projection`, naming the construct's node and, where the
/// slug has one, the named policy or the `fsl-eval` cause.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnsupportedDiagnostic {
    code: UnsupportedCode,
    cause: UnsupportedSlug,
    detail: UnsupportedDetail,
}

impl UnsupportedDiagnostic {
    /// The FR-575 slug.
    #[must_use]
    pub fn slug(&self) -> UnsupportedSlug {
        self.cause
    }

    /// The construct's checked node id.
    ///
    /// # Errors
    ///
    /// [`NodeTextError`] for a node text that is not canonical, which the
    /// strict reader has already refused.
    pub fn node(&self) -> Result<CheckedNodeId, NodeTextError> {
        read_node_text(&self.detail.node)
    }

    /// The named policy of an `unsupported-join`, or the `fsl-eval` cause.
    #[must_use]
    pub fn reason(&self) -> Option<&str> {
        self.detail.reason.as_deref()
    }
}

/// What stopped a run before its method completed.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ProtocolIncompleteCause {
    /// FSpec FR-331's cause of a run a model limit stopped.
    LimitReached {
        /// The limit's name.
        limit: String,
        /// The value in force.
        value: u64,
        /// The request member that raises it.
        setting: String,
    },
    /// The common bound, deadline or cancellation stop.
    Stopped {
        /// FR-286's sole typed stop record.
        #[serde(
            serialize_with = "serialize_stop_record",
            deserialize_with = "deserialize_stop_record"
        )]
        stop: StopRecord,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StopRecordInput {
    cause: String,
    setting: Option<String>,
    bound: Option<String>,
    needed: Option<StopNeededInput>,
    location: serde_json::Value,
    call_stack: serde_json::Value,
    position: Option<StopPositionInput>,
    steps: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StopNeededInput {
    kind: String,
    amount: Option<String>,
    unit: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StopPositionInput {
    kind: String,
    index: String,
}

fn deserialize_stop_record<'de, D>(deserializer: D) -> Result<StopRecord, D::Error>
where
    D: serde::Deserializer<'de>,
{
    use filament_exact::Needed;
    use fsl_foundation::stop_record::{StopCause, StopNeeded, StopUnit};
    use serde::de::Error as _;

    let input = StopRecordInput::deserialize(deserializer)?;
    let cause = match input.cause.as_str() {
        "value-limit" => StopCause::ValueLimit,
        "storage-limit" => StopCause::StorageLimit,
        "search-limit" => StopCause::SearchLimit,
        "live-frames" => StopCause::LiveFrames,
        "input-limit" => StopCause::InputLimit,
        "deadline" => StopCause::Deadline,
        "cancelled" => StopCause::Cancelled,
        _ => return Err(D::Error::custom("unknown FR-286 stop cause")),
    };
    let setting = match input.setting {
        Some(name) => Some(
            fsl_foundation::Setting::from_name(&name)
                .ok_or_else(|| D::Error::custom("unknown FR-286 setting"))?
                .name(),
        ),
        None => None,
    };
    if !input.location.is_null() || !input.call_stack.is_null() {
        return Err(D::Error::custom(
            "protocol stop location projection must be null",
        ));
    }
    let needed = input
        .needed
        .map(|needed| {
            let amount = match (needed.kind.as_str(), needed.amount) {
                ("exact", Some(value)) => Needed::Exact(
                    value
                        .parse()
                        .map_err(|_| D::Error::custom("invalid FR-286 needed amount"))?,
                ),
                ("at-least", Some(value)) => Needed::AtLeast(
                    value
                        .parse()
                        .map_err(|_| D::Error::custom("invalid FR-286 needed amount"))?,
                ),
                ("unrepresentable", None) => Needed::Unrepresentable,
                _ => return Err(D::Error::custom("invalid FR-286 needed shape")),
            };
            let unit = match needed.unit.as_str() {
                "bits" => StopUnit::Bits,
                "digits" => StopUnit::Digits,
                "places" => StopUnit::Places,
                "bytes" => StopUnit::Bytes,
                "scalars" => StopUnit::Scalars,
                "edges" => StopUnit::Edges,
                "occurrences" => StopUnit::Occurrences,
                "frames" => StopUnit::Frames,
                "count" => StopUnit::Count,
                _ => return Err(D::Error::custom("unknown FR-286 needed unit")),
            };
            Ok(StopNeeded { amount, unit })
        })
        .transpose()?;
    let position = input
        .position
        .map(|position| {
            let kind = match position.kind.as_str() {
                "state" => "state",
                "edge" => "edge",
                _ => return Err(D::Error::custom("unknown FR-286 position kind")),
            };
            Ok(fsl_foundation::stop_record::RoutePosition {
                kind,
                index: position
                    .index
                    .parse()
                    .map_err(|_| D::Error::custom("invalid FR-286 position"))?,
            })
        })
        .transpose()?;
    Ok(StopRecord {
        cause,
        setting,
        bound: input
            .bound
            .map(|value| {
                value
                    .parse()
                    .map_err(|_| D::Error::custom("invalid FR-286 bound"))
            })
            .transpose()?,
        needed,
        location: None,
        call_stack: Vec::new(),
        position,
        steps: input
            .steps
            .map(|value| {
                value
                    .parse()
                    .map_err(|_| D::Error::custom("invalid FR-286 steps"))
            })
            .transpose()?,
    })
}

fn serialize_stop_record<S>(stop: &StopRecord, serializer: S) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    stop.wire::<serde_json::Value, _>(|_| serde_json::Value::Null)
        .serialize(serializer)
}

/// The item's FSpec FR-331 result entry without its `request_index`,
/// `backend`, `kind` and `counterexample` members (FSpec FR-352
/// `settlement`).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "result", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ProtocolSettlementEntry {
    /// `proved`, with its basis and certification.
    Proved {
        /// The proof basis.
        basis: ProtocolProofBasis,
        /// The certification.
        certification: Certification,
    },
    /// `refuted`.
    Refuted {},
    /// `inconclusive`, with its cause.
    Inconclusive {
        /// The cause.
        cause: ProtocolInconclusiveCause,
    },
    /// `unsupported`, with its diagnostic.
    Unsupported {
        /// The diagnostic.
        diagnostic: UnsupportedDiagnostic,
    },
    /// `incomplete`, with its cause.
    Incomplete {
        /// The cause.
        cause: ProtocolIncompleteCause,
    },
}

impl ProtocolSettlementEntry {
    #[implements(
        "FSpec-FR-352-AC-14",
        "FR-574-AC-8",
        "FSpec-FR-331-AC-87",
        "FR-529-AC-12",
        "FSpec-FR-492-AC-8"
    )]
    pub(super) fn of(value: &TerminalValue, max_depth: u64) -> Result<Self, ProtocolRecordError> {
        if let Some((basis, certification)) = value.proof_view() {
            return match basis {
                ProofBasis::Exhaustive => Ok(Self::Proved {
                    basis: ProtocolProofBasis::Exhaustive {},
                    certification,
                }),
                _ => Err(ProtocolRecordError::NotProtocolSettlement),
            };
        }
        let value = value.native_value();
        Ok(match value {
            TerminalValue::Refuted => Self::Refuted {},
            TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth }) => {
                Self::Inconclusive {
                    cause: ProtocolInconclusiveCause::BoundReached { depth: *depth },
                }
            }
            TerminalValue::Inconclusive(InconclusiveCause::ProtocolAnalysis(cause)) => {
                Self::Inconclusive {
                    cause: ProtocolInconclusiveCause::of(cause, max_depth),
                }
            }
            TerminalValue::Unsupported(UnavailabilityCause::ProtocolAnalysis(cause)) => {
                Self::Unsupported {
                    diagnostic: UnsupportedDiagnostic {
                        code: UnsupportedCode::UnsupportedProjection,
                        cause: cause.slug,
                        detail: UnsupportedDetail {
                            node: node_text(&cause.node)?,
                            reason: cause.detail.clone(),
                        },
                    },
                }
            }
            TerminalValue::Incomplete(_) | TerminalValue::IncompleteShared(_) => {
                let Some(IncompleteCause::Stopped { stop }) = value.incomplete_cause() else {
                    return Err(ProtocolRecordError::NotProtocolSettlement);
                };
                Self::Incomplete {
                    cause: match ModelCheckLimit::reached(stop) {
                        Some((limit, value)) => ProtocolIncompleteCause::LimitReached {
                            limit: limit.as_str().to_owned(),
                            value,
                            setting: limit.setting().to_owned(),
                        },
                        None => ProtocolIncompleteCause::Stopped {
                            stop: (**stop).clone(),
                        },
                    },
                }
            }
            _ => return Err(ProtocolRecordError::NotProtocolSettlement),
        })
    }

    /// The FR-360 label this entry's `result` corresponds to.
    pub(super) fn label(&self) -> ResultLabel {
        match self {
            Self::Proved { .. } => ResultLabel::Proved,
            Self::Refuted {} => ResultLabel::Refuted,
            Self::Inconclusive { .. } => ResultLabel::Inconclusive,
            Self::Unsupported { .. } => ResultLabel::Unsupported,
            Self::Incomplete { .. } => ResultLabel::Failed,
        }
    }
}

/// Why a protocol-analysis result was not written as a record.
#[derive(Debug, thiserror::Error)]
pub enum ProtocolRecordError {
    /// The terminal value is not one a protocol analysis settles.
    #[error("the settlement is not a protocol-analysis settlement")]
    NotProtocolSettlement,
    /// The witness's presence disagrees with the basis.
    #[error("the separating witness record's presence disagrees with the basis")]
    BasisWitness,
    /// The record would not read back: the reader's refusal.
    #[error("the record does not read back: {0}")]
    Refused(Box<NativeRunReadError>),
    /// A node id does not encode.
    #[error(transparent)]
    Node(#[from] NodeTextError),
    /// The FR-351 record is not of the protocol family.
    #[error("invalid separating witness: {0}")]
    Witness(#[from] CauseCodecError),
    /// The record could not be represented as JSON.
    #[error("cannot serialize the protocol-analysis record: {0}")]
    Json(#[from] serde_json::Error),
    /// The canonical reader refused the producer document.
    #[error("cannot read the protocol-analysis record for canonical encoding: {0}")]
    Read(#[from] filament_canonical::ReadError),
    /// The canonical encoder could not write the record.
    #[error("cannot encode the protocol-analysis record canonically: {0}")]
    Canonical(#[from] filament_canonical::Error),
}
