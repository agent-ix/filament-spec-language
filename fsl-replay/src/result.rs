// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay result adapters over the base envelopes.
pub(crate) mod wire;
pub use fsl_replay_base::result::{CauseCodecError, DecidingElement, DisagreementCause, EvaluatedValue, HybridReplayRecord, HybridReplayResult, HybridReplaySettlement, HybridTraceDisagreement, IncompleteProjectionNativeFailure, InputArmResult, InputSettlement, ObservedTemporalParity, ObservedTemporalResult, ObservedTemporalSettlement, ReplayResult, ReplayResultVerdict, SeparatingWitnessRecord, SeparationReason, SeparationRefusal, TemporalDecisive, WitnessArmResult, WitnessCheck, WitnessFailure, WitnessSettlement, incomplete_fields_json, projected_fields_json, read_bounded, runtime_value_path_json};
pub(crate) use fsl_replay_base::result::{identity_admission,DecisiveWire,same_element,value_bytes,expression_location_json,keep_incomplete_fields_json,encode_state_value,decode_state_value,validate_state_element};
#[cfg(test)]
#[path = "../../fsl-replay-base/src/result/result_fixtures.rs"]
pub(crate) mod tests;
