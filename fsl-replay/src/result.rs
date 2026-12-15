// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay result adapters over the base envelopes.
pub(crate) mod wire;
pub use fsl_replay_base::result::{
    incomplete_fields_json, projected_fields_json, read_bounded, runtime_value_path_json,
    CauseCodecError, DecidingElement, DisagreementCause, EvaluatedValue, FailureEvidence, HybridReplayRecord,
    HybridReplayResult, HybridReplaySettlement, HybridTraceDisagreement,
    IncompleteProjectionNativeFailure, InputArmResult, InputSettlement, ObservedTemporalParity,
    ObservedTemporalResult, ObservedTemporalSettlement, ReplayResult, ReplayResultVerdict,
    SeparatingWitnessRecord, SeparationReason, SeparationRefusal, TemporalDecisive,
    WitnessArmResult, WitnessCheck, WitnessFailure, WitnessSettlement,
};
#[cfg(test)]
#[path = "../../fsl-replay-base/src/result/result_fixtures.rs"]
pub(crate) mod tests;
