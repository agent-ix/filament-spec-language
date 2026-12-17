// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol analysis engine implementation, exposed through the
//! `fsl-analyze::protocol_analysis` facade.

pub mod finite_replay;
pub mod manifest;
#[cfg(feature = "test-support")]
pub use fsl_replay_engine::protocol_analysis::native_prefix;
pub use fsl_replay_engine::protocol_analysis::obligation_order;
#[cfg(feature = "test-support")]
pub use native_prefix::{with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView};
pub mod profile;
pub mod project;
pub mod realize;
pub use fsl_replay_base::proof_result::protocol_causes::{
    InconclusiveCause, UnsupportedCause, UnsupportedSlug,
};
pub use fsl_replay_base::proof_result::protocol_evidence::{
    Action, DecisionKind, DecisionOwner, ProjectionCounterexample, ProjectionDecision,
};
pub use fsl_replay_base::proof_result::protocol_key::{
    AnalyzerIdentity, Bounds, BoundsDraft, CapacityPremise, ChannelPremise, ChoicePremise,
    DeliveryPremise, KeyReadError, LossPremise, MissingMember, OrderingPremise, OverflowPremise,
    ProjectionBoundsDraft, ProjectionKey, ProjectionKeyDraft, ProtocolAnalysisKey,
    ProtocolPremises, RealizabilityKey, RealizabilityKeyDraft,
};
pub use fsl_replay_base::protocol_analysis::arena::vocabulary::{
    ArenaNames, FindingValue, RoleStep,
};
pub use fsl_replay_base::protocol_analysis::artifact::vocabulary::*;
pub use fsl_replay_base::protocol_analysis::realizability_replay::vocabulary::*;
pub use fsl_replay_base::protocol_analysis::request::{ProjectionRequest, RealizabilityRequest};
pub use fsl_replay_base::protocol_analysis::strategy::*;
pub use fsl_replay_base::protocol_analysis::structure::vocabulary::*;
pub use fsl_replay_base::protocol_analysis::vocabulary::{
    AnalysisOutcome, PremiseRefusal, RunLimit,
};
pub use fsl_replay_base::protocol_analysis::ProtocolAnalysisResult;
pub use fsl_replay_base::result::replay_values::WalkDisagreement;
pub use fsl_replay_engine::protocol_analysis::{
    arena, replay_projection_controlled, replay_projection_counterexample,
    replay_realizability_counterexample, AssessedRoot, AssessedRootDraft, GlobalEvent,
    GlobalStructure, ProtocolAnalysisCounterexample,
};
mod native_result;
pub use fsl_replay_engine::protocol_analysis::{
    recording, recording_input, recording_request, recording_workflow_bindings,
};
pub mod step_view;
pub mod subject;
