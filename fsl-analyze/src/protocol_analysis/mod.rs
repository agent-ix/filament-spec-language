// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer facade over the protocol engine plus analyzer-owned adapters.

pub mod conformance;
pub(crate) mod finite_replay;
mod item;
mod project;
mod realize;
pub mod monitor_session;
pub mod recording;
pub mod recording_workflow_bindings;
pub(crate) use fsl_engine_protocol::protocol_analysis::{
    obligation_order, recording_input, recording_request,
};

pub(crate) use item::finite_replay_item;
pub(crate) use item::finite_replay_limits;
pub(crate) use item::package_finite_replay_item;
pub(crate) use item::settle;
pub use item::ProtocolAnalysisArtifact;
pub use item::{projection_item, realizability_item};
pub(crate) use item::{projection_item_owned, realizability_item_owned};

pub use fsl_engine_protocol::protocol_analysis::finite_replay::{
    SuppliedTrace, TraceDefect,
};
type ProtocolRecord = fsl_replay::ModelCheckRecord<fsl_eval::simulation::protocol::ProtocolTransition>;
/// Formula result with the original protocol settlement.
pub type ClaimReport = finite_replay::ClaimReport<ProtocolRecord>;
/// Finite trace result with the original protocol settlement.
pub type FiniteReplayReport = finite_replay::FiniteReplayReport<ProtocolRecord>;
pub use fsl_engine_protocol::protocol_analysis::manifest;
pub use fsl_engine_protocol::protocol_analysis::profile::{unsupported_construct, Profile};
pub use fsl_engine_protocol::protocol_analysis::project::{
    ProjectionOutcome, ProjectionRefusal, ProjectionRequest,
};
pub use fsl_engine_protocol::protocol_analysis::realize::{
    RealizabilityOutcome, RealizabilityRequest, ANALYZER,
};
pub use project::project;
/// Analyzer refusal with replay-owned comparison details bound at this layer.
pub type RealizabilityRefusal =
    fsl_engine_protocol::protocol_analysis::realize::RealizabilityRefusal<
        fsl_replay::ReplayRefusal,
    >;
pub use fsl_engine_protocol::protocol_analysis::step_view::{
    ConcreteRefinementRun, ProtocolRefinementGraph, ProtocolRefinementView, RefinementEdge,
    RefinementLabel, RefinementPathError,
};
pub use fsl_engine_protocol::protocol_analysis::subject::{
    protocol_subject, protocol_subject_from_input, SubjectBindings, SubjectPackage, SubjectRefusal,
};
#[cfg(feature = "test-support")]
pub use realize::realize_tampered;
pub use realize::{
    protocol_refinement_view, protocol_step_view, realize, replay_counterexample, replay_strategy,
};
