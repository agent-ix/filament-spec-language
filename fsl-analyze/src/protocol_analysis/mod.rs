// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer facade over the protocol engine plus analyzer-owned adapters.

pub mod conformance;
mod item;
mod project;
pub mod recording;
pub mod recording_workflow_bindings;
pub(crate) use fsl_engine_protocol::protocol_analysis::{
    finite_replay, obligation_order, realize, recording_input, recording_request,
};

pub(crate) use item::settle;
pub(crate) use item::finite_replay_limits;
pub(crate) use item::finite_replay_item;
pub(crate) use item::package_finite_replay_item;
pub use item::ProtocolAnalysisArtifact;
pub use item::{projection_item, realizability_item};
pub(crate) use item::{projection_item_owned, realizability_item_owned};

pub use fsl_engine_protocol::protocol_analysis::finite_replay::{
    ClaimReport, FiniteReplayReport, SuppliedTrace, TraceDefect,
};
pub use fsl_engine_protocol::protocol_analysis::manifest;
pub use fsl_engine_protocol::protocol_analysis::profile::{unsupported_construct, Profile};
pub use fsl_engine_protocol::protocol_analysis::project::{
    ProjectionOutcome, ProjectionRefusal, ProjectionRequest,
};
pub use project::project;
#[cfg(feature = "test-support")]
pub use fsl_engine_protocol::protocol_analysis::realize::realize_tampered;
pub use fsl_engine_protocol::protocol_analysis::realize::{
    realize, replay_counterexample, replay_strategy, RealizabilityOutcome, RealizabilityRefusal,
    RealizabilityRequest, ANALYZER,
};
pub use fsl_engine_protocol::protocol_analysis::step_view::protocol_step_view;
pub use fsl_engine_protocol::protocol_analysis::subject::{
    protocol_subject, protocol_subject_from_input, SubjectBindings, SubjectPackage, SubjectRefusal,
};
