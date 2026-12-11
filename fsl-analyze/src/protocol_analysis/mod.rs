// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-1: the protocol analysis engine, layer A, beside `model_check`.
//! It projects a global protocol onto one role (FR-570; PA-9 to PA-12),
//! reading the checked protocol through `fsl_package::protocol_view` alone
//! (PA-3), and decides realizability over the arena of the one `fsl-eval`
//! protocol transition system (FR-571; PA-16 to PA-19). It builds no
//! transition system of its own (PA-22). The engine is served through its
//! provider manifest ([`manifest`]) and its `analyze` item adapters, which
//! settle each result by the FR-573 map (PA-4, PA-20).

#![expect(
    clippy::result_large_err,
    reason = "RecordingRefusal and the types holding it stay inline: they report try_reserve failures and a poisoned owner, where boxing would allocate (FR-895-AC-57)"
)]

pub mod conformance;
pub(crate) mod finite_replay;
mod item;
pub mod manifest;
mod obligation_order;
mod profile;
mod project;
mod realize;
pub mod recording;
mod recording_input;
pub(crate) mod recording_request;
pub mod recording_workflow_bindings;
mod step_view;
mod subject;

pub(crate) use finite_replay::{
    finite_replay_item, FiniteReplayReport, SuppliedTrace, TraceDefect,
};
pub(crate) use item::settle;
pub use item::ProtocolAnalysisArtifact;
pub use item::{projection_item, realizability_item};
pub(crate) use item::{projection_item_owned, realizability_item_owned};
pub use profile::{unsupported_construct, Profile};
pub use project::{project, ProjectionOutcome, ProjectionRefusal, ProjectionRequest};
#[cfg(feature = "test-support")]
pub use realize::realize_tampered;
pub use realize::{
    realize, replay_counterexample, replay_strategy, RealizabilityOutcome, RealizabilityRefusal,
    RealizabilityRequest, ANALYZER,
};
pub use step_view::protocol_step_view;
pub use subject::{
    protocol_subject, protocol_subject_from_input, SubjectBindings, SubjectPackage, SubjectRefusal,
};

/// Original finite-replay claim data retained when request admission refuses sharing.
pub use finite_replay::ClaimReport;
