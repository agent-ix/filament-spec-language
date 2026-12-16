// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-facing observational realizability execution and replay.
#[cfg(feature = "test-support")]
pub use fsl_replay_engine::protocol_analysis::realize::realize_tampered;
pub use fsl_replay_engine::protocol_analysis::realize::{
    realize, realize_accounted, replay_counterexample, replay_strategy, RealizabilityOperations,
    RealizabilityOutcome, RealizabilityRefusal, RealizabilityRequest, ANALYZER,
};
