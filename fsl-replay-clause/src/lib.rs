// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 4: clause execution over compiled units.

pub mod canonical_atom;
pub mod clause_evaluation;
pub mod spine;
mod wire_replay;

pub use wire_replay::{derive_state_clause_witness, replay_frame, replay_state_clause};
