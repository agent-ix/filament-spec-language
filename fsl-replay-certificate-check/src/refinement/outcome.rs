// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 Outputs (ADR-020 RE-1, RE-4, RE-5): what a refinement's safety
//! phase returns, which FR-144's settlement map settles.
//!
//! The safety half is not a [`crate::ModelCheckOutcome`]: that outcome's
//! `Holds` carries a closure certificate of a temporal clause's product, and
//! a refinement's product has a simulation certificate (FR-149) instead,
//! which [`SafetyOutcome::Holds`] carries.


use fsl_replay_base::refinement::outcome::vocabulary;
pub use vocabulary::{LivenessHalf, RefinementOutcome, SafetyOutcome, SafetyUndecided};
