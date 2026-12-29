// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked objective shared by the bounded commit comparisons.

use super::{fixture, Family, Variant};
use crate::world::Model;

/// The split-action two-phase commit model with its coordinator-commit goal.
pub fn commit_possible(size: usize) -> Model {
    let mut model = fixture(Family::TwoPhaseCommit, size, Variant::Split);
    let operation_clauses = model
        .body
        .strip_suffix("possible Reachable using v over (system: M::System) { true }\n")
        .expect("field fixture ends with its authored graph objective");
    model.body = format!(
        "{operation_clauses}possible CommitReachable using v over (system: M::System) {{ system.coordinator = 2 }}\n"
    );
    model
}
