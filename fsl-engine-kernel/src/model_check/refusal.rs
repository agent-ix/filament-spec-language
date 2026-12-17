// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side invariant fault construction.

/// Build an internal model-check fault in the shared refusal vocabulary.
pub fn fault(invariant: &'static str) -> fsl_replay_base::model_check::refusal::ModelCheckRefusal {
    fsl_replay_base::model_check::refusal::ModelCheckRefusal::Fault(
        filament_semantic_value::catalog::InternalFault::new("model-check", invariant),
    )
}
