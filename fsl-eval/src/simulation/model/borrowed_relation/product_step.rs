// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-authenticated C1 and transition data for one checked product step.

use super::super::packed::PackedModelState;
use super::super::ModelSimState;
use crate::simulation::runtime_contract::StepRef;
use crate::simulation::Permutation;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval_kernel::model_rows::ModelRowError;
use fsl_eval_kernel::row_view::RowRef;

/// The exact transition payload and canonical C1 row bound to one producer-
/// issued step. Values can only be created by the owning borrowed relation
/// after it authenticates the step and verifies the canonical row.
pub struct BoundProductStep<'a> {
    step: StepRef<'a>,
    c1: PackedModelState,
    canonical_state: ModelSimState,
    permutation: Permutation,
    transition: ModelTransition,
    result: Option<String>,
}

impl<'a> BoundProductStep<'a> {
    pub(super) fn new(
        step: StepRef<'a>,
        c1: PackedModelState,
        canonical_state: ModelSimState,
        permutation: Permutation,
        transition: ModelTransition,
        result: Option<String>,
    ) -> Self {
        Self {
            step,
            c1,
            canonical_state,
            permutation,
            transition,
            result,
        }
    }

    /// The original producer-issued step, including its checked occurrence.
    pub fn step(&self) -> StepRef<'_> {
        self.step
    }

    /// The producer-packed canonical C1 row for this exact step.
    pub fn with_c1_row<R>(&self, visit: impl FnOnce(RowRef<'_>) -> R) -> Result<R, ModelRowError> {
        self.c1.with_row_view(visit)
    }

    /// Take ownership of the exact producer-packed C1 row after the consumer
    /// has staged any observation-dependent payloads from this capability.
    pub fn into_c1(self) -> PackedModelState {
        self.c1
    }

    /// The verified canonical state payload paired with this exact step.
    pub fn canonical_state(&self) -> &ModelSimState {
        &self.canonical_state
    }

    /// The symmetry permutation selected for this exact producer step.
    pub fn permutation(&self) -> &Permutation {
        &self.permutation
    }

    /// The exact relation transition paired with the sealed step.
    pub fn transition(&self) -> &ModelTransition {
        &self.transition
    }

    /// The exact canonical result payload, when this transition has a value.
    pub fn result(&self) -> Option<&str> {
        self.result.as_deref()
    }
}
