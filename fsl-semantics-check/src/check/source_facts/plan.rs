// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of one checked plan value (FR-400, FSpec FR-800).
//!
//! The provider's `CheckedPlan` is the source-free declaration shape of a
//! plan. What it does not carry is kept here, beside the original plan
//! synthesis declaration: the
//! probability node, the hybrid flag, the operation enum binding, the model
//! time source, the random parameters of each operation (by the operation's
//! index in `PlanShape::operations`) and the scope that declares the plan
//! types.

use filament_checked::model::timed::CheckedTimeSourceRef;
use filament_exact::NodeKey;
use ix_trace_rs::implements;

use crate::check::check::EnumBinding;
use crate::check::Scope;

/// The FSL-only facts of one checked plan value.
#[derive(Clone, Debug)]
pub struct PlanFacts {
    pub(crate) probability: Option<NodeKey>,
    pub(crate) hybrid: bool,
    pub(crate) operation_enum: EnumBinding,
    pub(crate) time_source: Option<CheckedTimeSourceRef>,
    /// Original source-table ordinal, consumed after operation-anchor lowering.
    pub(crate) pending_time_source: Option<usize>,
    pub(crate) random_parameters: Vec<Vec<usize>>,
    pub(crate) scope: Scope,
}

impl PlanFacts {
    /// The node of the plan's `probability` field, when an operation has a
    /// random parameter.
    pub fn probability(&self) -> Option<&NodeKey> {
        self.probability.as_ref()
    }

    /// Whether the plan grammar is a hybrid declaration (FSpec FR-819).
    pub fn hybrid(&self) -> bool {
        self.hybrid
    }

    /// The enum of the plan's operations (the modes of a hybrid plan).
    pub fn operation_enum(&self) -> &EnumBinding {
        &self.operation_enum
    }

    /// The source-free time source of the plan's grammar, without source spans.
    #[implements("FR-400-AC-74")]
    pub fn time_source(&self) -> Option<&CheckedTimeSourceRef> {
        self.time_source.as_ref()
    }

    /// Original operation-indexed random parameter bindings, in plan order.
    pub fn all_random_parameters(&self) -> &[Vec<usize>] {
        &self.random_parameters
    }

    /// The positions of the random parameters of the operation at `index`
    /// of `PlanShape::operations`.
    pub fn random_parameters(&self, index: usize) -> &[usize] {
        self.random_parameters.get(index).map_or(&[], Vec::as_slice)
    }

    /// The scope with the plan's declared types.
    pub fn scope(&self) -> &Scope {
        &self.scope
    }
}
