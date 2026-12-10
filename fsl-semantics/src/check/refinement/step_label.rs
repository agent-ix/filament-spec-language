// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-214 "Outputs": the observation of a refinement's step row.
//!
//! `observation` reads a row's target and nothing else, so a protocol on the
//! abstract side (ADR-027 PR-2) reads the same row the model case does. The
//! observation is computed on demand and stored nowhere.

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::{CheckedStepRow, CheckedStepTarget};

/// The abstract step a label names (FR-214 "Behavior": the label carries its
/// node or its operation).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LabelStep {
    /// An abstract operation.
    Operation(DeclarationKey),
    /// A node of the abstract protocol clause (FR-147).
    Node {
        /// The abstract protocol clause.
        protocol: String,
        /// The abstract node.
        node: String,
    },
}

/// The abstract step a visible row maps its concrete step to (ADR-027 PR-2's
/// observation label): the abstract operation or protocol node and the
/// binder record the row's arguments give.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepLabel {
    /// The abstract step: an operation or a protocol node.
    pub step: LabelStep,
    /// The positions of the arguments the row leaves open with `_`, in
    /// ascending order.
    pub open_arguments: Vec<usize>,
    /// Whether the row binds the abstract result to the concrete one.
    pub binds_result: bool,
}

/// What a concrete step is to the abstract side (ADR-027 PR-2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RowObservation {
    /// A row to an abstract operation or node: the step passes when an abstract step
    /// with this label is enabled.
    Visible {
        /// The abstract step's label.
        label: StepLabel,
    },
    /// A `stutter` row: the mapped visible fields do not change.
    Internal,
    /// An `any` row: either of the two.
    Either,
}

/// The observation of `row`, from its target.
pub fn observation(row: &CheckedStepRow) -> RowObservation {
    match row.target() {
        CheckedStepTarget::Abstract {
            operation,
            arguments,
            binds_result,
            ..
        } => RowObservation::Visible {
            label: StepLabel {
                step: LabelStep::Operation(operation.clone()),
                open_arguments: open_positions(arguments),
                binds_result: *binds_result,
            },
        },
        CheckedStepTarget::Node {
            protocol,
            node,
            arguments,
        } => RowObservation::Visible {
            label: StepLabel {
                step: LabelStep::Node {
                    protocol: protocol.clone(),
                    node: node.clone(),
                },
                open_arguments: open_positions(arguments),
                binds_result: false,
            },
        },
        CheckedStepTarget::Stutter => RowObservation::Internal,
        CheckedStepTarget::Any => RowObservation::Either,
    }
}

/// The positions of the arguments a row leaves open with `_`.
fn open_positions<T>(arguments: &[Option<T>]) -> Vec<usize> {
    arguments
        .iter()
        .enumerate()
        .filter_map(|(position, argument)| argument.is_none().then_some(position))
        .collect()
}
