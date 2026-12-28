// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked result type evidence for source operations.

use super::SourceCheckedGraph;

impl SourceCheckedGraph {
    /// FR-451: the checked type node of a non-unit source operation result.
    pub fn source_result_node(
        &self,
        object: &filament_exact::NodeKey,
        operation: &str,
    ) -> Option<&filament_exact::NodeKey> {
        self.source_result_nodes
            .get(&(object.clone(), operation.to_owned()))
    }

    /// The authored clock result of an operation under its original source owner.
    pub fn source_operation_clock_result(
        &self,
        operation: &filament_checked::key::DeclarationKey,
    ) -> Option<&crate::model::spelling::SourceClockEntry> {
        self.source_clock_results.get(operation)
    }
}
