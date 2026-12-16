// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dense projection on the same admitted source-fault authority.

use super::{copy_id, UnavailableSourceModels};
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::source_model_read::SourceModelInputReadError;
use crate::{BareTimedModelFailure, TimedModelNodes, UrgencyNode};
use filament_checked::model::operation::OperationTable;
use filament_contract_model::CheckedNodeId;
use fsl_package_base::wire_id::WireGraph;
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;
use std::collections::BTreeSet;

#[cfg(test)]
mod tests;

impl UnavailableSourceModels<'_> {
    /// Validate and retain the complete original timed projection once.
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub fn prepare_timed_models(
        &mut self,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<(), crate::TimedModelReadFailure> {
        self.timed_nodes =
            TimedModelNodes::from_admitted_funded(self.package.package(), preparation)?;
        Ok(())
    }

    /// The complete shape-validated cache, including unavailable source roots.
    #[implements("FR-940-AC-77")]
    pub fn timed_model_nodes(&self) -> &[TimedModelNodes] {
        &self.timed_nodes
    }

    /// Project dense tables while retaining only this package's original source faults.
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub fn direct_dense_tables(
        &self,
        state: &StateModel,
        operations: &OperationTable,
        keys: &WireGraph,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<crate::bare_timed::DenseTimedTables, BareTimedModelFailure> {
        self.package.direct_dense_tables_for_owner(
            state,
            operations,
            &self.timed_nodes,
            keys,
            preparation,
            Some(self),
        )
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn consume_if_unavailable(
        &self,
        root: &TimedModelNodes,
        keys: &WireGraph,
        consumed: &mut BTreeSet<CheckedNodeId>,
        preparation: &mut InputPreparation<'_>,
        shared_source_occurrence_checked: bool,
    ) -> Result<bool, BareTimedModelFailure> {
        if !self
            .timed_root_unavailable(root, keys, preparation)
            .map_err(|original| BareTimedModelFailure::SourceInput(Box::new(original)))?
        {
            return Ok(false);
        }
        self.consume_timed_root(
            root,
            consumed,
            preparation,
            shared_source_occurrence_checked,
        )?;
        Ok(true)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn timed_root_unavailable(
        &self,
        root: &TimedModelNodes,
        keys: &WireGraph,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, SourceModelInputReadError> {
        preparation.work(1).map_err(InputPreparationFailure::from)?;
        let Some(supply) = self.package.supply() else {
            return Ok(false);
        };
        for row in supply.identities.source_objects() {
            preparation.work(1).map_err(InputPreparationFailure::from)?;
            if !fsl_package_base::wire_id::compare_node_ids_native(
                &row.structural_node,
                &root.model,
                preparation,
            )
            .map_err(InputPreparationFailure::from)?
            .is_eq()
            {
                continue;
            }
            let key = keys
                .try_key_native(&root.model, preparation)
                .map_err(InputPreparationFailure::from)?;
            return self.contains_funded(&key, preparation);
        }
        Ok(false)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(crate) fn consume_timed_root(
        &self,
        root: &TimedModelNodes,
        consumed: &mut BTreeSet<CheckedNodeId>,
        preparation: &mut InputPreparation<'_>,
        shared_source_occurrence_checked: bool,
    ) -> Result<(), BareTimedModelFailure> {
        let members = std::iter::once(&root.metadata.node_id)
            .chain(std::iter::once(&root.source.metadata.node_id))
            .chain(root.clock_places.iter().map(|row| &row.metadata.node_id))
            .chain(root.resets.iter().map(|row| &row.metadata.node_id))
            .chain(root.guards.iter().map(|row| &row.metadata.node_id))
            .chain(root.invariants.iter().map(|row| &row.metadata.node_id))
            .chain(root.constraints.iter().map(|row| &row.metadata.node_id))
            .chain(root.urgencies.iter().map(|row| match row {
                UrgencyNode::When { metadata, .. } | UrgencyNode::Operation { metadata, .. } => {
                    &metadata.node_id
                }
            }));
        for node in members {
            preparation
                .work(1)
                .map_err(BareTimedModelFailure::Stopped)?;
            let original = copy_id(preparation, 0, node)
                .map_err(|original| BareTimedModelFailure::SourceInput(Box::new(original)))?;
            preparation
                .storage(1, std::mem::size_of::<CheckedNodeId>() as u128)
                .map_err(BareTimedModelFailure::Stopped)?;
            for previous in consumed.iter() {
                for _ in 0..2 {
                    fsl_package_base::wire_id::compare_node_ids_native(previous, node, preparation)
                        .map_err(|original| {
                            BareTimedModelFailure::SourceInput(Box::new(
                                InputPreparationFailure::from(original).into(),
                            ))
                        })?;
                }
            }
            let shared_source =
                shared_source_occurrence_checked && node == &root.source.metadata.node_id;
            if !consumed.insert(original) && !shared_source {
                return Err(BareTimedModelFailure::Unread(node.clone()));
            }
        }
        Ok(())
    }
}
