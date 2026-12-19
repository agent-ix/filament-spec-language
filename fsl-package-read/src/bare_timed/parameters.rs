// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticated Clock parameter identities for the shared provider range rule.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::observation::Observation;
use filament_checked::model::operation::{ClauseOperation, OperationTable};
use filament_contract_model::{
    CheckedLiteralValue, CheckedNodeId, CheckedNodeKind, ExpressionForm,
};
use fsl_semantics::check::package_clause_operation;
use fsl_semantics::model::state::StateModel;
use fsl_semantics::source::TimedModelDraft;
use ix_trace_rs::implements;

use super::BareTimedModelFailure;
use crate::bare_term::BareStateClauseDeclaration;
use crate::{BarePackage, BareSelectionFailure, CheckedResetTarget, TimedModelNodes};

impl BarePackage<'_> {
    #[implements("FR-230-AC-54", "FR-940-AC-6")]
    pub(super) fn timed_condition_is_true(
        &self,
        condition: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, BareSelectionFailure> {
        let mut at = condition;
        let mut visited = BTreeSet::new();
        while visited.insert(at) {
            let node = self
                .package()
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| &node.node_id == at)
                .ok_or_else(|| crate::bare_term::fault("timed-condition-node-is-admitted"))?;
            if let Some(literal) = node
                .body
                .literal_read(bounds, storage)
                .map_err(BareSelectionFailure::stopped("timed-condition-literal"))?
            {
                return Ok(matches!(literal.value, CheckedLiteralValue::Boolean(true)));
            }
            if self.package().node_kind(at)
                != Some(CheckedNodeKind::Expression(ExpressionForm::Reference))
            {
                return Ok(false);
            }
            let targets = node.body.reference_targets();
            let [target] = targets.as_slice() else {
                return Ok(false);
            };
            at = *target;
        }
        Ok(false)
    }
    #[implements("FR-230-AC-13", "FR-230-AC-54", "FR-940-AC-6")]
    pub(super) fn timed_clock_parameter(
        &self,
        anchor: &CheckedNodeId,
        name: &str,
        state: &StateModel,
        operations: &OperationTable,
        model: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<usize, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(anchor.clone());
        let frame = self
            .protocol_operation(anchor, bounds, storage)
            .map_err(|failure| BareTimedModelFailure::Selection(Box::new(failure)))?;
        let key = state.type_key(frame.declaring.clone()).ok_or_else(bad)?;
        if state.model_name_declaring(key).as_deref() != Some(model) {
            return Err(bad());
        }
        let declaration = operations
            .declared_by(frame.declaring)
            .iter()
            .find(|declaration| declaration.name() == frame.operation)
            .ok_or_else(bad)?;
        declaration
            .clock_parameters()
            .iter()
            .find(|(_, actual)| actual == name)
            .map(|(position, _)| *position)
            .ok_or_else(bad)
    }

    #[implements("FR-230-AC-13", "FR-230-AC-16", "FR-940-AC-6")]
    pub(super) fn timed_parameter_ranges(
        &self,
        root: &TimedModelNodes,
        model: &TimedModelDraft,
        state: &StateModel,
        operations: &OperationTable,
        clauses: &[BareStateClauseDeclaration],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<(ClauseOperation, BTreeSet<usize>)>, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let mut reset_positions: BTreeMap<(filament_exact::EffectiveId, String), BTreeSet<usize>> =
            BTreeMap::new();
        for reset in &root.resets {
            let CheckedResetTarget::Parameter { parameter } = &reset.target else {
                continue;
            };
            let frame = self
                .protocol_operation(&reset.operation, bounds, storage)
                .map_err(|failure| BareTimedModelFailure::Selection(Box::new(failure)))?;
            let position = self.timed_clock_parameter(
                &reset.operation,
                parameter,
                state,
                operations,
                model.model(),
                bounds,
                storage,
            )?;
            reset_positions
                .entry((frame.declaring, frame.operation))
                .or_default()
                .insert(position);
        }
        let mut seen = BTreeSet::new();
        let mut ranges = Vec::new();
        for clause in clauses {
            if clause.observation == Observation::Current {
                continue;
            }
            let Some(operation) = clause.operation.as_ref() else {
                continue;
            };
            let Some(owner) = state.type_key(clause.context.clone()) else {
                continue;
            };
            if state.model_name_declaring(owner).as_deref() != Some(model.model()) {
                continue;
            }
            let declaration = operations
                .declared_by(operation.declaring.clone())
                .iter()
                .find(|declaration| declaration.name() == operation.operation)
                .ok_or_else(bad)?;
            if declaration.clock_parameters().is_empty() {
                continue;
            }
            let key = (operation.declaring.clone(), operation.operation.clone());
            if !seen.insert(key.clone()) {
                continue;
            }
            ranges.push((
                package_clause_operation(
                    operation.declaring.clone(),
                    declaration
                        .checked_copy(bounds, storage)
                        .map_err(BareTimedModelFailure::Stopped)?,
                ),
                reset_positions.remove(&key).unwrap_or_default(),
            ));
        }
        if !reset_positions.is_empty() {
            return Err(bad());
        }
        Ok(ranges)
    }
}
