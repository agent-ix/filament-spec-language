// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural owner and fixed-slot paths of admitted clock places.

use super::*;
use filament_checked::model::timed::ClockPlaceStep;
use filament_contract_model::{ApplicationOperator, CheckedOperationMember, CheckedTerm};

impl BarePackage<'_> {
    #[implements("FR-940-AC-6", "FR-230-AC-54")]
    pub(super) fn timed_owner_path(
        &self,
        owner: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Vec<ClockPlaceStep>>, BareSelectionFailure> {
        let mut next = owner.clone();
        let mut path = Vec::new();
        let mut seen = BTreeSet::new();
        while seen.insert(next.clone()) {
            let Some(key) = self
                .node_key(&next, bounds, storage)
                .map_err(BareSelectionFailure::stopped("timed-owner-path-node"))?
            else {
                return Ok(None);
            };
            let Some(node) = self.node_by_key(&key, bounds, storage)? else {
                return Ok(None);
            };
            if self.package().node_kind(&next) == Some(CheckedNodeKind::Value(ValueForm::Parameter))
            {
                if group_member(&node.body, "name")
                    .and_then(text)
                    .is_some_and(is_self_name)
                {
                    path.reverse();
                    return Ok(Some(path));
                }
                return Ok(None);
            }
            let CheckedTerm::Application {
                operator,
                operation,
                arguments,
                ..
            } = &node.body
            else {
                return Ok(None);
            };
            match operator {
                ApplicationOperator::Deref => {}
                ApplicationOperator::Query => {
                    let Ok(read) = operation.read() else {
                        return Ok(None);
                    };
                    let Some(CheckedOperationMember::Field { name, .. }) = read.member else {
                        return Ok(None);
                    };
                    path.push(ClockPlaceStep::Field(name.to_string()));
                }
                _ => return Ok(None),
            }
            let Some(CheckedTerm::Reference { target }) = arguments.first() else {
                return Ok(None);
            };
            next = target.clone();
        }
        Ok(None)
    }

    #[implements("FR-940-AC-6", "FR-230-AC-21")]
    pub(super) fn timed_slot_values(
        &self,
        slots: &[CheckedNodeId],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Vec<u64>>, BareSelectionFailure> {
        let mut values = Vec::with_capacity(slots.len());
        for slot in slots {
            let Some(key) = self
                .node_key(slot, bounds, storage)
                .map_err(BareSelectionFailure::stopped("timed-slot-value-node"))?
            else {
                return Ok(None);
            };
            let Some(node) = self.node_by_key(&key, bounds, storage)? else {
                return Ok(None);
            };
            let Some(index) = crate::protocol_view::integer(&node.body) else {
                return Ok(None);
            };
            values.push(index);
        }
        Ok(Some(values))
    }
}
