// SPDX-License-Identifier: AGPL-3.0-or-later
//! Family bindings recovered from exact admitted slot references.

use super::*;
use filament_checked::model::timed::{ClockElementBinding, ClockSlotRef};
use fsl_semantics::source::package_clock_element_binding;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

impl BarePackage<'_> {
    #[implements("FR-940-AC-6", "FR-230-AC-56", "FR-230-AC-70")]
    pub(super) fn timed_family_binders(
        &self,
        root: &TimedModelNodes,
        binders: &[CheckedNodeId],
        bounds: &[CheckedNodeId],
        value_bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BTreeMap<CheckedNodeId, ClockElementBinding>, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let selection = |failure| BareTimedModelFailure::Selection(Box::new(failure));
        let mut bindings = BTreeMap::new();
        for binder in binders {
            if self.package().node_kind(binder)
                != Some(CheckedNodeKind::Value(ValueForm::Parameter))
                || self
                    .protocol_parameter_type(binder, value_bounds, storage)
                    .map_err(selection)?
                    != ValueType::Integer
            {
                return Err(bad());
            }
            let key = self
                .node_key(binder, value_bounds, storage)
                .map_err(BareTimedModelFailure::Stopped)?
                .ok_or_else(bad)?;
            let node = self
                .node_by_key(&key, value_bounds, storage)
                .map_err(selection)?
                .ok_or_else(bad)?;
            let name = group_member(&node.body, "name")
                .and_then(text)
                .ok_or_else(bad)?;
            let mut paths = BTreeSet::new();
            for bound in bounds {
                let constraint = root
                    .constraints
                    .iter()
                    .find(|entry| &entry.metadata.node_id == bound)
                    .ok_or_else(bad)?;
                let CheckedConstraintTarget::Place { place, slots, .. } = &constraint.target else {
                    return Err(bad());
                };
                if !slots.contains(binder) {
                    continue;
                }
                let place = root
                    .clock_places
                    .iter()
                    .find(|entry| &entry.metadata.node_id == place && entry.model == root.model)
                    .ok_or_else(bad)?;
                let mut path = Vec::new();
                let mut at = 0;
                for step in &place.path {
                    match step {
                        crate::ClockPathStep::Field(name) => path.push(name.clone()),
                        crate::ClockPathStep::Slot { .. } => {
                            if slots.get(at) == Some(binder) {
                                paths.insert(path.clone());
                            }
                            at += 1;
                            // The source invariant rule selects one collection
                            // reached by fields, as invariant_bound does.
                            if at < slots.len() {
                                return Err(bad());
                            }
                        }
                        crate::ClockPathStep::Tuple(_) | crate::ClockPathStep::Union(_) => {
                            return Err(bad())
                        }
                    }
                }
                if at != slots.len() {
                    return Err(bad());
                }
            }
            let mut paths = paths.into_iter();
            let path = paths.next().ok_or_else(bad)?;
            if paths.next().is_some()
                || bindings
                    .insert(
                        binder.clone(),
                        package_clock_element_binding(name.to_owned(), path, ClockSlotRef::Family),
                    )
                    .is_some()
            {
                return Err(bad());
            }
        }
        Ok(bindings)
    }

    #[implements("FR-940-AC-6", "FR-230-AC-56", "FR-230-AC-70")]
    pub(super) fn timed_bound_slots(
        &self,
        slots: &[CheckedNodeId],
        bindings: &BTreeMap<CheckedNodeId, ClockElementBinding>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(Vec<ClockSlotRef>, Option<ClockElementBinding>), BareSelectionFailure> {
        let mut selected_binding = None;
        let mut projected = Vec::with_capacity(slots.len());
        for slot in slots {
            if let Some(binding) = bindings.get(slot) {
                if selected_binding
                    .as_ref()
                    .is_some_and(|held| held != binding)
                {
                    return Err(fault("timed-bound-has-one-element-binding"));
                }
                selected_binding = Some(binding.clone());
                projected.push(binding.slot());
            } else {
                let values = self
                    .timed_slot_values(std::slice::from_ref(slot), bounds, storage)?
                    .ok_or_else(|| fault("timed-slot-is-held-or-an-owned-binder"))?;
                let [value] = values.as_slice() else {
                    return Err(fault("timed-slot-has-one-selector"));
                };
                projected.push(ClockSlotRef::Held(*value));
            }
        }
        Ok((projected, selected_binding))
    }
}
