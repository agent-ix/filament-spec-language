// SPDX-License-Identifier: AGPL-3.0-or-later
//! A shared dispatch application belongs to its consuming visit. A source
//! region alone cannot distinguish two calls inside the same declaration.

use super::*;
use crate::bare_slot::{SlotAdmission, SlotFailure};
use crate::protocol_selection::SlotSelectionFailure;
use filament_contract_model::CheckedUseLocationSlot;
use filament_semantic_value::provenance::OccurrenceKey;

#[implements("FR-226-AC-13")]
fn same(
    admission: &SlotAdmission<'_>,
    left: &CheckedNodeId,
    right: &CheckedNodeId,
) -> Result<bool, SlotFailure> {
    Ok(match admission.provision() {
        Some(caller) => caller.compare_ids(left, right)?.is_eq(),
        None => left == right,
    })
}

impl ReaderProtocolProjection {
    #[implements("FR-390-AC-41", "FR-940-AC-86", "FR-226-AC-13")]
    pub(crate) fn bind_state_dispatch(
        &mut self,
        package: &CheckedPackageV2,
        declaration: &CheckedNodeId,
        key: &NodeKey,
        name: &str,
        admission: &SlotAdmission<'_>,
    ) -> Result<(), SlotFailure> {
        if self.dispatch.is_empty() {
            return Ok(());
        }
        let malformed = || match admission.key_copy(key) {
            Ok(key) => SlotSelectionFailure::MalformedNode(key).into(),
            Err(error) => error,
        };
        let mut ordinal = None;
        for claim in package.claim_names().unwrap_or_default() {
            admission.work(1)?;
            if !same(admission, &claim.declaration, declaration)? {
                continue;
            }
            admission.work(name.len())?;
            admission.work(claim.qualified_name.len())?;
            let mut path = claim
                .qualified_name
                .iter()
                .map(|part| -> &str { part.as_ref() });
            let matches = if name.contains("::") {
                path.eq(name.split("::"))
            } else {
                path.next_back() == Some(name)
            };
            if matches && ordinal.replace(claim.occurrence.ordinal).is_some() {
                return Err(malformed());
            }
        }
        let ordinal = ordinal.ok_or_else(malformed)?;
        let locations = package
            .checked_term_data()
            .and_then(|data| data.use_locations.as_deref())
            .ok_or_else(malformed)?;
        let mut rows = locations.iter();
        let mut pending = Vec::new();
        admission.push(&mut pending, self.root)?;
        let mut visit = 0_u64;
        while let Some(position) = pending.pop() {
            let node = self.nodes.get_mut(position).ok_or_else(malformed)?;
            for (part, application) in [&node.absorbed, &node.use_absorbed, &node.term]
                .into_iter()
                .enumerate()
            {
                let Some(application) = application else {
                    continue;
                };
                let row = loop {
                    admission.work(1)?;
                    let row = rows.next().ok_or_else(malformed)?;
                    if row.root.slot == CheckedUseLocationSlot::StateCondition
                        && row.root.occurrence == ordinal
                        && same(admission, &row.root.declaration, declaration)?
                    {
                        break row;
                    }
                };
                if row.visit != visit || !same(admission, &row.application, application)? {
                    return Err(malformed());
                }
                visit = visit.checked_add(1).ok_or_else(malformed)?;
                if part == 2 && matches!(node.kind, NodeKind::Dispatch { .. }) {
                    let key = admission.key_copy(node.key.as_ref().ok_or_else(malformed)?)?;
                    let (bounds, storage) = admission.exact();
                    let origin = crate::exact::origin(
                        row.occurrence.role.as_wire(),
                        row.occurrence.ordinal,
                        bounds,
                        storage,
                    )
                    .map_err(admission.stopped("dispatch-visit-origin"))?;
                    node.occurrence = Some(OccurrenceKey::new(key, origin));
                }
            }
            for &child in node.children.iter().rev() {
                admission.push(&mut pending, child)?;
            }
        }
        Ok(())
    }
}
