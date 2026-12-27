// SPDX-License-Identifier: AGPL-3.0-or-later
//! The resolved member order retained for a supervised prove admission.

use std::{cell::Ref, mem::size_of};

use filament_exact::{length_amount, Needed, Origin, PhysicalStop, Role, StorageLease};

use super::{
    stopped, AnalyzeDocumentError, Capability, EvalContext, OccurrenceKey, RequestIndex,
    ResolvedItem, SettledLedger, Stop,
};

/// One resolved member of a prove request, including members without a
/// checked occurrence or negotiated provider.
pub struct ProveMember {
    /// The request member's canonical ordinal.
    pub request_index: RequestIndex,
    /// The checked name, or the original requested name if no claim resolved.
    pub claim_name: Option<String>,
    /// The original checked occurrence, when one resolved.
    pub occurrence: Option<OccurrenceKey>,
    /// The resolved capability of a checked claim.
    pub kind: Option<Capability>,
}

pub(super) struct ProveInventory {
    members: Vec<ProveMember>,
    _storage: StorageLease,
}

impl SettledLedger {
    /// Retain the complete typed prove inventory under the route's existing
    /// storage owner. Ordinary analyze and prove calls use the default ledger.
    pub fn observing_prove() -> Self {
        Self {
            observe_prove: true,
            ..Self::default()
        }
    }

    /// Borrow the complete resolved inventory after successful resolution.
    pub fn prove_members(&self) -> Option<Ref<'_, [ProveMember]>> {
        Ref::filter_map(self.prove_inventory.borrow(), |inventory| {
            inventory
                .as_ref()
                .map(|inventory| inventory.members.as_slice())
        })
        .ok()
    }

    pub(super) fn retain_prove_inventory(
        &self,
        items: &[ResolvedItem],
        exec: &EvalContext<'_>,
    ) -> Result<(), AnalyzeDocumentError> {
        if !self.observe_prove {
            return Ok(());
        }
        let open = self.open.borrow();
        let Some(open) = open.as_deref() else {
            return Ok(());
        };
        if open.len() != items.len() {
            return Err(AnalyzeDocumentError::Fault);
        }
        let capacity = || {
            stopped(
                exec,
                Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                }),
            )
        };
        let row_bytes = items
            .len()
            .checked_mul(size_of::<ProveMember>())
            .ok_or_else(capacity)?;
        let bytes = items
            .iter()
            .zip(open)
            .try_fold(row_bytes, |bytes, (item, open)| {
                exec.poll().map_err(super::stopped_record)?;
                bytes
                    .checked_add(open.claim_name.as_ref().map_or(0, String::len))
                    .and_then(|bytes| {
                        bytes.checked_add(
                            member_claim(item)
                                .map_or(0, |claim| claim.claim.origin().role().as_str().len()),
                        )
                    })
                    .ok_or_else(capacity)
            })?;
        let storage = exec
            .builder()
            .reserve(length_amount(bytes))
            .map_err(|stop| stopped(exec, stop))?;
        let allocation = |requested_bytes| {
            stopped(
                exec,
                Stop::Physical(PhysicalStop::Allocation { requested_bytes }),
            )
        };
        let copy = |spelling: &str| {
            let mut copied = String::new();
            copied
                .try_reserve_exact(spelling.len())
                .map_err(|_| allocation(spelling.len()))?;
            copied.push_str(spelling);
            Ok::<_, AnalyzeDocumentError>(copied)
        };
        let mut members = Vec::new();
        members
            .try_reserve_exact(items.len())
            .map_err(|_| allocation(row_bytes))?;
        for (item, open) in items.iter().zip(open) {
            exec.poll().map_err(super::stopped_record)?;
            let request_index = open.request_index;
            let (occurrence, kind) = if let Some(claim) = member_claim(item) {
                if claim.request_index != request_index {
                    return Err(AnalyzeDocumentError::Fault);
                }
                let origin = claim.claim.origin();
                let occurrence = OccurrenceKey::new(
                    claim.claim.node().clone(),
                    Origin::new(Role::new(copy(origin.role().as_str())?), origin.ordinal()),
                );
                (Some(occurrence), Some(claim.kind))
            } else {
                (None, None)
            };
            members.push(ProveMember {
                request_index,
                claim_name: open.claim_name.as_deref().map(copy).transpose()?,
                occurrence,
                kind,
            });
        }
        *self.prove_inventory.borrow_mut() = Some(ProveInventory {
            members,
            _storage: storage,
        });
        Ok(())
    }
}

fn member_claim(item: &ResolvedItem) -> Option<&super::ClaimItem> {
    let claim = match item {
        ResolvedItem::Claim(claim) | ResolvedItem::SettledClaim { claim, .. } => claim.as_ref(),
        ResolvedItem::Composition(composition) => &composition.claim,
        _ => return None,
    };
    Some(&claim.item)
}
