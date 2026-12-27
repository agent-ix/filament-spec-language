// SPDX-License-Identifier: AGPL-3.0-or-later
//! The resolved member order retained for a supervised prove admission.

use std::{cell::Ref, mem::size_of};

use filament_exact::{length_amount, Needed, Origin, PhysicalStop, Role, StorageLease};
use fsl_package_base::obligation_identity::ModelIdentity;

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
    /// The admitted domain model that owns the claim, when it has one.
    pub owning_model: Option<ModelIdentity>,
    /// The checked dependency package whose graph owns a component claim.
    pub component_package: Option<String>,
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

    pub(super) fn retain_prove_inventory<'a>(
        &self,
        items: &'a [ResolvedItem],
        exec: &EvalContext<'_>,
        owning_model: impl Fn(&'a OccurrenceKey) -> Option<&'a str>,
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
                    .and_then(|bytes| match member_claim(item, &owning_model) {
                        Some(claim) => bytes
                            .checked_add(claim.item.claim.origin().role().as_str().len())?
                            .checked_add(claim.model.map_or(0, str::len))?
                            .checked_add(claim.component.map_or(0, str::len)),
                        None => Some(bytes),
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
            let (occurrence, kind, owning_model, component_package) =
                if let Some(claim) = member_claim(item, &owning_model) {
                    if claim.item.request_index != request_index {
                        return Err(AnalyzeDocumentError::Fault);
                    }
                    let origin = claim.item.claim.origin();
                    let occurrence = OccurrenceKey::new(
                        claim.item.claim.node().clone(),
                        Origin::new(Role::new(copy(origin.role().as_str())?), origin.ordinal()),
                    );
                    (
                        Some(occurrence),
                        Some(claim.item.kind),
                        claim.model.map(copy).transpose()?.map(ModelIdentity::new),
                        claim.component.map(copy).transpose()?,
                    )
                } else {
                    (None, None, None, None)
                };
            members.push(ProveMember {
                request_index,
                claim_name: open.claim_name.as_deref().map(copy).transpose()?,
                occurrence,
                owning_model,
                component_package,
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

struct MemberClaim<'a> {
    item: &'a super::ClaimItem,
    model: Option<&'a str>,
    component: Option<&'a str>,
}

fn member_claim<'a>(
    item: &'a ResolvedItem,
    owning_model: &impl Fn(&'a OccurrenceKey) -> Option<&'a str>,
) -> Option<MemberClaim<'a>> {
    let (claim, owner) = match item {
        ResolvedItem::Claim(claim) | ResolvedItem::SettledClaim { claim, .. } => {
            (claim.as_ref(), None)
        }
        ResolvedItem::Composition(composition) => (&composition.claim, composition.owner.as_ref()),
        _ => return None,
    };
    Some(MemberClaim {
        item: &claim.item,
        model: owner.map_or_else(
            || owning_model(&claim.item.claim),
            |owner| owner.owning_model.as_deref(),
        ),
        component: owner.map(|owner| owner.identity.as_str()),
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::{StopCause, StopRecord};
    use fsl_replay::{IncompleteCause, Operation, TerminalValue};
    use ix_trace_rs::trace;

    use crate::analyze::document::{
        settle_open_items_with_stop, unknown_claim, OpenItem, RegistryEntry, Unprocessed,
    };
    use crate::analyze::{AnalyzeLimits, BackendTool, DeadlineSupply};

    use super::*;

    #[test]
    #[trace("FR-276-AC-1", "FSpec-FR-833-AC-20")]
    fn typed_open_stop_keeps_only_origin_aligned_pre_engine_records() {
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let stop = StopRecord::search_limit("model_check.max_transitions", 12, 13);
        assert_eq!(stop.cause, StopCause::SearchLimit);

        for aligns in [true, false] {
            let ledger = SettledLedger::default();
            let first = RequestIndex::new(0);
            let second = RequestIndex::new(1);
            unknown_claim(first, "OriginalMissing").keep(&ledger);
            let items = vec![
                OpenItem {
                    request_index: first,
                    claim_name: Some(if aligns { "OriginalMissing" } else { "Other" }.to_owned()),
                    scoped: false,
                },
                OpenItem {
                    request_index: second,
                    claim_name: Some("Open".to_owned()),
                    scoped: false,
                },
            ];
            let selections = if aligns {
                *ledger.open.borrow_mut() = Some(items);
                Vec::new()
            } else {
                items
            };
            let registry = ["z", "a"].into_iter().map(|backend| RegistryEntry {
                backend: fsl_foundation::BackendId::new(backend),
                tool: BackendTool::new(backend, "fixture").unwrap(),
            });
            let run = settle_open_items_with_stop(
                selections,
                stop.clone(),
                registry,
                &limits,
                Operation::Prove,
                &ledger,
                &exec,
            )
            .expect("the live ledger and supplied writer owner settle open items");
            let bytes = fsl_foundation::canonical_json::encode(&run.document).unwrap();
            let read = run.read_outcome(&bytes).expect("strict native outcome");
            assert_eq!(read.items().len(), 2);
            assert_eq!(read.items()[0]["request_index"], 0);
            assert_eq!(read.items()[1]["request_index"], 1);
            assert_eq!(run.document["registry"][0]["backend"], "a");
            assert_eq!(run.document["registry"][1]["backend"], "z");
            assert_eq!(run.records[0].settled_by_disposition(), aligns);
            for record in &run.records[usize::from(aligns)..] {
                assert!(matches!(
                    record.value().native_value(),
                    TerminalValue::Incomplete(IncompleteCause::Stopped { stop: actual })
                        if actual.as_ref() == &stop
                ));
            }
        }
    }
}
