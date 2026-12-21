// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared original source-order metadata used by clause preparation.

use ix_trace_rs::implements;

use crate::wire_id::WireGraphPreparationError;
use filament_contract_model::{
    CheckedNodeId, CheckedOccurrenceRole, CheckedPackageV2, CheckedSourceRef,
};
use filament_exact::IntegerDecimalBudget;

struct Admission<'a> {
    caller: Option<&'a mut dyn IntegerDecimalBudget>,
}

impl Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: usize) -> Result<(), WireGraphPreparationError> {
        if let Some(caller) = &mut self.caller {
            caller
                .work(u64::try_from(units).map_err(|_| WireGraphPreparationError::SizeOverflow)?)
                .map_err(|_| WireGraphPreparationError::Denied)?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), WireGraphPreparationError> {
        self.work(1)?;
        if let Some(caller) = &mut self.caller {
            caller
                .reserve(std::mem::size_of::<T>())
                .map_err(|_| WireGraphPreparationError::Denied)?;
            values.try_reserve_exact(1)?;
        }
        values.push(value);
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn nodes_equal(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<bool, WireGraphPreparationError> {
        match &mut self.caller {
            None => Ok(left == right),
            Some(caller) => {
                crate::reader_protocol_projection::compare_node_ids(left, right, *caller)
                    .map(|order| order.is_eq())
            }
        }
    }

    #[implements("FR-226-AC-13")]
    fn texts_equal(&mut self, left: &str, right: &str) -> Result<bool, WireGraphPreparationError> {
        self.work(left.len())?;
        self.work(right.len())?;
        Ok(left == right)
    }

    #[implements("FR-226-AC-13")]
    fn sources_equal(
        &mut self,
        left: &CheckedSourceRef,
        right: &CheckedSourceRef,
    ) -> Result<bool, WireGraphPreparationError> {
        // Admit both original strings before invoking their original equality.
        self.work(left.authority.len())?;
        self.work(right.authority.len())?;
        self.work(left.identity.len())?;
        self.work(right.identity.len())?;
        Ok(left == right)
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn existing_declaration_index(
    package: &CheckedPackageV2,
    node: &CheckedNodeId,
    form: &str,
) -> Option<usize> {
    declaration_index_using(
        &package.resolved_graph().nodes,
        package.source_map(),
        node,
        form,
        &mut Admission { caller: None },
    )
    .expect("the original unmetered source-order walk has no admission error")
}

#[implements("FR-226-AC-13")]
pub(super) fn declaration_index_with(
    package: &CheckedPackageV2,
    node: &CheckedNodeId,
    form: &str,
    budget: &mut dyn IntegerDecimalBudget,
) -> Result<Option<usize>, WireGraphPreparationError> {
    declaration_index_using(
        &package.resolved_graph().nodes,
        package.source_map(),
        node,
        form,
        &mut Admission {
            caller: Some(budget),
        },
    )
}

/// The original claim-row policy, independent of storage choice: only the
/// requested native form's claim rows, the earliest own region, then every
/// earlier region in that same original source. Ties and duplicate rows keep
/// the original source-map iteration behavior. IDs/regions remain borrowed.
#[implements("FR-226-AC-13")]
fn declaration_index_using(
    nodes: &[filament_contract_model::CheckedSemanticNodeV2],
    source_map: &[filament_contract_model::CheckedSourceMapEntry],
    node: &CheckedNodeId,
    form: &str,
    admission: &mut Admission<'_>,
) -> Result<Option<usize>, WireGraphPreparationError> {
    let mut of_form = Vec::new();
    for candidate in nodes {
        admission.work(1)?;
        if admission.texts_equal(&candidate.semantic_form, form)? {
            admission.push(&mut of_form, &candidate.node_id)?;
        }
    }
    let mut claims = Vec::new();
    for entry in source_map {
        admission.work(1)?;
        if entry.role != CheckedOccurrenceRole::Claim {
            continue;
        }
        for candidate in &of_form {
            admission.work(1)?;
            if admission.nodes_equal(candidate, &entry.node_id)? {
                admission.push(&mut claims, entry)?;
                break;
            }
        }
    }
    let mut own: Option<&filament_contract_model::CheckedSourceRegion> = None;
    for entry in &claims {
        admission.work(1)?;
        if !admission.nodes_equal(&entry.node_id, node)? {
            continue;
        }
        if let Some(region) = entry.regions.first() {
            admission.work(1)?;
            if own.is_none_or(|first| region.start < first.start) {
                own = Some(region);
            }
        }
    }
    let Some(own) = own else {
        return Ok(None);
    };
    let mut index = 0_usize;
    for entry in claims {
        admission.work(1)?;
        if let Some(region) = entry.regions.first() {
            if admission.sources_equal(&region.source, &own.source)? && region.start < own.start {
                index = index
                    .checked_add(1)
                    .ok_or(WireGraphPreparationError::SizeOverflow)?;
            }
        }
    }
    Ok(Some(index))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        PhysicalStop, Reservation, ReservationDenied, Stop, StorageBudget, StorageClass,
        StorageLease,
    };
    use ix_trace_rs::trace;

    struct Caller<'a> {
        storage: &'a StorageBudget,
        leases: Vec<StorageLease>,
        visits: u64,
        stopped: Option<Stop>,
    }

    impl Reservation for Caller<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            match self
                .storage
                .reserve(u64::try_from(bytes).expect("fixture request fits"))
            {
                Ok(lease) => {
                    self.leases.push(lease);
                    Ok(())
                }
                Err(stop) => {
                    if self.stopped.is_none() {
                        self.stopped = Some(stop);
                    }
                    Err(ReservationDenied)
                }
            }
        }
    }

    impl IntegerDecimalBudget for Caller<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.visits = self.visits.saturating_add(units);
            Ok(())
        }
    }

    #[trace("FR-940-AC-39", "FR-226-AC-13")]
    #[test]
    fn strict_admitted_clause_source_order_keeps_both_native_ranks_at_exact_bounds() {
        // The published state-transition fixture has two state-clause claim
        // regions at source offsets 25 and 27; the transition's later claim
        // is a different form. Use the actual strict reader's native graph.
        let (nodes, source_map) = crate::read::tests::admitted_fixture_graph(
            "fixtures/positive-state-transition.json",
            None,
        );
        let clauses: Vec<_> = nodes
            .iter()
            .filter(|node| node.semantic_form.as_ref() == "state_clause")
            .map(|node| &node.node_id)
            .collect();
        assert_eq!(clauses.len(), 2);
        let unclaimed = &nodes
            .iter()
            .find(|node| node.semantic_form.as_ref() == "object_type")
            .expect("native object declaration, without a state-clause claim")
            .node_id;
        let run = |retained| {
            let storage = StorageBudget::new(StorageClass::Workspace, retained);
            let mut caller = Caller {
                storage: &storage,
                leases: Vec::new(),
                visits: 0,
                stopped: None,
            };
            let result = (|| {
                let mut admission = Admission {
                    caller: Some(&mut caller),
                };
                let first = declaration_index_using(
                    &nodes,
                    &source_map,
                    clauses[0],
                    "state_clause",
                    &mut admission,
                )?;
                let second = declaration_index_using(
                    &nodes,
                    &source_map,
                    clauses[1],
                    "state_clause",
                    &mut admission,
                )?;
                let missing = declaration_index_using(
                    &nodes,
                    &source_map,
                    unclaimed,
                    "state_clause",
                    &mut admission,
                )?;
                Ok::<_, WireGraphPreparationError>((first, second, missing))
            })();
            (result, storage.live(), caller.visits, caller.stopped)
        };
        let (result, measured, visits, stopped) = run(1_000_000);
        assert_eq!(result.unwrap(), (Some(0), Some(1), None));
        assert!(stopped.is_none());
        assert!(measured > 0);
        assert!(visits > 0);
        for retained in [0, measured - 1, measured, measured + 1] {
            let (result, used, observed_visits, stopped) = run(retained);
            assert_eq!(observed_visits, visits, "storage does not change visit order");
            if retained < measured {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                    class,
                    bound,
                    ..
                })) = stopped
                else {
                    panic!("original workspace-storage stop");
                };
                assert_eq!(class, StorageClass::Workspace);
                assert_eq!(bound, retained);
                assert!(used <= retained);
            } else {
                assert_eq!(result.unwrap(), (Some(0), Some(1), None));
                assert_eq!(used, measured);
                assert!(stopped.is_none());
            }
        }
    }
}
