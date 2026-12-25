// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original package-before-node equality precheck under the caller's bounds.

use ix_trace_rs::implements;

use std::collections::BTreeSet;

use crate::introduced_binders::BinderBudget;
use crate::wire_id::{
    compare_node_ids_with, visit_node_references_with, WireGraphPreparationError,
};
use filament_contract_model::{CheckedNodeId, CheckedSemanticNodeV2, CheckedTerm};

use super::super::{
    operation::{self, Model, Operation},
    BuildError, EqualityWitnessRefusal, WireIndex,
};
use super::id_order::{table_value, Budgeted, NodeOrders};

enum Seen {
    Existing(BTreeSet<CheckedNodeId>),
    /// Whether each graph position was reached.
    Caller(Vec<bool>),
}

struct Admission<'a> {
    caller: Option<&'a mut dyn BinderBudget>,
    nodes: Option<&'a NodeOrders>,
    bounds: Option<&'a filament_exact::Bounds>,
    storage: Option<&'a filament_exact::StorageBudget>,
}

#[implements("FR-226-AC-13")]
fn push<'id>(
    budget: &mut dyn BinderBudget,
    values: &mut Vec<&'id CheckedNodeId>,
    value: &'id CheckedNodeId,
) -> Result<(), WireGraphPreparationError> {
    budget.step()?;
    budget.reserve_bytes(std::mem::size_of::<&CheckedNodeId>() as u128)?;
    values.try_reserve(1)?;
    values.push(value);
    Ok(())
}

impl Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self) -> Result<(), WireGraphPreparationError> {
        if let Some(caller) = &mut self.caller {
            caller.step()?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<'id>(
        &mut self,
        values: &mut Vec<&'id CheckedNodeId>,
        id: &'id CheckedNodeId,
    ) -> Result<(), WireGraphPreparationError> {
        match &mut self.caller {
            None => {
                values.push(id);
                Ok(())
            }
            Some(caller) => push(*caller, values, id),
        }
    }

    /// The node `id` names, at the first visit of it alone.
    #[implements("FR-226-AC-13")]
    fn first_visit<'wire>(
        &mut self,
        index: &WireIndex<'wire>,
        seen: &mut Seen,
        id: &CheckedNodeId,
    ) -> Result<Option<&'wire CheckedSemanticNodeV2>, WireGraphPreparationError> {
        self.work()?;
        let reached = match seen {
            Seen::Existing(seen) => {
                return Ok(if seen.insert(id.clone()) {
                    index.node(id)
                } else {
                    None
                });
            }
            Seen::Caller(reached) => reached,
        };
        let (Some(caller), Some(orders)) = (&mut self.caller, self.nodes) else {
            unreachable!("a bounded visit table retains its caller");
        };
        let nodes = &index.admitted.resolved_graph().nodes;
        if reached.len() < nodes.len() {
            caller.reserve_bytes(nodes.len() as u128)?;
            reached.try_reserve_exact(nodes.len())?;
            reached.resize(nodes.len(), false);
        }
        let position = orders.position(index.admitted, id, &mut Budgeted(&mut **caller))?;
        Ok(position
            .filter(|&position| !std::mem::replace(&mut reached[position], true))
            .map(|position| &nodes[position]))
    }
    #[implements("FR-226-AC-13")]
    fn references<'term>(
        &mut self,
        term: &'term CheckedTerm,
        pending: &mut Vec<&'term CheckedNodeId>,
    ) -> Result<(), WireGraphPreparationError> {
        match &mut self.caller {
            None => {
                pending.extend(term.reference_targets());
                Ok(())
            }
            Some(caller) => references_into(
                *caller,
                self.bounds.expect("bounded equality admission has bounds"),
                self.storage
                    .expect("bounded equality admission has storage"),
                term,
                pending,
            ),
        }
    }
    /// A missing sibling table is a node refusal. Continue with the other
    /// applicable tables so it cannot hide a package witness refusal.
    #[implements("FR-390-AC-67", "FR-226-AC-13")]
    fn dispatch<'walk, 'wire: 'walk>(
        &mut self,
        index: &WireIndex<'wire>,
        node: &CheckedSemanticNodeV2,
        pending: &mut Vec<&'walk CheckedNodeId>,
    ) -> Result<(), WireGraphPreparationError> {
        let Some(data) = index.admitted.checked_term_data() else {
            return Ok(());
        };
        for table in &data.dispatch_tables {
            self.work()?;
            let applies = match &mut self.caller {
                Some(caller) => {
                    compare_node_ids_with(&table.application, &node.node_id, *caller)?.is_eq()
                }
                None => table.application == node.node_id,
            };
            if !applies
                || table.occurrence.role
                    != filament_contract_model::CheckedOccurrenceRole::Expression
            {
                continue;
            }
            self.work()?;
            if node.occurrences.contains(&table.occurrence) {
                for target in operation::dispatch_targets(table) {
                    self.push(pending, target)?;
                }
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn refusal(
        &mut self,
        index: &WireIndex<'_>,
        id: &CheckedNodeId,
    ) -> Result<Option<EqualityWitnessRefusal>, WireGraphPreparationError> {
        let Some(caller) = &mut self.caller else {
            return Ok(match index.equality_decision_ref_using(id, None) {
                Err(BuildError::Equality(refusal)) => Some(refusal),
                _ => None,
            });
        };
        // Read the original immutable witness result. A successful decision
        // needs no data clone merely to establish that it is not a refusal.
        caller.step()?;
        let decision = table_value(&index.equality, id, |candidate| {
            compare_node_ids_with(candidate, id, *caller).map(|order| order.is_eq())
        })?;
        Ok(match decision {
            Some(decision) => decision.as_ref().err().copied(),
            None => Some(EqualityWitnessRefusal::Unknown),
        })
    }
}

/// Visit `term`'s references into `pending`, each entry reserved from `caller`.
#[implements("FR-226-AC-13")]
fn references_into<'term>(
    caller: &mut dyn BinderBudget,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    term: &'term CheckedTerm,
    pending: &mut Vec<&'term CheckedNodeId>,
) -> Result<(), WireGraphPreparationError> {
    visit_node_references_with(term, bounds, storage, &mut |id| {
        caller.step()?;
        caller.reserve_bytes(std::mem::size_of::<&CheckedNodeId>() as u128)?;
        pending.try_reserve(1).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Exact(
                    std::mem::size_of::<&CheckedNodeId>() as u64,
                ),
            })
        })?;
        pending.push(id);
        Ok(())
    })
    .map_err(|original| match original {
        filament_contract_model::CheckedReferenceTraversalError::Budget(stop) => stop.into(),
        filament_contract_model::CheckedReferenceTraversalError::Allocation { requested } => {
            WireGraphPreparationError::References(
                filament_contract_model::CheckedReferenceTraversalError::Allocation { requested },
            )
        }
    })
}

#[implements("FR-226-AC-13")]
pub(in crate::reader_protocol_projection) fn refusal_existing(
    index: &WireIndex<'_>,
    root: &CheckedNodeId,
) -> Option<EqualityWitnessRefusal> {
    refusal_using(
        index,
        root,
        &mut Admission {
            caller: None,
            nodes: None,
            bounds: None,
            storage: None,
        },
    )
        .expect("the ordinary equality precheck has no caller-admission failure")
}

#[implements("FR-226-AC-13")]
pub(in crate::reader_protocol_projection) fn refusal_with(
    index: &WireIndex<'_>,
    root: &CheckedNodeId,
    caller: &mut dyn BinderBudget,
    nodes: &NodeOrders,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<EqualityWitnessRefusal>, WireGraphPreparationError> {
    refusal_using(
        index,
        root,
        &mut Admission {
            caller: Some(caller),
            nodes: Some(nodes),
            bounds: Some(bounds),
            storage: Some(storage),
        },
    )
}
#[implements(
    "FR-226-AC-13",
    "FR-940-AC-70",
    "FSpec-FR-322-AC-481",
    "FR-390-AC-41",
    "FR-390-AC-67"
)]
fn refusal_using<'walk, 'wire: 'walk>(
    index: &'walk WireIndex<'wire>,
    root: &'walk CheckedNodeId,
    admission: &mut Admission<'_>,
) -> Result<Option<EqualityWitnessRefusal>, WireGraphPreparationError> {
    let mut seen = if admission.caller.is_some() {
        Seen::Caller(Vec::new())
    } else {
        Seen::Existing(BTreeSet::new())
    };
    let mut pending = Vec::new();
    admission.push(&mut pending, root)?;
    let mut first = None;
    while let Some(id) = pending.pop() {
        admission.work()?;
        let Some(node) = admission.first_visit(index, &mut seen, id)? else {
            continue;
        };
        admission.references(&node.body, &mut pending)?;
        let CheckedTerm::Application { operation, .. } = &node.body else {
            continue;
        };
        let Some(identity) = operation.identity() else {
            continue;
        };
        admission.work()?;
        match operation::resolve(identity) {
            Some(Operation::Equality(..)) => {
                if let Some(refusal) = admission.refusal(index, id)? {
                    first.get_or_insert(refusal);
                }
            }
            Some(Operation::Model(Model::DispatchCall)) => {
                admission.dispatch(index, node, &mut pending)?
            }
            _ => {}
        }
    }
    Ok(first)
}

#[implements("FR-752-AC-26")]
pub(in crate::reader_protocol_projection) fn refusal_native(
    index: &WireIndex<'_>,
    root: &CheckedNodeId,
    native: &dyn super::super::native_index::NativeLookup,
) -> Result<Option<EqualityWitnessRefusal>, BuildError> {
    let mut input = crate::input_preparation::InputPreparation::new(
        native.bounds(),
        native.storage_budget(),
        super::caller::reader_locus(),
    );
    let bounds = input.bounds();
    let storage = input.storage_owner();
    let nodes = NodeOrders::default();
    refusal_using(
        index,
        root,
        &mut Admission {
            caller: Some(&mut input),
            nodes: Some(&nodes),
            bounds: Some(bounds),
            storage: Some(storage),
        },
    )
    .map_err(|original| match original {
        WireGraphPreparationError::Stopped(stop) => BuildError::Stopped(stop),
        original => native.codec_failure(original).into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::input_preparation::InputPreparation;
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
    use ix_trace_rs::trace;

    fn limits() -> ValueLimits {
        ValueLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 1_000_000,
            text_scalars: 1_000_000,
            normalized_scalars: 1_000_000,
            unit_edges: 1_000_000,
            value_occurrences: 1_000_000,
        }
    }

    #[trace("FR-390-AC-67", "FR-226-AC-13")]
    #[test]
    fn strict_admitted_nominal_reference_walk_keeps_original_targets_and_stops_on_a_small_storage_budget(
    ) {
        // The real strict reader supplies specialized/nominal bodies as well
        // as ordinary application, aggregate and reference terms. The public
        // legacy native API is the existing reference-order policy oracle;
        // this tests the FSL admission adapter, not a second term walker.
        let (nodes, _) = crate::read::tests::admitted_fixture_graph(
            "fixtures/positive-state-transition.json",
            None,
        );
        assert!(nodes
            .iter()
            .any(|node| node.semantic_form.as_ref() == "operation_anchor"));
        assert!(nodes
            .iter()
            .any(|node| node.semantic_form.as_ref() == "state_clause"));
        let expected: Vec<_> = nodes
            .iter()
            .map(|node| node.body.reference_targets())
            .collect();
        assert!(expected.iter().any(|targets| targets.len() > 1));
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "reference_walk",
        };
        let run = |bounds: &Bounds, storage: &StorageBudget| {
            let mut caller = InputPreparation::new(bounds, storage, locus);
            let mut actual = Vec::new();
            for node in &nodes {
                let mut found = Vec::new();
                let bounds = caller.bounds();
                let storage = caller.storage_owner();
                visit_node_references_with(&node.body, bounds, storage, &mut |id| {
                    push(&mut caller, &mut found, id).map_err(|error| match error {
                        WireGraphPreparationError::Stopped(stop) => stop,
                        other => panic!("only a stop refuses the walk: {other:?}"),
                    })
                })
                .map_err(|error| match error {
                    filament_contract_model::CheckedReferenceTraversalError::Budget(stop) => stop,
                    other => panic!("only a stop refuses the walk: {other:?}"),
                })?;
                caller.reserve_bytes(std::mem::size_of::<Vec<&CheckedNodeId>>() as u128)?;
                actual.push(found);
            }
            Ok::<_, filament_exact::Stop>(actual)
        };
        let bounds = Bounds::new(limits(), Cancel::new());
        let funded = StorageBudget::new(StorageClass::Workspace, 1 << 24);
        assert_eq!(run(&bounds, &funded).unwrap(), expected);
        let empty = StorageBudget::new(StorageClass::Workspace, 0);
        assert!(
            run(&bounds, &empty).is_err(),
            "an exhausted storage owner stops the reference walk"
        );
    }
}
