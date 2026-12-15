// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native provisioning of the existing reader's borrowed identity index.
use super::*;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::WireGraphPreparationError;
use filament_contract_model::{
    CheckedTraversalBudget, CheckedTraversalCharge, NativeJoinLocus, NativeJoinLocusSource,
};
use ix_trace_rs::implements;

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(super) fn diagnostic_failure(failure: InputPreparationFailure) -> WireGraphPreparationError {
    match failure {
        InputPreparationFailure::Codec(original) => original,
        _ => unreachable!("the diagnostic constructor does not borrow native admission"),
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-39")]
fn reserve(
    preparation: &mut InputPreparation<'_>,
    bytes: usize,
) -> Result<(), InputPreparationFailure> {
    preparation.charge(CheckedTraversalCharge::AllocationReservation {
        bytes,
        locus: NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "probability-expression-index",
        },
    })?;
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(super) fn room<T>(
    values: &mut Vec<T>,
    preparation: &mut InputPreparation<'_>,
) -> Result<(), InputPreparationFailure> {
    preparation.work(1)?;
    preparation.storage(1, std::mem::size_of::<T>() as u128)?;
    if values.len() == values.capacity() {
        let additional = values.len().max(1);
        let bytes = values
            .len()
            .checked_add(additional)
            .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
            .ok_or(WireGraphPreparationError::SizeOverflow)?;
        preparation.work(values.len() as u128)?;
        reserve(preparation, bytes)?;
        values
            .try_reserve_exact(additional)
            .map_err(WireGraphPreparationError::Allocation)?;
    }
    Ok(())
}

use super::preparation::native_type::{InputLoan, NativeTypePreparation, NativeTypeProvision};
use std::cell::RefCell;

pub(crate) trait NativeLookup: NativeTypeProvision {
    fn take_failure(&self) -> Option<InputPreparationFailure>;
    fn entries<'p>(
        &self,
        admitted: &'p CheckedPackageV2,
        graph: &WireGraph,
    ) -> Result<Vec<(NodeKey, &'p CheckedNodeId)>, InputPreparationFailure>;
    fn graph(&self, admitted: &CheckedPackageV2) -> Result<WireGraph, InputPreparationFailure>;
    fn dependency_room<'p>(
        &self,
        dependencies: &mut Vec<WireIndex<'p>>,
    ) -> Result<(), InputPreparationFailure>;
    fn lookup_node<'p>(
        &self,
        admitted: &'p CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Option<&'p CheckedSemanticNodeV2>;
    fn id<'p>(
        &self,
        entries: &[(NodeKey, &'p CheckedNodeId)],
        key: &NodeKey,
    ) -> Option<&'p CheckedNodeId>;
    fn function_named<'p>(
        &self,
        admitted: &'p CheckedPackageV2,
        name: &str,
    ) -> Option<&'p CheckedSemanticNodeV2>;
}

/// A synchronous loan of the existing invocation, including its first failure.
/// It owns no index, allowance, semantic result or retained-backing ledger.
pub(crate) struct LookupPreparation<'ctx, 'input, 'budget> {
    preparation: &'ctx RefCell<&'input mut InputPreparation<'budget>>,
    failure: RefCell<Option<InputPreparationFailure>>,
}

impl<'ctx, 'input, 'budget> LookupPreparation<'ctx, 'input, 'budget> {
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    pub(crate) fn new(preparation: &'ctx RefCell<&'input mut InputPreparation<'budget>>) -> Self {
        Self {
            preparation,
            failure: RefCell::new(None),
        }
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    pub(crate) fn take_failure(&self) -> Option<InputPreparationFailure> {
        self.failure.borrow_mut().take()
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn types(&self) -> NativeTypePreparation<'_> {
        NativeTypePreparation::borrowed(self, &self.failure)
    }
}

impl InputLoan for LookupPreparation<'_, '_, '_> {
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn run(
        &self,
        visit: &mut dyn FnMut(&mut InputPreparation<'_>) -> Result<(), InputPreparationFailure>,
    ) -> Result<(), InputPreparationFailure> {
        visit(&mut self.preparation.borrow_mut())
    }
}

impl NativeLookup for LookupPreparation<'_, '_, '_> {
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn take_failure(&self) -> Option<InputPreparationFailure> {
        LookupPreparation::take_failure(self)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn entries<'p>(
        &self,
        admitted: &'p CheckedPackageV2,
        graph: &WireGraph,
    ) -> Result<Vec<(NodeKey, &'p CheckedNodeId)>, InputPreparationFailure> {
        // Keep each original raw-ID association and validate every original
        // scoped key as before. A linear index needs no duplicate hash table
        // or speculative all-entry comparisons during insertion.
        let mut preparation = self.preparation.borrow_mut();
        let mut entries = Vec::new();
        for node in &admitted.resolved_graph().nodes {
            preparation.work(1)?;
            let key = graph.try_key_native(&node.node_id, &mut **preparation)?;
            room(&mut entries, &mut preparation)?;
            preparation.storage(1, 0)?;
            entries.push((key, &node.node_id));
        }
        Ok(entries)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn graph(&self, admitted: &CheckedPackageV2) -> Result<WireGraph, InputPreparationFailure> {
        let original = admitted.resolved_graph();
        WireGraph::try_with_operand_rows_native(
            original.nodes.iter().map(|node| &node.node_id),
            &original.operand_rows,
            &mut **self.preparation.borrow_mut(),
        )
        .map_err(Into::into)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn dependency_room<'p>(
        &self,
        dependencies: &mut Vec<WireIndex<'p>>,
    ) -> Result<(), InputPreparationFailure> {
        room(dependencies, &mut self.preparation.borrow_mut())
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn lookup_node<'p>(
        &self,
        admitted: &'p CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Option<&'p CheckedSemanticNodeV2> {
        self.types()
            .apply(|preparation| {
                let mut selected = None;
                // The old raw-ID map kept the last original row for a duplicate.
                // Canonical equivalence alone never establishes raw membership.
                for node in &admitted.resolved_graph().nodes {
                    preparation.work(1)?;
                    if crate::wire_id::compare_node_ids_native(&node.node_id, id, preparation)?
                        .is_eq()
                    {
                        selected = Some(node);
                    }
                }
                if selected.is_some() {
                    preparation.storage(1, 0)?;
                }
                Ok(selected)
            })
            .ok()
            .flatten()
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn id<'p>(
        &self,
        entries: &[(NodeKey, &'p CheckedNodeId)],
        key: &NodeKey,
    ) -> Option<&'p CheckedNodeId> {
        self.types()
            .apply(|preparation| {
                // Original insertion order and reverse search preserve the old
                // inverse map's last-row choice, including equal canonical keys.
                for (original, id) in entries.iter().rev() {
                    preparation.work(1)?;
                    let same =
                        crate::wire_id::compare_node_keys_native(original, key, preparation)?
                            .is_eq();
                    if same {
                        preparation.storage(1, 0)?;
                        return Ok(Some(*id));
                    }
                }
                Ok(None)
            })
            .ok()
            .flatten()
    }

    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn function_named<'p>(
        &self,
        admitted: &'p CheckedPackageV2,
        name: &str,
    ) -> Option<&'p CheckedSemanticNodeV2> {
        self.types()
            .apply(|preparation| {
                let mut selected: Option<&CheckedSemanticNodeV2> = None;
                for node in &admitted.resolved_graph().nodes {
                    preparation.work(1)?;
                    let Some(declaration) = &node.declaration else {
                        continue;
                    };
                    if declaration.qualified_name.len() != 1 {
                        continue;
                    }
                    preparation
                        .work(name.len() as u128 + declaration.qualified_name[0].len() as u128)?;
                    if declaration.qualified_name[0].as_ref() == name
                        && matches!(admitted.node_kind_with_budget(
                            &node.node_id,
                            preparation,
                            NativeJoinLocus {
                                source: NativeJoinLocusSource::Package,
                                form: "probability-expression-index",
                            },
                        )?, Some(CheckedNodeKind::Function(FunctionForm::PureFunction | FunctionForm::Predicate)))
                    {
                        let earlier = match selected {
                            Some(original) => crate::wire_id::compare_node_ids_native(
                                &node.node_id,
                                &original.node_id,
                                preparation,
                            )?
                            .is_gt(),
                            None => false,
                        };
                        if !earlier {
                            selected = Some(node);
                        }
                    }
                }
                if selected.is_some() {
                    preparation.storage(1, 0)?;
                }
                Ok(selected)
            })
            .ok()
            .flatten()
    }
}

impl NativeTypeProvision for LookupPreparation<'_, '_, '_> {
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn node<'p>(
        &self,
        package: &'p CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'p CheckedSemanticNodeV2>, TypeError> {
        let node = self.lookup_node(package, id);
        if self.failure.borrow().is_some() {
            Err(TypeError::Preparation)
        } else {
            Ok(node)
        }
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn work(&self, units: usize) -> Result<(), TypeError> {
        self.types().work(units)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn storage(&self, units: usize, bytes: usize) -> Result<(), TypeError> {
        self.types().storage(units, bytes)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn permit(&self, bytes: usize) -> Result<(), TypeError> {
        self.types().permit(bytes)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn allocation(
        &self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), TypeError> {
        self.types().allocation(result)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn overflow(&self) {
        self.types().overflow();
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn compare_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, TypeError> {
        self.types().compare_ids(left, right)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn key(&self, graph: &WireGraph, id: &CheckedNodeId) -> Result<NodeKey, TypeError> {
        self.types().key(graph, id)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn literal_read<'a>(
        &self,
        term: &'a CheckedTerm,
    ) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, TypeError> {
        self.types().literal_read(term)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn kind(
        &self,
        package: &CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<CheckedNodeKind>, TypeError> {
        self.types().kind(package, id)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, TypeError> {
        self.types().copy_type(value)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn copy_effective(
        &self,
        value: &filament_exact::EffectiveId,
    ) -> Result<filament_exact::EffectiveId, TypeError> {
        self.types().copy_effective(value)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn copy_unit(
        &self,
        value: &filament_exact::UnitId,
    ) -> Result<filament_exact::UnitId, TypeError> {
        self.types().copy_unit(value)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn copy_node(&self, value: &NodeKey) -> Result<NodeKey, TypeError> {
        self.types().copy_node(value)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn growth(&self, length: usize, capacity: usize, width: usize) -> Result<usize, TypeError> {
        self.types().growth(length, capacity, width)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn parse_integer(&self, text: &str) -> Result<Option<filament_exact::Integer>, TypeError> {
        self.types().parse_integer(text)
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod population_setup_tests;
