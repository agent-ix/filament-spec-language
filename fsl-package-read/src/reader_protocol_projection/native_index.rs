// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native provisioning of the existing reader's borrowed identity index.
use super::*;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::WireGraphPreparationError;
use filament_contract_model::{CheckedTraversalBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, Stop, StorageBudget};
use ix_trace_rs::implements;

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(crate) fn diagnostic_failure(failure: InputPreparationFailure) -> WireGraphPreparationError {
    match failure {
        InputPreparationFailure::Codec(original) => original,
        _ => unreachable!("the diagnostic constructor does not borrow native admission"),
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(crate) fn room<T>(
    values: &mut Vec<T>,
    preparation: &mut InputPreparation<'_>,
) -> Result<(), InputPreparationFailure> {
    room_at(
        values,
        preparation,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "probability-expression-index",
        },
    )
}

#[implements("FR-940-AC-67")]
pub(crate) fn room_at<T>(
    values: &mut Vec<T>,
    preparation: &mut InputPreparation<'_>,
    locus: NativeJoinLocus,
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
        let _ = locus;
        preparation.reserve_bytes(bytes as u128)?;
        values
            .try_reserve_exact(additional)
            .map_err(WireGraphPreparationError::Allocation)?;
    }
    Ok(())
}

#[implements("FR-630-AC-13")]
pub(crate) fn reserve_native_rows<T>(
    values: &mut Vec<T>,
    count: usize,
    native: &dyn super::preparation::native_type::NativeTypeProvision,
) -> Result<(), TypeError> {
    reserve_native_rows_with(
        values,
        count,
        || {
            native.overflow();
            TypeError::Preparation
        },
        |rows| native.work(rows),
        |rows, bytes| native.storage(rows, bytes),
        |bytes| native.permit(bytes),
        |values, count| native.allocation(values.try_reserve_exact(count)),
    )
}

#[implements("FR-630-AC-13")]
fn reserve_native_rows_with<T, E>(
    values: &mut Vec<T>,
    count: usize,
    mut overflow: impl FnMut() -> E,
    mut work: impl FnMut(usize) -> Result<(), E>,
    mut storage: impl FnMut(usize, usize) -> Result<(), E>,
    mut permit: impl FnMut(usize) -> Result<(), E>,
    mut allocate: impl FnMut(&mut Vec<T>, usize) -> Result<(), E>,
) -> Result<(), E> {
    if count == 0 {
        return Ok(());
    }
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(&mut overflow)?;
    work(count)?;
    storage(count, bytes)?;
    permit(bytes)?;
    allocate(values, count)
}

use super::preparation::native_type::{InputLoan, NativeTypePreparation, NativeTypeProvision};
use std::cell::RefCell;

pub(crate) trait NativeLookup: NativeTypeProvision {
    /// The invocation's value bounds and cancellation handle.
    fn bounds(&self) -> &Bounds;
    /// The invocation's live storage owner.
    fn storage_budget(&self) -> &StorageBudget;
    fn text(&self, value: &str) -> Result<String, TypeError>;
    fn text_literal(
        &self,
        value: &str,
        ty: &filament_exact::TextType,
    ) -> Result<Option<filament_exact::Text>, TypeError>;
    fn json_object_literal(
        &self,
        value: &str,
    ) -> Result<Option<filament_exact::JsonObject>, TypeError>;
    fn binders<'p>(
        &self,
        package: &'p CheckedPackageV2,
        scope: &CheckedTerm,
        name: Option<&str>,
    ) -> Result<Vec<&'p CheckedSemanticNodeV2>, BuildError>;
    fn references<'p>(&self, term: &'p CheckedTerm) -> Result<Vec<&'p CheckedNodeId>, TypeError>;
    fn rational(
        &self,
        numerator: &filament_exact::Integer,
        denominator: &filament_exact::Integer,
    ) -> Result<Option<filament_exact::Rational>, TypeError>;
    fn compare_keys(
        &self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, TypeError>;
    fn admit_type_copy(&self, value: &ValueType) -> Result<(), TypeError>;
    fn admit_key_copy(&self, value: &NodeKey) -> Result<(), TypeError>;
    fn admit_unit_copy(&self, value: &filament_exact::UnitId) -> Result<(), TypeError>;
    fn admit_integer_copy(&self, value: &filament_exact::Integer) -> Result<(), TypeError>;
    fn copy_id(&self, original: &CheckedNodeId) -> Result<CheckedNodeId, TypeError>;
    fn codec_failure(&self, original: WireGraphPreparationError) -> TypeError;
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
    pub(crate) fn types(&self) -> NativeTypePreparation<'_> {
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
    fn bounds(&self) -> &Bounds {
        InputPreparation::bounds(&self.preparation.borrow())
    }
    fn storage_budget(&self) -> &StorageBudget {
        InputPreparation::storage_owner(&self.preparation.borrow())
    }
    #[implements("FR-752-AC-26")]
    fn text(&self, value: &str) -> Result<String, TypeError> {
        self.work(value.len())?;
        self.storage(1, value.len())?;
        self.permit(value.len())?;
        let mut result = String::new();
        self.allocation(result.try_reserve_exact(value.len()))?;
        result.push_str(value);
        Ok(result)
    }
    #[implements("FR-752-AC-26")]
    fn binders<'p>(
        &self,
        package: &'p CheckedPackageV2,
        scope: &CheckedTerm,
        name: Option<&str>,
    ) -> Result<Vec<&'p CheckedSemanticNodeV2>, BuildError> {
        let mut found = Vec::new();
        crate::introduced_binders::reach_term_input(
            &mut |id| self.node(package, id).map_err(BuildError::from),
            scope,
            name,
            &mut |node| {
                if let Some(wanted) = name {
                    self.work(1).map_err(BuildError::from)?;
                    let Some(actual) =
                        parameter_name(&node.body, self.bounds(), self.storage_budget())
                            .map_err(BuildError::from)?
                    else {
                        return Ok(());
                    };
                    self.work(actual.len()).map_err(BuildError::from)?;
                    self.work(wanted.len()).map_err(BuildError::from)?;
                    if actual != wanted {
                        return Ok(());
                    }
                }
                MapFunding::Native(self).room(&mut found)?;
                found.push(node);
                Ok(())
            },
            self,
        )?;
        Ok(found)
    }
    #[implements("FR-752-AC-26")]
    fn references<'p>(&self, term: &'p CheckedTerm) -> Result<Vec<&'p CheckedNodeId>, TypeError> {
        self.types().apply(|input| {
            let mut references = Vec::new();
            term.visit_reference_targets_with_budget(
                &mut ReferenceFunding(input),
                body_locus(),
                |id, funding| {
                    room(&mut references, funding.0)?;
                    references.push(id);
                    Ok(())
                },
            )
            .map_err(|original| match original {
                filament_contract_model::CheckedReferenceTraversalError::Budget(original) => {
                    original
                }
                filament_contract_model::CheckedReferenceTraversalError::Allocation {
                    requested,
                } => InputPreparationFailure::Codec(WireGraphPreparationError::References(
                    filament_contract_model::CheckedReferenceTraversalError::Allocation {
                        requested,
                    },
                )),
            })?;
            Ok(references)
        })
    }
    #[implements("FR-752-AC-26")]
    fn rational(
        &self,
        numerator: &filament_exact::Integer,
        denominator: &filament_exact::Integer,
    ) -> Result<Option<filament_exact::Rational>, TypeError> {
        self.types()
            .apply(|input| input.rational(numerator, denominator))
    }
    #[implements("FR-752-AC-26")]
    fn text_literal(
        &self,
        value: &str,
        ty: &filament_exact::TextType,
    ) -> Result<Option<filament_exact::Text>, TypeError> {
        self.types()
            .apply(|input| {
                match filament_exact::text_from_str(value, ty, input.bounds(), input.storage_owner())
                {
                    filament_exact::Outcome::Completed(text) => Ok(Some(text)),
                    filament_exact::Outcome::Stopped(Stop::Semantic(_)) => Ok(None),
                    filament_exact::Outcome::Stopped(stop) => Err(stop.into()),
                }
            })
    }
    #[implements("FR-752-AC-26")]
    fn json_object_literal(
        &self,
        value: &str,
    ) -> Result<Option<filament_exact::JsonObject>, TypeError> {
        self.types()
            .apply(|input| {
                match filament_exact::JsonObject::from_json_text(
                    value,
                    input.bounds(),
                    input.storage_owner(),
                ) {
                    Ok(object) => Ok(Some(object)),
                    Err(Stop::Semantic(filament_exact::SemanticStop::JsonObject(_))) => Ok(None),
                    Err(stop) => Err(stop.into()),
                }
            })
    }
    #[implements("FR-752-AC-26")]
    fn compare_keys(
        &self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, TypeError> {
        self.types().apply(|input| {
            crate::wire_id::compare_node_keys_native(left, right, input).map_err(Into::into)
        })
    }
    #[implements("FR-752-AC-26")]
    fn admit_type_copy(&self, value: &ValueType) -> Result<(), TypeError> {
        self.types().rows(|rows| {
            fsl_package_base::internal::native_row::value_type(rows, body_locus(), value)
        })
    }
    #[implements("FR-752-AC-26")]
    fn admit_key_copy(&self, _value: &NodeKey) -> Result<(), TypeError> {
        self.types().work(1)?;
        self.types().storage(1, std::mem::size_of::<NodeKey>())
    }
    #[implements("FR-752-AC-26")]
    fn admit_unit_copy(&self, value: &filament_exact::UnitId) -> Result<(), TypeError> {
        self.types()
            .rows(|rows| fsl_package_base::internal::native_row::unit(rows, body_locus(), value))
    }
    #[implements("FR-752-AC-26")]
    fn admit_integer_copy(&self, value: &filament_exact::Integer) -> Result<(), TypeError> {
        self.types()
            .rows(|rows| fsl_package_base::internal::native_row::integer(rows, body_locus(), value))
    }
    #[implements("FR-752-AC-26")]
    fn copy_id(&self, original: &CheckedNodeId) -> Result<CheckedNodeId, TypeError> {
        self.types().copy_id(original)
    }

    #[implements("FR-752-AC-26")]
    fn codec_failure(&self, original: WireGraphPreparationError) -> TypeError {
        self.types()
            .apply::<()>(|_| Err(original.into()))
            .expect_err("codec failure is retained")
    }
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
                        && matches!(
                            admitted.node_kind_with_budget(
                                &node.node_id,
                                preparation,
                                NativeJoinLocus {
                                    source: NativeJoinLocusSource::Package,
                                    form: "probability-expression-index",
                                },
                            )?,
                            Some(CheckedNodeKind::Function(
                                FunctionForm::PureFunction | FunctionForm::Predicate
                            ))
                        )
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

fn body_locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "callable-body-read",
    }
}

struct ReferenceFunding<'a, 'budget>(&'a mut InputPreparation<'budget>);
impl CheckedTraversalBudget for ReferenceFunding<'_, '_> {
    type Error = InputPreparationFailure;
    fn bounds(&self) -> &Bounds {
        self.0.bounds()
    }
    fn storage(&self) -> &StorageBudget {
        self.0.storage_owner()
    }
}

impl NativeTypeProvision for LookupPreparation<'_, '_, '_> {
    fn work_at(&self, units: usize, locus: NativeJoinLocus) -> Result<(), TypeError> {
        self.types().work_at(units, locus)
    }
    #[implements("FR-1039-AC-19", "FR-940-AC-77")]
    fn model_type_identity(
        &self,
        model: &fsl_semantics::model::state::StateModel,
        package: &str,
        node: &str,
    ) -> Result<Option<filament_exact::EffectiveId>, TypeError> {
        self.types().model_type_identity(model, package, node)
    }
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
    fn exact(
        &self,
        construct: &mut dyn FnMut(&Bounds, &StorageBudget) -> Result<(), filament_exact::Stop>,
    ) -> Result<(), TypeError> {
        self.types().exact(construct)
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
