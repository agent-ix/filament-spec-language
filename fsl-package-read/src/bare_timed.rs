// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940, FR-120: the bounded dense-time model reader over admitted nodes.

use std::collections::BTreeSet;

use filament_checked::model::observation::Observation;
use filament_checked::model::operation::{ClauseOperation, OperationTable};
use filament_checked::model::state_graph::PackagePredicate;
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::model::timed::CheckedTimedModel as ProviderTimedModel;
use filament_checked::model::timed::ClockId;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, CheckedTerm, TimedModelForm, ValueForm,
};
use filament_exact::{Integer, NodeKey, Rational, ValueType};
use fsl_semantics::check::{
    package_clause_operation, package_predicate_node, ModelTimeSource, StateModelAssembly,
};
use fsl_semantics::model::state::StateModel;
use fsl_semantics::source::{
    package_alternative, package_constraint, package_guard, package_invariant,
    package_parameter_constraint, package_parameter_reset, package_part, package_predicate,
    package_reset, package_resets, PredicateEntry, TimedModelFacts,
};
use std::str::FromStr;

use crate::{
    bare_slot::BareSelectionFailure,
    bare_state_graph::BareStatePredicate,
    bare_term::{fault, walk_failure},
    protocol_selection::SlotSelectionFailure,
    protocol_view::{group_member, text},
    reader_protocol_projection::BareWalker,
    BarePackage, CheckedConstraintTarget, CheckedResetTarget, CheckedTimeSourceKind,
    ClockComparison, TimedModelNodes,
};
use ix_trace_rs::implements;

mod bindings;
mod clauses;
mod parameters;
mod paths;
pub(crate) mod probability;
mod tables;

/// Whether a checked parameter's declared name is the receiver, `self`.
#[ix_trace_rs::string_edge]
fn is_self_name(name: &str) -> bool {
    name == "self"
}

/// Why one admitted dense timed model cannot be reconstructed.
#[derive(Debug, thiserror::Error)]
pub enum BareTimedModelFailure {
    /// The original availability-index codec or preparation failure.
    #[error(transparent)]
    SourceInput(Box<crate::source_model_read::SourceModelInputReadError>),
    /// A scoped guard family needs selected-slot union evaluation.
    #[error("timed guard families at {0:?} are not directly readable")]
    GuardFamilies(CheckedNodeId),
    /// The original native preparation allowance or cancellation stopped the read.
    #[error(transparent)]
    Stopped(crate::input_preparation::InputPreparationStop),
    /// The original admitted expression or identity projection refusal.
    #[error("timed model projection refused: {0:?}")]
    Selection(Box<BareSelectionFailure>),
    /// A selected timed operation did not join its admitted model identity.
    #[error("timed operation join refused: {0}")]
    Operation(fsl_semantics::source::PackageProbabilisticRefusal),
    /// The node is not in the directly supported dense timed subset.
    #[error("timed model form at {0:?} is not directly readable")]
    Unread(CheckedNodeId),
    /// A timed operation has more than one matching precondition clause.
    #[error("timed operation at {node:?} has {count} matching preconditions")]
    MultiplePreconditions {
        /// The timed operation anchor whose precondition join was ambiguous.
        node: CheckedNodeId,
        /// Number of matching clauses.
        count: usize,
    },
    /// A timed reset has more than one matching postcondition clause.
    #[error("timed operation at {node:?} has {count} matching postconditions")]
    MultiplePostconditions {
        /// The timed operation anchor whose postcondition join was ambiguous.
        node: CheckedNodeId,
        /// Number of matching clauses.
        count: usize,
    },
}

pub(crate) type DenseTimedTables = (
    Vec<(ProviderTimedModel, TimedModelFacts)>,
    Vec<ModelTimeSource>,
    Vec<NodeKey>,
);

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(crate) fn check_timed_model_owner(
    root: &TimedModelNodes,
    previous: &[TimedModelNodes],
    preparation: &mut crate::input_preparation::InputPreparation<'_>,
) -> Result<(), BareTimedModelFailure> {
    for earlier in previous {
        preparation
            .work(1)
            .map_err(BareTimedModelFailure::Stopped)?;
        if fsl_package_base::wire_id::compare_node_ids_native(
            &earlier.model,
            &root.model,
            preparation,
        )
        .map_err(|original| {
            BareTimedModelFailure::SourceInput(Box::new(
                crate::input_preparation::InputPreparationFailure::from(original).into(),
            ))
        })?
        .is_eq()
        {
            return Err(BareTimedModelFailure::Unread(root.metadata.node_id.clone()));
        }
    }
    Ok(())
}

impl BarePackage<'_> {
    /// Project an admitted model predicate using only its actual self binder.
    #[implements("FR-940-AC-39")]
    fn timed_self_predicate(
        &self,
        expression: &CheckedNodeId,
        context: &filament_exact::EffectiveId,
    ) -> Result<PredicateEntry, BareSelectionFailure> {
        let mut pending = vec![expression.clone()];
        let mut visited = BTreeSet::new();
        let mut binders = Vec::new();
        while let Some(id) = pending.pop() {
            if !visited.insert(id.clone()) {
                continue;
            }
            let key = self
                .node_key(&id)
                .ok_or_else(|| fault("timed-predicate-node-is-admitted"))?;
            let node = self
                .node_by_key(&key)?
                .ok_or_else(|| fault("timed-predicate-node-is-admitted"))?;
            if self.package().node_kind(&id) == Some(CheckedNodeKind::Value(ValueForm::Parameter)) {
                if group_member(&node.body, "name")
                    .and_then(text)
                    .is_some_and(is_self_name)
                {
                    if self.protocol_parameter_type(&id)? != ValueType::Reference(context.clone()) {
                        return Err(fault("timed-predicate-self-has-model-context"));
                    }
                    binders.push(key);
                }
                continue;
            }
            pending.extend(node.body.reference_targets().into_iter().cloned());
        }
        if binders.len() > 1 {
            return Err(fault("timed-predicate-has-one-self-binder"));
        }
        let types = binders
            .iter()
            .map(|_| ValueType::Reference(context.clone()))
            .collect();
        self.checked_timed_predicate(
            self.node_key(expression)
                .ok_or_else(|| fault("timed-predicate-node-is-admitted"))?,
            binders,
            types,
            None,
            None,
        )
    }

    /// Project an admitted timed predicate and its ordered parameter nodes
    /// into the reader evaluator's shared expression representation.
    #[implements("FR-940-AC-39")]
    pub fn project_timed_predicate(
        &self,
        predicate: &PackagePredicate,
    ) -> Result<BareStatePredicate, BareSelectionFailure> {
        let package = self.package();
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
        )
        .map_err(SlotSelectionFailure::Fault)?;
        if predicate.slots() < predicate.binders().len() {
            return Err(fault("timed-predicate-has-all-binder-slots"));
        }
        let owner = match predicate.state_clause_owner() {
            Some((clause, index)) => {
                filament_semantic_value::location::ExpressionOwner::StateClause {
                    clause: clause.to_owned(),
                    index,
                }
            }
            None => filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
                name: predicate
                    .type_declaration_owner()
                    .unwrap_or("timed model predicate")
                    .to_owned(),
            },
        };
        let projection = walker
            .project_term(predicate.node(), predicate.binders(), owner)
            .map_err(walk_failure)?;
        let parameters = predicate
            .binders()
            .iter()
            .filter_map(|binder| {
                projection
                    .local_slot(binder)
                    .map(|slot| (String::new(), slot))
            })
            .collect::<Vec<_>>();
        if projection.frame_slots() < predicate.slots() {
            return Err(fault("timed-predicate-projection-has-all-slots"));
        }
        Ok(BareStatePredicate::new(parameters, projection))
    }

    /// Read one admitted timed predicate into the shared semantic timed
    /// predicate representation.
    #[implements("FR-940-AC-39")]
    pub fn checked_timed_predicate(
        &self,
        expression: filament_exact::NodeKey,
        binders: Vec<filament_exact::NodeKey>,
        parameter_types: Vec<ValueType>,
        state_clause_owner: Option<(String, usize)>,
        type_declaration_owner: Option<String>,
    ) -> Result<PredicateEntry, BareSelectionFailure> {
        if binders.len() != parameter_types.len() {
            return Err(fault("timed-predicate-types-match-binders"));
        }
        let provisional = package_predicate_node(
            expression.clone(),
            binders.len(),
            binders.clone(),
            state_clause_owner.clone(),
            type_declaration_owner.clone(),
        );
        let projected = self.project_timed_predicate(&provisional)?;
        let mut parameters = Vec::with_capacity(binders.len());
        let mut runtime_binders = Vec::with_capacity(binders.len());
        for (binder, value_type) in binders.iter().zip(parameter_types) {
            let node = self
                .node_by_key(binder)?
                .ok_or_else(|| fault("timed-predicate-binder-is-admitted"))?;
            let name = group_member(&node.body, "name")
                .and_then(text)
                .ok_or_else(|| fault("timed-predicate-binder-has-a-name"))?
                .to_owned();
            projected
                .projection()
                .local_slot(binder)
                .ok_or_else(|| fault("timed-predicate-binder-has-a-runtime-slot"))?;
            // Preserve the admitted runtime parameter positions even when a
            // conjunct does not read self or one of its element bindings.
            parameters.push((name, value_type));
            runtime_binders.push(binder.clone());
        }
        let reads_self = binders
            .first()
            .and_then(|binder| projected.projection().local_slot(binder))
            .is_some_and(|slot| projected.projection().reads_local(slot));
        let runtime_slots = runtime_binders.len();
        let package = package_predicate_node(
            expression,
            runtime_slots,
            runtime_binders,
            state_clause_owner,
            type_declaration_owner,
        );
        Ok(package_predicate(parameters, package, reads_self))
    }

    /// Read each admitted timed model through its original time source,
    /// clock-place identities and shared provider clause tables. The error
    /// identifies an unread node; no partial tables are returned.
    #[implements("FR-940-AC-39")]
    #[implements("FR-940-AC-29")]
    #[implements("FR-940-AC-80")]
    #[implements("FR-940-AC-67")]
    #[cfg(any(test, feature = "test-support"))]
    pub fn direct_dense_tables(
        &self,
        state: &StateModel,
        operation_table: &OperationTable,
        roots: &[TimedModelNodes],
        keys: &fsl_package_base::wire_id::WireGraph,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<DenseTimedTables, BareTimedModelFailure> {
        self.direct_dense_tables_for_owner(state, operation_table, roots, keys, preparation, None)
    }

    #[implements("FR-1012-AC-18", "FR-940-AC-67")]
    fn join_selected_model_clock_places(
        &self,
        root: &TimedModelNodes,
        graph_nodes: &std::collections::BTreeMap<
            &CheckedNodeId,
            &filament_contract_model::CheckedSemanticNodeV2,
        >,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<(), BareTimedModelFailure> {
        use filament_contract_model::CheckedNodeOwner;

        let Some(types) = &self.model_clock_types else {
            return Ok(());
        };
        let pay = |preparation: &mut crate::input_preparation::InputPreparation<'_>, units| {
            preparation
                .work(units)
                .map_err(BareTimedModelFailure::Stopped)
        };
        for place in &root.clock_places {
            pay(preparation, 1)?;
            let (Some(crate::ClockPathStep::Field(name)), Some(original)) =
                (place.path.first(), place.resolved_path.first())
            else {
                continue;
            };
            let bad = || BareTimedModelFailure::Unread(place.metadata.node_id.clone());
            for object in types.objects() {
                pay(preparation, (original.declaring_type.len() as u128).saturating_add(1))?;
                if object.original_identity() != original.declaring_type.as_str() {
                    continue;
                }
                let mut declared = false;
                for field in object.declared_clock_fields() {
                    pay(preparation, (original.member_identity.len() as u128).saturating_add(1))?;
                    let (owner, member) = field.clock_place();
                    if member != original.member_identity.as_str() {
                        continue;
                    }
                    let Some(owner_node) = graph_nodes.get(owner) else {
                        return Err(bad());
                    };
                    pay(
                        preparation,
                        (original.declaring_type.len() as u128)
                            .saturating_add(name.len() as u128)
                            .saturating_add(1),
                    )?;
                    if !matches!(owner_node.owner.as_ref(), Some(CheckedNodeOwner::Model { node, .. })
                        if node.as_ref() == original.declaring_type.as_str())
                        || field.name() != name.as_str()
                    {
                        return Err(bad());
                    }
                    declared = true;
                    break;
                }
                if !declared {
                    // An ordinary data field can lead to a nested native
                    // clock. A direct clock place needs its own clock row.
                    let mut nested = false;
                    if place.path.len() > 1 {
                        for field in object.fields() {
                            pay(preparation, (original.member_identity.len() as u128).saturating_add(1))?;
                            if field.original_identity() == original.member_identity.as_str() {
                                nested = true;
                                break;
                            }
                        }
                    }
                    if !nested {
                        return Err(bad());
                    }
                }
                break;
            }
        }
        Ok(())
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    #[implements("FR-1012-AC-18")]
    pub(crate) fn direct_dense_tables_for_owner(
        &self,
        state: &StateModel,
        operation_table: &OperationTable,
        roots: &[TimedModelNodes],
        keys: &fsl_package_base::wire_id::WireGraph,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
        owner: Option<&crate::source_model_availability::UnavailableSourceModels<'_>>,
    ) -> Result<DenseTimedTables, BareTimedModelFailure> {
        preparation
            .work(1)
            .map_err(BareTimedModelFailure::Stopped)?;
        let Some(first) = roots.first().map(|root| &root.metadata.node_id) else {
            for node in &self.package().resolved_graph().nodes {
                preparation
                    .work(1)
                    .map_err(BareTimedModelFailure::Stopped)?;
                if matches!(
                    self.package().node_kind(&node.node_id),
                    Some(CheckedNodeKind::TimedModel(_))
                ) {
                    return Err(BareTimedModelFailure::Unread(node.node_id.clone()));
                }
            }
            return Ok((Vec::new(), Vec::new(), Vec::new()));
        };
        let failure = || BareTimedModelFailure::Unread(first.clone());
        for root in roots {
            preparation
                .work(1)
                .map_err(BareTimedModelFailure::Stopped)?;
            for guard in &root.guards {
                preparation
                    .work(1)
                    .map_err(BareTimedModelFailure::Stopped)?;
                for part in &guard.parts {
                    preparation
                        .work(1)
                        .map_err(BareTimedModelFailure::Stopped)?;
                    if !part.families.is_empty() {
                        preparation
                            .storage(1, std::mem::size_of::<CheckedNodeId>() as u128)
                            .map_err(BareTimedModelFailure::Stopped)?;
                        for _ in &guard.metadata.node_id.path {
                            preparation
                                .work(1)
                                .map_err(BareTimedModelFailure::Stopped)?;
                            preparation
                                .storage(
                                    1,
                                    std::mem::size_of::<
                                        filament_contract_model::CheckedNodePathSegment,
                                    >() as u128,
                                )
                                .map_err(BareTimedModelFailure::Stopped)?;
                        }
                        return Err(BareTimedModelFailure::GuardFamilies(
                            guard.metadata.node_id.clone(),
                        ));
                    }
                }
            }
        }
        let declarations = self
            .clock_declarations()
            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
        let state_clauses = self
            .state_clause_declarations()
            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
        let graph_nodes: std::collections::BTreeMap<_, _> = self
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let mut graph_ids_by_key = std::collections::BTreeMap::new();
        let mut clock_size_places = Vec::new();
        for node in graph_nodes.values() {
            let key = keys
                .try_key_native(&node.node_id, preparation)
                .map_err(|_| {
                    preparation
                        .first_stop()
                        .map(BareTimedModelFailure::Stopped)
                        .unwrap_or_else(&failure)
                })?;
            preparation
                .storage(
                    1,
                    std::mem::size_of::<(filament_exact::NodeKey, CheckedNodeId)>() as u128,
                )
                .map_err(BareTimedModelFailure::Stopped)?;
            graph_ids_by_key.insert(key, node.node_id.clone());
            let CheckedTerm::Application { operation, arguments, .. } = &node.body else {
                continue;
            };
            if operation.identity() != Some("filament.op.collection.size") {
                continue;
            }
            let [CheckedTerm::Reference { target: operand }] = arguments.as_slice() else {
                continue;
            };
            let Some(CheckedTerm::Application { operation, arguments, .. }) =
                graph_nodes.get(operand).map(|operand| &operand.body)
            else {
                continue;
            };
            if operation.identity() != Some("filament.op.option.slots") {
                continue;
            }
            preparation.work(1).map_err(BareTimedModelFailure::Stopped)?;
            let [CheckedTerm::Reference { target: template }, ..] = arguments.as_slice() else {
                return Err(failure());
            };
            let place = keys.try_key_native(template, preparation).map_err(|_| {
                preparation.first_stop().map(BareTimedModelFailure::Stopped).unwrap_or_else(&failure)
            })?;
            let bytes = std::mem::size_of::<NodeKey>();
            preparation.storage(1, bytes as u128).map_err(BareTimedModelFailure::Stopped)?;
            filament_exact::Reservation::reserve(preparation, bytes).map_err(|_| {
                preparation.first_stop().map(BareTimedModelFailure::Stopped).unwrap_or_else(&failure)
            })?;
            clock_size_places.try_reserve_exact(1).map_err(|source| {
                let original = fsl_package_base::wire_id::NativeWireGraphError::Allocation(source);
                BareTimedModelFailure::SourceInput(Box::new(
                    crate::input_preparation::InputPreparationFailure::from(original).into(),
                ))
            })?;
            clock_size_places.push(place);
        }
        let mut consumed = BTreeSet::new();
        let mut consumed_source_occurrences = tables::ConsumedSourceOccurrences::default();
        let mut selections = BTreeSet::new();
        let mut models = Vec::new();
        let mut sources = Vec::new();
        for (index, root) in roots.iter().enumerate() {
            preparation
                .work(1)
                .map_err(BareTimedModelFailure::Stopped)?;
            let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
            check_timed_model_owner(root, &roots[..index], preparation)?;
            let shared_region = if tables::has_shared_expressions(
                &root.source.metadata.occurrences,
                preparation,
            )? {
                let (region, ordinal) = tables::shared_time_source_region(
                    self.package().source_map(),
                    &root.metadata,
                    &root.source.metadata,
                    preparation,
                )?;
                if !consumed_source_occurrences.insert(
                    &root.source.metadata.node_id,
                    ordinal,
                    preparation,
                )? {
                    return Err(bad());
                }
                Some(region)
            } else {
                None
            };
            if let Some(owner) = owner {
                if owner.consume_if_unavailable(
                    root,
                    keys,
                    &mut consumed,
                    preparation,
                    shared_region.is_some(),
                )? {
                    continue;
                }
            }
            let model_node = keys.try_key_native(&root.model, preparation).map_err(|_| {
                preparation
                    .first_stop()
                    .map(BareTimedModelFailure::Stopped)
                    .unwrap_or_else(bad)
            })?;
            let model = state.direct_dense_model(&model_node).ok_or_else(bad)?;
            if !selections.insert(model.model().to_owned()) {
                return Err(bad());
            }
            let source = self.timed_source(
                root,
                &model,
                &model_node,
                state,
                operation_table,
                shared_region,
            )?;
            self.join_selected_model_clock_places(root, &graph_nodes, preparation)?;
            let (places, place_clocks, joined) =
                self.timed_places(root, &model, &declarations, &clock_size_places)?;
            let parameter_ranges =
                self.timed_parameter_ranges(root, &model, state, operation_table, &state_clauses)?;
            let clauses = clauses::TimedClauses {
                package: self,
                root,
                state,
                operation_table,
                model: &model,
                state_clauses: &state_clauses,
                place_clocks: &place_clocks,
                graph_nodes: &graph_nodes,
                graph_ids_by_key: &graph_ids_by_key,
            };
            let guards = clauses.guards()?;
            let resets = clauses.resets()?;
            let context = state
                .direct_dense_model_context(&model_node)
                .ok_or_else(bad)?;
            let invariants = clauses.invariants(&context)?;
            let (urgencies, urgency_nodes) = clauses.urgencies(&context)?;
            let consumed_model_nodes = std::iter::once(root.metadata.node_id.clone())
                .chain(std::iter::once(root.source.metadata.node_id.clone()))
                .chain(
                    root.resets
                        .iter()
                        .map(|reset| reset.metadata.node_id.clone()),
                )
                .chain(
                    root.guards
                        .iter()
                        .map(|guard| guard.metadata.node_id.clone()),
                )
                .chain(
                    root.invariants
                        .iter()
                        .map(|invariant| invariant.metadata.node_id.clone()),
                )
                .chain(
                    root.constraints
                        .iter()
                        .map(|constraint| constraint.metadata.node_id.clone()),
                )
                .chain(urgency_nodes)
                .chain(joined);
            for id in consumed_model_nodes {
                let shared_source = shared_region.is_some() && id == root.source.metadata.node_id;
                if !consumed.insert(id) && !shared_source {
                    return Err(bad());
                }
            }
            let model = model.with_package_places(places).ok_or_else(bad)?;
            let model = model
                .with_package_clock_parameters(&parameter_ranges)
                .ok_or_else(bad)?;
            models.push(
                model
                    .with_package_clauses(
                        guards
                            .into_iter()
                            .map(|entry| (entry.guard, entry.facts))
                            .collect(),
                        resets
                            .into_iter()
                            .map(|entry| (entry.resets, entry.facts))
                            .collect(),
                        invariants
                            .into_iter()
                            .map(|entry| (entry.invariant, entry.facts))
                            .collect(),
                    )
                    .ok_or_else(bad)?
                    .with_package_urgencies(urgencies)
                    .publish(),
            );
            sources.push(source);
        }
        for node in &self.package().resolved_graph().nodes {
            preparation
                .work(1)
                .map_err(BareTimedModelFailure::Stopped)?;
            if let Some(CheckedNodeKind::TimedModel(form)) = self.package().node_kind(&node.node_id)
            {
                if !consumed.contains(&node.node_id) {
                    return Err(BareTimedModelFailure::Unread(node.node_id.clone()));
                }
                if form == TimedModelForm::Source
                    && tables::has_shared_expressions(&node.occurrences, preparation)?
                {
                    for occurrence in &node.occurrences {
                        preparation
                            .work(1)
                            .map_err(BareTimedModelFailure::Stopped)?;
                        if occurrence.role == CheckedOccurrenceRole::Expression
                            && !consumed_source_occurrences.contains(
                                &node.node_id,
                                occurrence.ordinal,
                                preparation,
                            )?
                        {
                            return Err(BareTimedModelFailure::Unread(node.node_id.clone()));
                        }
                    }
                }
            }
        }
        Ok((models, sources, clock_size_places))
    }
}

fn package_rational(value: &str) -> Option<Rational> {
    let (numerator, denominator) = value.split_once('/')?;
    Rational::new(
        Integer::from_str(numerator).ok()?,
        Integer::from_str(denominator).ok()?,
    )
    .ok()
}
