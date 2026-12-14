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
use filament_contract_model::{CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, ValueForm};
use filament_exact::{Integer, Rational, ValueType};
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

mod parameters;
mod paths;
mod probability;

/// Whether a checked parameter's declared name is the receiver, `self`.
#[ix_trace_rs::string_edge]
fn is_self_name(name: &str) -> bool {
    name == "self"
}

/// Why one admitted dense timed model cannot be reconstructed.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum BareTimedModelFailure {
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

    #[implements("FR-940-AC-29", "FR-940-AC-39")]
    fn timed_model_nodes(&self) -> Vec<&CheckedNodeId> {
        self.package()
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| {
                matches!(
                    self.package().node_kind(&node.node_id),
                    Some(CheckedNodeKind::TimedModel(_))
                )
            })
            .map(|node| &node.node_id)
            .collect()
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

    /// Read every timed node into dense delay tables. Only a source-owned
    /// base Time dimension, direct non-affine unit and required clock places
    /// outside collection slots are supported. The error identifies an
    /// unread timed node; no partially reconstructed tables are returned.
    #[implements("FR-940-AC-39")]
    #[implements("FR-940-AC-29")]
    pub fn direct_dense_tables(
        &self,
        state: &StateModel,
        operation_table: &OperationTable,
    ) -> Result<
        (
            Vec<(ProviderTimedModel, TimedModelFacts)>,
            Vec<ModelTimeSource>,
        ),
        BareTimedModelFailure,
    > {
        let timed = self.timed_model_nodes();
        let Some(first) = timed.first() else {
            return Ok((Vec::new(), Vec::new()));
        };
        let failure = || BareTimedModelFailure::Unread((*first).clone());
        let roots = TimedModelNodes::from_admitted(self.package()).map_err(|_| failure())?;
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
        let graph_ids_by_key: std::collections::BTreeMap<_, _> = graph_nodes
            .values()
            .filter_map(|node| {
                self.node_key(&node.node_id)
                    .map(|key| (key, node.node_id.clone()))
            })
            .collect();
        let mut consumed = BTreeSet::new();
        let mut selections = BTreeSet::new();
        let mut models = Vec::new();
        let mut sources = Vec::new();
        for root in roots {
            let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
            let model_node = self.node_key(&root.model).ok_or_else(bad)?;
            let model = state.direct_dense_model(&model_node).ok_or_else(bad)?;
            if !selections.insert(model.model().to_owned()) {
                return Err(bad());
            }
            let unit_node = self.node_key(&root.source.unit).ok_or_else(bad)?;
            let time_dimension = self.node_key(&root.time_dimension).ok_or_else(bad)?;
            let (unit, nominal_nodes) = self
                .units
                .direct_time_nodes(self.package(), &unit_node, &time_dimension)
                .ok_or_else(bad)?;
            let mut regions = self
                .package()
                .source_map()
                .iter()
                .filter(|entry| {
                    entry.node_id == root.source.metadata.node_id
                        && entry.role == CheckedOccurrenceRole::Expression
                })
                .flat_map(|entry| &entry.regions);
            let region = regions.next().ok_or_else(bad)?;
            if regions.next().is_some() {
                return Err(bad());
            }
            let region = crate::read::source_region(region).map_err(|_| bad())?;
            let Some(filament_contract_model::CheckedNodeOwner::Source {
                authority,
                identity,
            }) = root.metadata.owner.as_ref()
            else {
                return Err(bad());
            };
            if region.source().authority() != authority.as_ref()
                || region.source().identity() != identity.as_ref()
            {
                return Err(bad());
            }
            let (source_kind, tick_key, tick_anchor) = match root.source.kind {
                CheckedTimeSourceKind::Dense => (TimeSourceKind::Dense, None, None),
                CheckedTimeSourceKind::Tick => {
                    if root.source.model.as_ref() != Some(&root.model) {
                        return Err(bad());
                    }
                    let anchor = root.source.operation.as_ref().ok_or_else(bad)?;
                    let (declaring, name) = self.operation_anchor(anchor).ok_or_else(bad)?;
                    let operation = fsl_semantics::source::package_probabilistic_operation(
                        state,
                        operation_table,
                        &self.node_key(declaring).ok_or_else(bad)?,
                        &name,
                    )
                    .map_err(BareTimedModelFailure::Operation)?;
                    if operation.model() != model.model() {
                        return Err(bad());
                    }
                    let period = package_rational(root.source.period.as_deref().ok_or_else(bad)?)
                        .ok_or_else(bad)?;
                    (
                        TimeSourceKind::Tick {
                            operation: operation.key().node.clone(),
                            period,
                        },
                        Some(operation.key().clone()),
                        Some(self.node_key(anchor).ok_or_else(bad)?),
                    )
                }
            };
            let source = ModelTimeSource {
                model: model.model().to_owned(),
                model_node: model_node.clone(),
                span: fsl_foundation::Span {
                    start: usize::try_from(region.start()).map_err(|_| bad())?,
                    end: usize::try_from(region.end()).map_err(|_| bad())?,
                },
                declared_in: Some(region.source().clone()),
                tick_operation_key: tick_key,
                tick_operation_span: None,
                tick_operation_anchor: tick_anchor,
                source: source_kind,
                unit,
                unit_node,
                time_dimension,
                nominal_nodes,
            };
            let mut places = Vec::new();
            let mut place_clocks = std::collections::BTreeMap::new();
            let mut joined = BTreeSet::new();
            for clock in model.clocks() {
                let template = declarations
                    .source()
                    .clock_template_rows(clock.path(), clock.resolved_path())
                    .map_err(|_| bad())?;
                let origin = declarations
                    .source()
                    .clock_origin_rows(clock.path(), clock.resolved_path())
                    .map_err(|_| bad())?;
                let mut matching = Vec::new();
                for place in &root.clock_places {
                    if place.model != root.model {
                        return Err(BareTimedModelFailure::Unread(
                            place.metadata.node_id.clone(),
                        ));
                    }
                    if declarations.clock_template(place).map_err(|_| bad())? == template
                        && declarations.clock_origin(place).map_err(|_| bad())? == origin
                    {
                        matching.push(place);
                    }
                }
                let [place] = matching.as_slice() else {
                    return Err(bad());
                };
                if !joined.insert(place.metadata.node_id.clone()) {
                    return Err(bad());
                }
                places.push(self.node_key(&place.metadata.node_id).ok_or_else(bad)?);
                place_clocks.insert(
                    place.metadata.node_id.clone(),
                    ClockId::from_index(places.len() - 1),
                );
            }
            if joined.len() != root.clock_places.len() {
                return Err(bad());
            }
            let parameter_ranges =
                self.timed_parameter_ranges(&root, &model, state, operation_table, &state_clauses)?;
            let constraint = |id: &CheckedNodeId, expected_operation: Option<&CheckedNodeId>| {
                let checked = root
                    .constraints
                    .iter()
                    .find(|constraint| &constraint.metadata.node_id == id)
                    .ok_or_else(bad)?;
                let comparison = match checked.comparison {
                    ClockComparison::Lt => ClockOp::Less,
                    ClockComparison::Le => ClockOp::LessOrEqual,
                    ClockComparison::Eq => ClockOp::Equal,
                    ClockComparison::Ge => ClockOp::GreaterOrEqual,
                    ClockComparison::Gt => ClockOp::Greater,
                };
                let bound = package_rational(&checked.bound).ok_or_else(bad)?;
                let origin = self.node_key(&checked.metadata.node_id).ok_or_else(bad)?;
                if let CheckedConstraintTarget::Parameter {
                    operation,
                    parameter,
                } = &checked.target
                {
                    if expected_operation != Some(operation) {
                        return Err(bad());
                    }
                    let position = self.timed_clock_parameter(
                        operation,
                        parameter,
                        state,
                        operation_table,
                        model.model(),
                    )?;
                    return Ok(package_parameter_constraint(
                        position, comparison, bound, origin,
                    ));
                }
                let CheckedConstraintTarget::Place {
                    place,
                    owner,
                    slots,
                } = &checked.target
                else {
                    return Err(bad());
                };
                let via = self
                    .timed_owner_path(owner)
                    .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?
                    .ok_or_else(bad)?;
                let slots = self
                    .timed_slot_values(slots)
                    .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?
                    .ok_or_else(bad)?;
                let clock = *place_clocks.get(place).ok_or_else(bad)?;
                Ok(package_constraint(
                    clock,
                    via,
                    slots
                        .into_iter()
                        .map(filament_checked::model::timed::ClockSlotRef::Held)
                        .collect(),
                    None,
                    comparison,
                    bound,
                    origin,
                    None,
                ))
            };
            let operation = |anchor: &CheckedNodeId,
                             observation: Observation|
             -> Result<
                (
                    ClauseOperation,
                    usize,
                    String,
                    filament_exact::EffectiveId,
                    filament_exact::NodeKey,
                ),
                BareTimedModelFailure,
            > {
                let frame = self
                    .protocol_operation(anchor)
                    .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
                let matching = state_clauses
                    .iter()
                    .enumerate()
                    .filter(|(_, clause)| {
                        clause.operation.as_ref().is_some_and(|operation| {
                            operation.declaring == frame.declaring
                                && operation.operation == frame.operation
                        }) && clause.observation == observation
                    })
                    .collect::<Vec<_>>();
                // S4 already composes an operation's timed clauses into its
                // guard/reset nodes. The declaration supplies its context and
                // display owner; it is not a second composition decision.
                let Some((index, clause)) = matching.first() else {
                    return Err(bad());
                };
                if matching
                    .iter()
                    .any(|(_, other)| other.context != clause.context)
                {
                    return Err(bad());
                }
                let declaration = operation_table
                    .declared_by(frame.declaring.clone())
                    .iter()
                    .find(|declaration| declaration.name() == frame.operation)
                    .cloned()
                    .ok_or_else(bad)?;
                Ok((
                    package_clause_operation(frame.declaring, declaration),
                    *index,
                    clause.name.clone(),
                    clause.context.clone(),
                    clause.identity.clone(),
                ))
            };
            let mut guards = Vec::new();
            for guard in &root.guards {
                if guard.point_anchor.is_some() {
                    return Err(bad());
                }
                let (operation, index, clause, context, clause_node) =
                    operation(&guard.operation, Observation::Pre)?;
                let mut parts = Vec::with_capacity(guard.parts.len());
                for part in &guard.parts {
                    if !part.binders.is_empty() || part.quantifier.is_some() {
                        return Err(bad());
                    }
                    let predicate = self.node_key(&part.predicate).ok_or_else(bad)?;
                    let state_clause = self
                        .project_state_clause(&clause_node, &clause)
                        .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
                    let predicate_owner = (clause.clone(), state_clause.owner_index());
                    let predicate_node = graph_nodes.get(&part.predicate).ok_or_else(bad)?;
                    let mut pending = predicate_node
                        .body
                        .reference_targets()
                        .into_iter()
                        .cloned()
                        .collect::<Vec<_>>();
                    let mut visited = BTreeSet::new();
                    let mut predicate_binders = Vec::new();
                    while let Some(reference) = pending.pop() {
                        if !visited.insert(reference.clone()) {
                            continue;
                        }
                        if self.package().node_kind(&reference)
                            == Some(CheckedNodeKind::Value(ValueForm::Parameter))
                        {
                            let node = graph_nodes.get(&reference).ok_or_else(bad)?;
                            let level = group_member(&node.body, "level")
                                .and_then(crate::protocol_view::integer)
                                .ok_or_else(bad)?;
                            predicate_binders.push((level, reference));
                            continue;
                        }
                        if let Some(node) = graph_nodes.get(&reference) {
                            pending.extend(node.body.reference_targets().into_iter().cloned());
                        }
                    }
                    let has_self = predicate_binders.iter().any(|(level, binder)| {
                        *level == 0
                            && graph_nodes
                                .get(binder)
                                .and_then(|node| group_member(&node.body, "name"))
                                .and_then(text)
                                == Some("self")
                    });
                    if !has_self {
                        if let Some(source_self) = state_clause
                            .binders()
                            .first()
                            .and_then(|key| graph_ids_by_key.get(key))
                        {
                            let node = graph_nodes.get(source_self).ok_or_else(bad)?;
                            let level = group_member(&node.body, "level")
                                .and_then(crate::protocol_view::integer)
                                .ok_or_else(bad)?;
                            if level != 0
                                || group_member(&node.body, "name").and_then(text) != Some("self")
                            {
                                return Err(bad());
                            }
                            predicate_binders.push((level, source_self.clone()));
                        }
                    }
                    predicate_binders.sort_by_key(|(level, _)| *level);
                    if predicate_binders
                        .windows(2)
                        .any(|pair| pair[0].0 == pair[1].0)
                    {
                        return Err(bad());
                    }
                    let predicate_binder_ids = predicate_binders
                        .into_iter()
                        .map(|(_, binder)| binder)
                        .collect::<Vec<_>>();
                    let predicate_binders = predicate_binder_ids
                        .iter()
                        .map(|binder| self.node_key(binder).ok_or_else(bad))
                        .collect::<Result<Vec<_>, _>>()?;
                    let parameter_types = predicate_binder_ids
                        .iter()
                        .map(|binder| {
                            self.protocol_parameter_type(binder)
                                .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let data = self
                        .checked_timed_predicate(
                            predicate,
                            predicate_binders,
                            parameter_types,
                            Some(predicate_owner),
                            None,
                        )
                        .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
                    let clocks = part
                        .constraints
                        .iter()
                        .map(|id| constraint(id, Some(&guard.operation)))
                        .collect::<Result<Vec<_>, _>>()?;
                    let part = package_part(
                        Some(data),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        false,
                        clocks,
                    )
                    .ok_or_else(bad)?;
                    parts.push(part);
                }
                guards.push(
                    package_guard(
                        clause,
                        operation,
                        parts,
                        index,
                        context,
                        self.node_key(&guard.metadata.node_id).ok_or_else(bad)?,
                        None,
                    )
                    .ok_or_else(bad)?,
                );
            }
            let mut resets = Vec::new();
            for reset in &root.resets {
                if reset.point_anchor.is_some() {
                    return Err(bad());
                }
                let (operation, index, clause, context, _clause_node) =
                    operation(&reset.operation, Observation::Post)?;
                let value = package_rational(&reset.value).ok_or_else(bad)?;
                let reset_origin = self.node_key(&reset.metadata.node_id).ok_or_else(bad)?;
                let reset = if let CheckedResetTarget::Parameter { parameter } = &reset.target {
                    let position = self.timed_clock_parameter(
                        &reset.operation,
                        parameter,
                        state,
                        operation_table,
                        model.model(),
                    )?;
                    package_parameter_reset(position, value, reset_origin.clone())
                } else {
                    let CheckedResetTarget::Place {
                        place,
                        owner,
                        slots,
                        binders,
                        condition,
                    } = &reset.target
                    else {
                        return Err(bad());
                    };
                    if !binders.is_empty()
                        || !self.timed_condition_is_true(condition).map_err(|failure| {
                            BareTimedModelFailure::Selection(Box::new(failure))
                        })?
                        || self
                            .timed_owner_path(owner)
                            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?
                            .is_none_or(|path| !path.is_empty())
                    {
                        return Err(bad());
                    }
                    let slots = self
                        .timed_slot_values(slots)
                        .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?
                        .ok_or_else(bad)?;
                    let clock = *place_clocks.get(place).ok_or_else(bad)?;
                    package_reset(clock, value, reset_origin.clone(), None, slots)
                };
                resets.push(
                    package_resets(
                        clause,
                        operation,
                        vec![reset],
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        index,
                        context,
                        reset_origin,
                        None,
                    )
                    .ok_or_else(bad)?,
                );
            }
            let mut invariants = Vec::new();
            let invariant_context = state
                .direct_dense_model_context(&model_node)
                .ok_or_else(bad)?;
            for invariant in &root.invariants {
                if !invariant.binders.is_empty() {
                    return Err(bad());
                }
                let context = invariant_context.clone();
                let data = self
                    .timed_self_predicate(&invariant.predicate, &context)
                    .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
                let bounds = invariant
                    .bounds
                    .iter()
                    .map(|id| constraint(id, None))
                    .collect::<Result<Vec<_>, _>>()?;
                let alternative = package_alternative(Vec::new(), data);
                invariants.push(
                    package_invariant(
                        context,
                        vec![alternative],
                        bounds,
                        Vec::new(),
                        self.node_key(&invariant.metadata.node_id).ok_or_else(bad)?,
                    )
                    .ok_or_else(bad)?,
                );
            }
            let mut urgencies = Vec::new();
            let mut urgency_nodes = Vec::new();
            for urgency in &root.urgencies {
                let metadata = match urgency {
                    crate::UrgencyNode::When { metadata, .. }
                    | crate::UrgencyNode::Operation { metadata, .. } => metadata,
                };
                let region = self
                    .package()
                    .source_map()
                    .iter()
                    .find(|entry| {
                        entry.node_id == metadata.node_id
                            && entry.role == CheckedOccurrenceRole::Expression
                    })
                    .and_then(|entry| entry.regions.first())
                    .ok_or_else(bad)?;
                let span = fsl_foundation::Span {
                    start: usize::try_from(region.start).map_err(|_| bad())?,
                    end: usize::try_from(region.end).map_err(|_| bad())?,
                };
                let projected = match urgency {
                    crate::UrgencyNode::When { predicate, .. } => {
                        let data = self
                            .timed_self_predicate(predicate, &invariant_context)
                            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
                        fsl_semantics::source::package_urgency_when(
                            "urgent when".to_owned(),
                            invariant_context.clone(),
                            vec![package_alternative(Vec::new(), data)],
                            span,
                        )
                    }
                    crate::UrgencyNode::Operation {
                        model: selected,
                        operation_name,
                        ..
                    } => {
                        if selected != &root.model {
                            return Err(bad());
                        }
                        let context = invariant_context.original();
                        let operation = state
                            .operation_declaration(
                                &filament_checked::key::DeclarationKey {
                                    package: context.package().to_owned(),
                                    node: context.node().to_owned(),
                                },
                                operation_name,
                            )
                            .ok_or_else(bad)?;
                        fsl_semantics::source::package_urgency_operation(
                            "urgent operation".to_owned(),
                            operation.key.clone(),
                            operation_name.clone(),
                            span,
                        )
                    }
                };
                urgencies.push(projected);
                urgency_nodes.push(metadata.node_id.clone());
            }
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
                if !consumed.insert(id) {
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
        if let Some(node) = timed.iter().find(|node| !consumed.contains(**node)) {
            return Err(BareTimedModelFailure::Unread((*node).clone()));
        }
        Ok((models, sources))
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
