// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clause projection over one selected timed model and its shared indexes.

use super::*;
use crate::bare_term::BareStateClauseDeclaration;
use filament_checked::model::timed::{CheckedUrgency, ClockElementBinding};
use filament_contract_model::{CheckedSemanticNodeV2, CheckedTerm, StateForm};
use fsl_semantics::source::UrgencyFacts;
use fsl_semantics::source::{
    ConstraintEntry, GuardEntry, InvariantEntry, ResetsEntry, TimedModelDraft,
};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

type OperationSite = (
    ClauseOperation,
    usize,
    String,
    filament_exact::EffectiveId,
    filament_exact::NodeKey,
);

type TimedUrgencyRows = (Vec<(CheckedUrgency, UrgencyFacts)>, Vec<CheckedNodeId>);

pub(super) struct TimedClauses<'a, 'p> {
    pub(super) package: &'a BarePackage<'p>,
    pub(super) root: &'a TimedModelNodes,
    pub(super) state: &'a StateModel,
    pub(super) operation_table: &'a OperationTable,
    pub(super) model: &'a TimedModelDraft,
    pub(super) state_clauses: &'a [BareStateClauseDeclaration],
    pub(super) place_clocks: &'a BTreeMap<CheckedNodeId, ClockId>,
    pub(super) graph_nodes: &'a BTreeMap<&'a CheckedNodeId, &'a CheckedSemanticNodeV2>,
    pub(super) graph_ids_by_key: &'a BTreeMap<filament_exact::NodeKey, CheckedNodeId>,
    /// The caller's exact-value bounds for the read.
    pub(super) value_bounds: &'a filament_exact::Bounds,
    /// The caller's storage owner for the read.
    pub(super) storage: &'a filament_exact::StorageBudget,
}
impl TimedClauses<'_, '_> {
    /// The original clause's receiver and source index. A literal-selected
    /// clock part already owns its exact data predicate, and the dense data
    /// declarations needed to project the whole clause arrive later.
    #[implements("FR-230-AC-69", "FR-940-AC-39")]
    fn predicate_site(
        &self,
        clause_node: &filament_exact::NodeKey,
        clause: &str,
        literal_slots: bool,
    ) -> Result<(usize, Option<&CheckedNodeId>), BareTimedModelFailure> {
        if !literal_slots {
            let original = self
                .package
                .project_state_clause(clause_node, clause, self.value_bounds, self.storage)
                .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
            let receiver = original
                .binders()
                .first()
                .and_then(|key| self.graph_ids_by_key.get(key));
            return Ok((original.owner_index(), receiver));
        }
        let bad = || BareTimedModelFailure::Unread(self.root.metadata.node_id.clone());
        let identity = self.graph_ids_by_key.get(clause_node).ok_or_else(bad)?;
        let declaration = self.graph_nodes.get(identity).ok_or_else(bad)?;
        let CheckedTerm::Application { arguments, .. } = &declaration.body else {
            return Err(bad());
        };
        let [CheckedTerm::Aggregate { members, .. }, ..] = arguments.as_slice() else {
            return Err(bad());
        };
        let Some(CheckedTerm::Reference { target: receiver }) = members.first() else {
            return Err(bad());
        };
        let index = crate::bare_term::declaration_index(
            self.package.package(),
            identity,
            StateForm::StateClause.as_wire(),
        )
        .map_err(|original| {
            BareTimedModelFailure::SourceInput(Box::new(
                crate::input_preparation::InputPreparationFailure::from(original).into(),
            ))
        })?
        .ok_or_else(bad)?;
        Ok((index, Some(receiver)))
    }

    #[implements("FR-940-AC-6", "FR-940-AC-39")]
    fn constraint(
        &self,
        id: &CheckedNodeId,
        expected_operation: Option<&CheckedNodeId>,
        bindings: &BTreeMap<CheckedNodeId, ClockElementBinding>,
    ) -> Result<ConstraintEntry, BareTimedModelFailure> {
        let state = self.state;
        let operation_table = self.operation_table;
        let model = self.model;
        let place_clocks = self.place_clocks;
        let package = self.package;
        let root = self.root;
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());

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
        let bound = package_rational(&checked.bound, self.value_bounds, self.storage)
            .map_err(BareTimedModelFailure::Stopped)?
            .ok_or_else(bad)?;
        let origin = package
            .node_key(&checked.metadata.node_id, self.value_bounds, self.storage)
            .map_err(BareTimedModelFailure::Stopped)?
            .ok_or_else(bad)?;
        if let CheckedConstraintTarget::Parameter {
            operation,
            parameter,
        } = &checked.target
        {
            if expected_operation != Some(operation) {
                return Err(bad());
            }
            let position = package.timed_clock_parameter(
                operation,
                parameter,
                ModelTables {
                    state,
                    operations: operation_table,
                },
                model.model(),
                self.value_bounds,
                self.storage,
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
        let via = package
            .timed_owner_path(owner, self.value_bounds, self.storage)
            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?
            .ok_or_else(bad)?;
        let (slots, binding) = package
            .timed_bound_slots(slots, bindings, self.value_bounds, self.storage)
            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
        let clock = *place_clocks.get(place).ok_or_else(bad)?;
        Ok(package_constraint(
            clock, via, slots, binding, comparison, bound, origin, None,
        ))
    }

    #[implements("FR-940-AC-6", "FR-940-AC-39")]
    fn operation(
        &self,
        anchor: &CheckedNodeId,
        observation: Observation,
    ) -> Result<OperationSite, BareTimedModelFailure> {
        let operation_table = self.operation_table;
        let package = self.package;
        let root = self.root;
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let state_clauses = self.state_clauses;

        let frame = package
            .protocol_operation(anchor, self.value_bounds, self.storage)
            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
        let matching = state_clauses
            .iter()
            .enumerate()
            .filter(|(_, clause)| {
                clause.operation.as_ref().is_some_and(|operation| {
                    operation.declaring == frame.declaring && operation.operation == frame.operation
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
            .ok_or_else(bad)?
            .checked_copy(self.value_bounds, self.storage)
            .map_err(BareTimedModelFailure::Stopped)?;
        Ok((
            package_clause_operation(frame.declaring, declaration),
            *index,
            clause.name.clone(),
            clause.context.clone(),
            clause.identity.clone(),
        ))
    }

    #[implements("FR-940-AC-6", "FR-940-AC-39")]
    #[implements("FR-231-AC-5", "FR-953-AC-2", "FR-940-AC-86")]
    fn predicate(
        &self,
        expression: &CheckedNodeId,
        clause_node: &filament_exact::NodeKey,
        clause: &str,
        literal_slots: bool,
    ) -> Result<PredicateEntry, BareTimedModelFailure> {
        let package = self.package;
        let root = self.root;
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let graph_nodes = self.graph_nodes;
        let predicate = package
            .node_key(expression, self.value_bounds, self.storage)
            .map_err(BareTimedModelFailure::Stopped)?
            .ok_or_else(bad)?;
        let (index, source_self) = self.predicate_site(clause_node, clause, literal_slots)?;
        let predicate_owner = (clause.to_owned(), index);
        if !graph_nodes.contains_key(expression) {
            return Err(bad());
        }
        // A Boolean argument can be the whole data predicate of a clock guard.
        // Only free parameters are supplied by the operation. In particular,
        // a presence quantifier binds its own slot selector.
        let mut free = BTreeSet::new();
        crate::introduced_binders::reach_term(
            &|id| graph_nodes.get(id).copied(),
            &CheckedTerm::Reference {
                target: expression.clone(),
            },
            None,
            &mut |node| {
                free.insert(&node.node_id);
            },
            self.value_bounds,
            self.storage,
        )
        .map_err(BareTimedModelFailure::Stopped)?;
        let mut predicate_binders = Vec::new();
        for reference in free {
            let node = graph_nodes.get(reference).ok_or_else(bad)?;
            let level = group_member(&node.body, "level")
                .and_then(crate::protocol_view::integer)
                .ok_or_else(bad)?;
            predicate_binders.push((level, reference.clone()));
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
            if let Some(source_self) = source_self {
                let node = graph_nodes.get(source_self).ok_or_else(bad)?;
                let level = group_member(&node.body, "level")
                    .and_then(crate::protocol_view::integer)
                    .ok_or_else(bad)?;
                if level != 0 || group_member(&node.body, "name").and_then(text) != Some("self") {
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
            .map(|binder| {
                package
                    .node_key(binder, self.value_bounds, self.storage)
                    .map_err(BareTimedModelFailure::Stopped)?
                    .ok_or_else(bad)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let parameter_types = predicate_binder_ids
            .iter()
            .map(|binder| {
                package
                    .protocol_parameter_type(binder, self.value_bounds, self.storage)
                    .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let data = package
            .checked_timed_predicate(
                predicate,
                predicate_binders,
                parameter_types,
                Some(predicate_owner),
                self.value_bounds,
                self.storage,
            )
            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
        Ok(data)
    }

    #[implements("FR-940-AC-6", "FR-940-AC-39", "FR-230-AC-70")]
    pub(super) fn guards(&self) -> Result<Vec<GuardEntry>, BareTimedModelFailure> {
        let package = self.package;
        let root = self.root;
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let mut guards = Vec::new();
        for guard in &root.guards {
            if guard.point_anchor.is_some() {
                return Err(bad());
            }
            let (operation, index, clause, context, clause_node) =
                self.operation(&guard.operation, Observation::Pre)?;
            let mut parts = Vec::with_capacity(guard.parts.len());
            for part in &guard.parts {
                let bindings = match part.quantifier {
                    None if part.binders.is_empty() => BTreeMap::new(),
                    None => return Err(bad()),
                    Some(_) => {
                        if !package
                            .timed_condition_is_true(
                                &part.predicate,
                                self.value_bounds,
                                self.storage,
                            )
                            .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?
                        {
                            return Err(bad());
                        }
                        let bindings = package.timed_family_binders(
                            root,
                            &part.binders,
                            &part.constraints,
                            self.value_bounds,
                            self.storage,
                        )?;
                        if bindings.len() != 1 {
                            return Err(bad());
                        }
                        bindings
                    }
                };
                let data = if part.quantifier.is_some() {
                    None
                } else {
                    let literal_slots = root.constraints.iter().any(|constraint| {
                        part.constraints.contains(&constraint.metadata.node_id)
                            && matches!(&constraint.target, CheckedConstraintTarget::Place { slots, .. } if !slots.is_empty())
                    });
                    Some(self.predicate(&part.predicate, &clause_node, &clause, literal_slots)?)
                };
                let clocks = part
                    .constraints
                    .iter()
                    .map(|id| self.constraint(id, Some(&guard.operation), &bindings))
                    .collect::<Result<Vec<_>, _>>()?;
                let child = package_part(
                    data,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    bindings.values().cloned().collect(),
                    false,
                    clocks,
                )
                .ok_or_else(bad)?;
                let projected = match part.quantifier {
                    None => child,
                    Some(quantifier) => {
                        let binding = bindings.values().next().ok_or_else(bad)?;
                        fsl_semantics::source::package_family_part(
                            binding.path().to_vec(),
                            quantifier == crate::CheckedGuardQuantifier::Each,
                            child,
                        )
                    }
                };
                parts.push(projected);
            }
            guards.push(
                package_guard(
                    clause,
                    operation,
                    parts,
                    index,
                    context,
                    package
                        .node_key(&guard.metadata.node_id, self.value_bounds, self.storage)
                        .map_err(BareTimedModelFailure::Stopped)?
                        .ok_or_else(bad)?,
                    None,
                )
                .ok_or_else(bad)?,
            );
        }
        Ok(guards)
    }

    #[implements("FR-940-AC-6", "FR-940-AC-39")]
    pub(super) fn resets(&self) -> Result<Vec<ResetsEntry>, BareTimedModelFailure> {
        let state = self.state;
        let operation_table = self.operation_table;
        let model = self.model;
        let place_clocks = self.place_clocks;
        let package = self.package;
        let root = self.root;
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let mut resets = Vec::new();
        for reset in &root.resets {
            if reset.point_anchor.is_some() {
                return Err(bad());
            }
            let (operation, index, clause, context, _clause_node) =
                self.operation(&reset.operation, Observation::Post)?;
            let value = package_rational(&reset.value, self.value_bounds, self.storage)
                .map_err(BareTimedModelFailure::Stopped)?
                .ok_or_else(bad)?;
            let reset_origin = package
                .node_key(&reset.metadata.node_id, self.value_bounds, self.storage)
                .map_err(BareTimedModelFailure::Stopped)?
                .ok_or_else(bad)?;
            let reset = if let CheckedResetTarget::Parameter { parameter } = &reset.target {
                let position = package.timed_clock_parameter(
                    &reset.operation,
                    parameter,
                    ModelTables {
                        state,
                        operations: operation_table,
                    },
                    model.model(),
                    self.value_bounds,
                    self.storage,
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
                    || !package
                        .timed_condition_is_true(condition, self.value_bounds, self.storage)
                        .map_err(|failure| BareTimedModelFailure::Selection(Box::new(failure)))?
                    || package
                        .timed_owner_path(owner, self.value_bounds, self.storage)
                        .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?
                        .is_none_or(|path| !path.is_empty())
                {
                    return Err(bad());
                }
                let slots = package
                    .timed_slot_values(slots, self.value_bounds, self.storage)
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
        Ok(resets)
    }

    #[implements("FR-940-AC-6", "FR-940-AC-39")]
    #[implements("FR-230-AC-56")]
    pub(super) fn invariants(
        &self,
        invariant_context: &filament_exact::EffectiveId,
    ) -> Result<Vec<InvariantEntry>, BareTimedModelFailure> {
        let package = self.package;
        let root = self.root;
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let mut invariants = Vec::new();
        for invariant in &root.invariants {
            let bindings = package.timed_family_binders(
                root,
                &invariant.binders,
                &invariant.bounds,
                self.value_bounds,
                self.storage,
            )?;
            let context = invariant_context.clone();
            let data = package
                .timed_self_predicate(
                    &invariant.predicate,
                    &context,
                    self.value_bounds,
                    self.storage,
                )
                .map_err(|error| BareTimedModelFailure::Selection(Box::new(error)))?;
            let bounds = invariant
                .bounds
                .iter()
                .map(|id| self.constraint(id, None, &bindings))
                .collect::<Result<Vec<_>, _>>()?;
            let alternative = package_alternative(Vec::new(), data);
            invariants.push(
                package_invariant(
                    context,
                    vec![alternative],
                    bounds,
                    invariant
                        .binders
                        .iter()
                        .map(|binder| bindings[binder].clone())
                        .collect(),
                    package
                        .node_key(&invariant.metadata.node_id, self.value_bounds, self.storage)
                        .map_err(BareTimedModelFailure::Stopped)?
                        .ok_or_else(bad)?,
                )
                .ok_or_else(bad)?,
            );
        }
        Ok(invariants)
    }

    #[implements("FR-940-AC-6", "FR-940-AC-39")]
    pub(super) fn urgencies(
        &self,
        invariant_context: &filament_exact::EffectiveId,
    ) -> Result<TimedUrgencyRows, BareTimedModelFailure> {
        let state = self.state;
        let package = self.package;
        let root = self.root;
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let mut urgencies = Vec::new();
        let mut urgency_nodes = Vec::new();
        for urgency in &root.urgencies {
            let metadata = match urgency {
                crate::UrgencyNode::When { metadata, .. }
                | crate::UrgencyNode::Operation { metadata, .. } => metadata,
            };
            let region = package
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
                    let data = package
                        .timed_self_predicate(
                            predicate,
                            invariant_context,
                            self.value_bounds,
                            self.storage,
                        )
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
        Ok((urgencies, urgency_nodes))
    }
}
