// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stage functions of `PackageDeclarations::check_retaining_protocols`, split at
//! the function's own stage comments (QSL-4184).

use super::lowering::{
    hybrid_location, temporal_location, terminal_location, HybridSite, OperationBinding,
    TemporalSite, TerminalSite,
};
use super::*;
use filament_checked::model::temporal::TimeSourceKind;

pub(super) mod admission;
pub(super) mod claim_drafts;
pub(super) mod clauses;
mod cx;
pub(super) mod environment;
pub(super) mod functions;
mod graph_parts;
pub(super) mod lowering;
pub(super) mod protocols;
pub(super) use cx::{Cx, Late};
use filament_exact::ScalarLimits;

/// What the pass does once a protocol declaration's own checks refuse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ProtocolRefusals {
    /// End the check after the refinements and report the refusals found so
    /// far, since the later stages would only add consequences of the
    /// refusal (an unkeyed reference to the protocol, a work budget it
    /// already spent).
    StopAfterRefinements,
    /// Run the later stages past the refused protocol, so the other
    /// protocols keep their results (FR-383).
    KeepIndependent(StateClauseRefusals),
}

/// What the pass does when the only refusals ahead of the protocol clauses
/// are refused state clauses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StateClauseRefusals {
    /// End the check with them.
    Refuse,
    /// Keep them on the unit and check the protocol clauses anyway.
    KeepOnUnit,
}

/// What a check was asked to do. Every stage reads it; none changes it.
pub(super) struct CheckRun<'a> {
    pub(super) mode: CheckMode,
    pub(super) limits: CheckingLimits,
    pub(super) cancel: Cancel,
    pub(super) reward_evaluator: &'a dyn RewardEvaluator,
    pub(super) policy: ProtocolRefusals,
}

impl CheckRun<'_> {
    /// The limits of the checking stage's work meter.
    pub(super) fn meter_limits(&self) -> ScalarLimits {
        ScalarLimits {
            work_units: self.limits.work_budget(),
            integer_bits: self.limits.rational_bits(),
            ..family::SCALAR_LIMITS_UNLIMITED
        }
    }
}

/// The work, node and diagnostic accounting the typing stages draw on. The
/// Functions stage opens it; later stages charge the same one.
pub(super) struct Budget {
    /// The checking stage's work meter.
    pub(super) contract_meter: filament_exact::Meter,
    pub(super) contract_limits: crate::family::FamilyContractStageLimits,
    pub(super) contract_diagnostics: crate::family::DiagnosticSink,
    pub(super) contract_scopes: crate::family::ScopeStack,
    /// The package-wide `s3.nodes` running total.
    pub(super) nodes_used: u64,
}

/// Take the named fields out of the carried state as locals.
macro_rules! checkout {
    ($cx:ident; $($n:ident),* $(,)?) => {
        $(
            #[allow(unused_mut, reason = "a stage reads some checked-out fields and rebinds others")]
            let mut $n = $cx.$n.take();
        )*
    };
}

/// Put the named locals back into the carried state for the later stages.
macro_rules! checkin {
    ($cx:ident; $($n:ident),* $(,)?) => {
        $($cx.$n = Late::new($n);)*
    };
}

/// The position of the protocol declaration that became the checked protocol
/// at `checked_index`, for the protocols whose own checks refused something
/// leave a gap in the checked list.
pub(super) fn original_protocol_index(
    protocol_places: &[Option<usize>],
    checked_index: usize,
) -> usize {
    protocol_places
        .iter()
        .position(|place| *place == Some(checked_index))
        .unwrap_or(checked_index)
}

/// The refusal of a clause or attempt that lowering left without a node, an
/// internal fault rather than a silent omission.
pub(super) fn unlowered() -> Vec<SemanticCheckRefusal> {
    vec![SemanticCheckRefusal {
        location: root(Origin::Expression),
        cause: Box::new(CheckCause::InternalFault(Box::new(
            KeyFault::UnkeyableRequirements,
        ))),
    }]
}

pub(super) fn stage_claim_records(cx: &mut Cx<'_>) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; access_views,binders,checked_finite_hyper,checked_hyper,checked_protocols,checked_relations,checked_state_graph_claims,checked_syntheses,checked_temporal,claims,limits,lowered_clause_keys,lowered_finite_hyper,lowered_hyper,lowered_probabilistic,lowered_relations,lowered_rewards,lowered_state_graph,lowered_syntheses,lowered_temporal,lowered_terminals,models,object_nodes,object_types,occurrences,probabilistic_model,protocol_bindings,protocol_places,scope,self_protocols,self_source_owners,semantic_graph,settled_clauses,settled_temporal_keys,site_spans,state_clause_forms,terminals,type_spans,typed_clauses);
    // ADR-012 §13.5, ADR-011 E7: exactly one record per claim site,
    // keyed by the `expression` occurrence recorded at the site's own
    // location (ADR-013 O-07). A claim that cannot be keyed is a fault,
    // never an omission.
    let mut requirements = claims::key_claims(claims, &occurrences, &semantic_graph, &binders)
        .map_err(|fault| {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(fault))),
            }]
        })?;
    // FR-146 "Claim extent": the populations each operation's contract
    // clauses range over, which its refinement `Step` records add.
    let mut contract_populations: BTreeMap<
        (filament_exact::EffectiveId, String),
        std::collections::BTreeSet<PopulationDomain>,
    > = BTreeMap::new();
    // ... and the populations each clause ranges over, by its node, which
    // a hypothesis adds to every record.
    let mut clause_populations: BTreeMap<
        filament_exact::NodeKey,
        std::collections::BTreeSet<PopulationDomain>,
    > = BTreeMap::new();
    // FR-104 "Requirements": one `operation-contract` record per clause,
    // keyed by its `claim` occurrence, and one per frame of an operation
    // a `pre` or `post` clause names, keyed by the frame node's own
    // occurrence.
    let state_clauses = state_clause_forms
        .into_iter()
        .zip(typed_clauses)
        .zip(settled_clauses)
        .enumerate()
        .map(|(index, ((form, typed), lowered))| {
            let clause_key = &lowered_clause_keys[index];
            let location = clause_location(index, &form.name);
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let claim = occurrences
                .first_origin(clause_key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(unkeyable)?;
            let claims = state_clause::ProtocolClauseFamily::requirements(&typed);
            let ranged: Vec<_> = claims
                .iter()
                .filter(|claim| claim.subject == state_clause::ClaimSubject::Clause)
                .flat_map(|claim| claim.populations.iter().cloned())
                .collect();
            if let Some(operation) = &form.operation {
                contract_populations
                    .entry(state_clause::operation_reference(operation))
                    .or_default()
                    .extend(ranged.iter().cloned());
            }
            clause_populations
                .entry(clause_key.clone())
                .or_default()
                .extend(ranged);
            let keyed = state_clause::clause_records(
                &typed,
                &claims,
                &form,
                &lowered,
                clause_key,
                &claim,
                scope.types(),
                limits.nodes(),
                &location,
            )
            .map_err(|refusal| vec![refusal])?;
            for state_clause::KeyedClaim {
                node,
                origin,
                record,
            } in keyed
            {
                match requirements.entry(OccurrenceKey::new(claims::wire(node.clone()), origin)) {
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(record);
                    }
                    // Every clause naming one operation keys the same
                    // frame record; any other collision is a fault.
                    std::collections::hash_map::Entry::Occupied(existing)
                        if node != *clause_key && *existing.get() == record => {}
                    std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                }
            }
            let checked = filament_checked::construct::checked_state_clause(
                form.name,
                form.kind,
                form.context,
                form.operation,
                typed.parameters,
                typed.body,
                typed.slots,
                typed.observations,
                clause_key.clone(),
                claim,
                typed.has_result,
                typed.bounds,
            );
            scope.facts.set_state_clause_facts(
                &checked,
                super::source_facts::StateClauseFacts {
                    spans: form.spans,
                    presence_only: form.presence_only_postcondition,
                },
            );
            Ok(checked)
        })
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    // FR-220: each attempt inside a `parallel` classified as a load, a
    // store, a read-modify-write or local over the places its enclosing
    // `parallel` controls share, with its ordering admitted and, under a
    // weak default, its shape.
    if let Some(views) = access_views {
        let model = crate::model::state::StateModel::from_views(
            views,
            scope.types(),
            crate::model::accounting::ModelNormalizationLimits::default(),
        );
        let mut access_refusals = Vec::new();
        for (index, protocol) in self_protocols.iter().enumerate() {
            let Some(checked_index) = protocol_places.get(index).copied().flatten() else {
                continue;
            };
            let (Some(checked), Some(bound)) = (
                checked_protocols.get(checked_index),
                protocol_bindings.get(checked_index),
            ) else {
                continue;
            };
            let classified = protocol_memory::classify(protocol, checked, bound, |binding| {
                let declaring = binding.operation.declaring().clone();
                let arguments: Vec<(String, filament_exact::EffectiveId)> = binding
                    .operation
                    .declaration()
                    .parameters()
                    .iter()
                    .filter_map(|(name, value_type)| {
                        crate::model::footprint::parameter_target(value_type).map(|target| (name.clone(), target))
                    })
                    .collect();
                crate::model::footprint::derive_from(
                    scope.types(),
                    &state_clauses,
                    &model,
                    None,
                    None,
                    crate::model::footprint::Operation {
                        receiver_type: binding.receiver.clone(),
                        declaring,
                        operation: &binding.operation.declaration(),
                        arguments: &arguments,
                    },
                    &|_| true,
                )
            });
            match classified {
                Ok(accesses) => {
                    if let Some(checked) = checked_protocols.get_mut(index) {
                        checked.set_accesses(accesses);
                    }
                }
                Err(found) => {
                    access_refusals.extend(found.into_iter().map(|(_, refusal)| refusal));
                }
            }
        }
        if !access_refusals.is_empty() {
            return Err(access_refusals);
        }
    }
    // FR-337: each emitted temporal clause's node, its `claim`
    // occurrence and its `over` node; FR-326 "Requirement record": its
    // `temporal-satisfaction` record, keyed by that occurrence.
    if lowered_temporal.len() != checked_temporal.len()
        || lowered_temporal.iter().any(Option::is_none)
    {
        return Err(unlowered());
    }
    if lowered_hyper.len() != checked_hyper.len() {
        return Err(unlowered());
    }
    if lowered_finite_hyper.len() != checked_finite_hyper.len() {
        return Err(unlowered());
    }
    if lowered_relations.len() != checked_relations.len() {
        return Err(unlowered());
    }
    if lowered_state_graph.len() != checked_state_graph_claims.len() {
        return Err(unlowered());
    }
    if lowered_syntheses.len() != checked_syntheses.len() {
        return Err(unlowered());
    }
    let lowered_probabilistic = lowered_probabilistic.ok_or_else(unlowered)?;
    // FR-488 "Outputs": each hyper clause carries its `claim`
    // occurrence, the `clause` of FR-315's `HyperProductIdentity`.
    // The sites no declared form spans (slots, conjunct slots, skipped
    // operations) are located at their conjunct or clause.
    graph_parts::record_hyper_spans(
        &checked_hyper,
        &checked_finite_hyper,
        &mut type_spans,
        &mut site_spans,
    );
    for (index, relation) in checked_relations.iter().enumerate() {
        type_spans.insert(
            hyper_clause::lowering::hyper_site(
                index,
                hyper_clause::lowering::Site::Relation(index),
            ),
            relation.span(),
        );
        type_spans.insert(
            hyper_clause::lowering::hyper_site(
                index,
                hyper_clause::lowering::Site::RelationBody(index),
            ),
            relation.span(),
        );
        site_spans.insert(
            format!("relation {} body", relation.name.as_str()),
            relation.facts.body_spans().clone(),
        );
        for execution in 0..relation.executions.len() {
            type_spans.insert(
                hyper_clause::lowering::hyper_site(
                    index,
                    hyper_clause::lowering::Site::RelationExecution(index, execution),
                ),
                relation.span(),
            );
        }
    }
    // FR-411: each terminal node's `claim` occurrence, the key a reader of
    // the emitted package finds the declaration's node by.
    for (index, (model, package), key) in &lowered_terminals {
        let location = terminal_location(*index, TerminalSite::Claim);
        let claim = occurrences
            .first_origin(key, family::OccurrenceRole::Claim, |at| *at == location)
            .ok_or_else(|| {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            })?;
        if let Some(checked) = terminals
            .iter_mut()
            .find(|checked| checked.model == *model && checked.package == *package)
        {
            checked.occurrence = Some(OccurrenceKey::new(claims::wire(key.clone()), claim.clone()));
        }
    }
    let hyper_nodes = checked_hyper
        .into_iter()
        .zip(&lowered_hyper)
        .enumerate()
        .map(|(index, (checked, lowered))| {
            let location =
                hyper_clause::lowering::hyper_location(index, hyper_clause::lowering::Site::Claim);
            let claim = occurrences
                .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(|| {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                })?;
            Ok(checked.publish(Some(OccurrenceKey::new(
                claims::wire(lowered.key.clone()),
                claim,
            ))))
        })
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    let (hyper_nodes, hyper_clause_facts): (Vec<_>, Vec<_>) = hyper_nodes.into_iter().unzip();
    let finite_hyper_nodes = checked_finite_hyper
        .into_iter()
        .zip(&lowered_finite_hyper)
        .enumerate()
        .map(|(finite_index, (checked, lowered))| {
            let location = hyper_clause::lowering::hyper_location(
                hyper_nodes.len() + finite_index,
                hyper_clause::lowering::Site::Claim,
            );
            let claim = occurrences
                .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(|| {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                })?;
            Ok(checked.assembled_at(
                lowered.key.clone(),
                OccurrenceKey::new(claims::wire(lowered.key.clone()), claim),
            ))
        })
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    // FR-410 "Outputs": each state-graph claim carries its `claim`
    // occurrence; FR-165 "Requirement record": its
    // `temporal-satisfaction` record, keyed by that occurrence.
    let mut state_graph_nodes = Vec::with_capacity(checked_state_graph_claims.len());
    for (index, (checked, lowered)) in checked_state_graph_claims
        .into_iter()
        .zip(&lowered_state_graph)
        .enumerate()
    {
        let location =
            state_graph_claim::state_graph_location(index, state_graph_claim::Site::Claim);
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let claim = occurrences
            .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                *at == location
            })
            .ok_or_else(unkeyable)?;
        let (from, target) = state_graph_claim::node_predicates(checked.form());
        let objects: std::collections::BTreeSet<_> = from
            .into_iter()
            .chain([target])
            .filter_map(filament_checked::model::state_graph::CheckedStatePredicate::body)
            .flat_map(references::body_objects)
            .collect();
        let record = claims::RequirementRecord::unguarded(
            state_graph_claim::state_graph_requirements(
                checked.claim(),
                claims::wire(lowered.key.clone()),
            ),
            ValueType::Boolean,
            claims::wire(lowered.boolean.clone()),
            references::ModelReferences::new(objects, [], None),
        );
        match requirements.entry(OccurrenceKey::new(
            claims::wire(lowered.key.clone()),
            claim.clone(),
        )) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
        state_graph_nodes
            .push(checked.publish(OccurrenceKey::new(claims::wire(lowered.key.clone()), claim)));
    }
    let (state_graph_nodes, state_graph_claim_facts): (Vec<_>, Vec<_>) =
        state_graph_nodes.into_iter().unzip();
    // FR-498 "Outputs": each probabilistic claim carries its node's one
    // `claim` occurrence.
    let mut probabilistic_model = probabilistic_model;
    for (reward, function) in probabilistic_model
        .rewards_mut()
        .iter_mut()
        .zip(lowered_rewards)
    {
        reward.set_function(function);
    }
    for (claim, (key, over_node, statement)) in probabilistic_model
        .claims_mut()
        .iter_mut()
        .zip(lowered_probabilistic)
    {
        let location = claim.declaration_location();
        let origin = occurrences
            .first_origin(&key, family::OccurrenceRole::Claim, |at| *at == location)
            .ok_or_else(|| {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            })?;
        claim.occurrence = Some(OccurrenceKey::new(claims::wire(key), origin));
        if let Some(over) = &mut claim.over {
            over.node = over_node;
        }
        claim.statement = Some(statement);
    }
    let lowered_temporal = lowered_temporal
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or_else(unlowered)?;
    let settled_temporal_keys = settled_temporal_keys.ok_or_else(unlowered)?;
    let temporal_clauses = checked_temporal
        .into_iter()
        .zip(lowered_temporal)
        .zip(settled_temporal_keys)
        .map(
            |(((index, (checked, facts), conditions), lowered), temporal_key)| {
                let location = temporal_location(index, TemporalSite::Claim);
                let unkeyable = || {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                };
                let claim = occurrences
                    .first_origin(&temporal_key, family::OccurrenceRole::Claim, |at| {
                        *at == location
                    })
                    .ok_or_else(unkeyable)?;
                let named_scope =
                    NamedScope::of(&models, &scope, self_source_owners.get(checked.name()));
                let objects: std::collections::BTreeSet<_> = conditions
                    .all()
                    .flat_map(|condition| references::body_objects(condition.body.root()))
                    .collect();
                // FR-391 "Requirements": every unbounded population a `holds`
                // atom names is a domain of the clause's record.
                let named_keys = {
                    let mut domains = std::collections::BTreeSet::new();
                    for condition in conditions.all() {
                        domains.extend(
                            state_clause::named_domains(condition.body.root(), &named_scope)
                                .into_iter()
                                .map(|(domain, _)| domain)
                                .filter(|domain| domain.maximum().is_none()),
                        );
                    }
                    domains
                        .into_iter()
                        .map(|domain| population_domain_key(&object_types, &object_nodes, domain))
                        .collect::<Result<Vec<_>, _>>()
                };
                for claimed in [checked.claim().clone()] {
                    let extent = claimed
                        .populations()
                        .iter()
                        .map(|domain| {
                            population_domain_key(
                                &object_types,
                                &object_nodes,
                                temporal_clause::view::fsl_population(domain),
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()
                        .and_then(|populations| {
                            temporal_clause::claim_requirements(
                                &claimed,
                                facts.unsupported_punctual(),
                                claims::wire(temporal_key.clone()),
                                &lowered
                                    .parameters
                                    .iter()
                                    .cloned()
                                    .map(claims::wire)
                                    .collect::<Vec<_>>(),
                                &populations,
                                named_keys.as_ref().map_err(Clone::clone)?,
                            )
                        })
                        .map_err(|fault| {
                            vec![SemanticCheckRefusal {
                                location: location.clone(),
                                cause: Box::new(CheckCause::InternalFault(Box::new(
                                    KeyFault::StageFault(fault),
                                ))),
                            }]
                        })?;
                    // FR-243: a clause over a timed subject, `dense` or
                    // `tick`, is EN-6's item.
                    let record = claims::RequirementRecord::unguarded(
                        if facts.timed() {
                            extent.over_timed()
                        } else {
                            extent
                        },
                        ValueType::Boolean,
                        claims::wire(lowered.boolean.clone()),
                        references::ModelReferences::new(objects.clone(), [], None),
                    );
                    match requirements.entry(OccurrenceKey::new(
                        claims::wire(temporal_key.clone()),
                        claim.clone(),
                    )) {
                        std::collections::hash_map::Entry::Vacant(slot) => {
                            slot.insert(record);
                        }
                        std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                    }
                }
                let capture_parameters = lowered
                    .parameters
                    .iter()
                    .skip(1 + usize::from(checked.trigger().is_some()))
                    .cloned()
                    .collect();
                let node = filament_checked::construct::checked_temporal_clause_node(
                    checked,
                    temporal_key,
                    claim,
                    lowered.over,
                    lowered.formula_nodes,
                    conditions
                        .holds
                        .into_iter()
                        .map(|(atom, condition)| (atom, (condition.body, condition.slots)))
                        .collect(),
                    conditions
                        .aggregates
                        .into_iter()
                        .map(|(atom, aggregate)| {
                            (
                                atom,
                                filament_checked::construct::checked_aggregate_conditions(
                                    aggregate
                                        .value
                                        .map(|condition| (condition.body, condition.slots)),
                                    aggregate
                                        .filter
                                        .map(|condition| (condition.body, condition.slots)),
                                    aggregate
                                        .predicate
                                        .map(|condition| (condition.body, condition.slots)),
                                    (aggregate.threshold.body, aggregate.threshold.slots),
                                ),
                            )
                        })
                        .collect(),
                    conditions
                        .guard
                        .map(|condition| (condition.body, condition.slots)),
                    conditions
                        .captures
                        .into_iter()
                        .map(|condition| (condition.body, condition.slots))
                        .collect(),
                );
                Ok((node, facts.with_capture_parameters(capture_parameters)))
            },
        )
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    let (temporal_clauses, temporal_clause_facts): (Vec<_>, Vec<_>) =
        temporal_clauses.into_iter().unzip();
    checkin!(cx; binders,checked_protocols,checked_relations,checked_syntheses,limits,lowered_clause_keys,lowered_finite_hyper,lowered_hyper,lowered_relations,lowered_state_graph,lowered_syntheses,lowered_terminals,models,object_nodes,object_types,occurrences,probabilistic_model,protocol_bindings,protocol_places,scope,self_protocols,self_source_owners,semantic_graph,site_spans,terminals,type_spans,clause_populations,contract_populations,finite_hyper_nodes,hyper_clause_facts,hyper_nodes,requirements,state_clauses,state_graph_claim_facts,state_graph_nodes,temporal_clauses,temporal_clause_facts);
    Ok(())
}

pub(super) fn stage_hybrid_and_requirement_records(
    cx: &mut Cx<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    checkout!(cx; attempt_locations,checked_hybrid_claim_list,checked_hybrid_models,checked_protocols,clause_populations,contract_populations,limits,lowered_clause_keys,lowered_hybrid_claims,models,object_nodes,object_types,occurrences,protocol_bindings,refinement_booleans,refinements,requirements,scope,self_hybrid_claims,self_protocols,self_time_sources,settled_attempts,settled_templates,state_clauses,template_locations);
    // FR-447 "The provider request": one `temporal-satisfaction` record
    // per checked hybrid claim, keyed by the claim's `claim` occurrence,
    // carrying the hybrid-dynamics requirement every hybrid claim has
    // (every checked hybrid model has a `Hybrid` variable).
    let mut hybrid_claim_sites = Vec::with_capacity(lowered_hybrid_claims.len());
    for (index, lowered) in lowered_hybrid_claims {
        let location = hybrid_location(HybridSite::Claim(index));
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let claim = occurrences
            .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                *at == location
            })
            .ok_or_else(unkeyable)?;
        let checked_claim = checked_hybrid_claim_list.get(index).ok_or_else(unkeyable)?;
        let declared = self_hybrid_claims.get(index).ok_or_else(unkeyable)?;
        hybrid_claim_sites.push(ClauseSite {
            identity: lowered.key.clone(),
            claim: claim.clone(),
            name: declared.form.name.name.clone(),
            span: declared.span,
        });
        let bounded = checked_claim.horizon.is_some();
        // The class S3 recorded for each variable; the request label is
        // read from it, never classified again (FR-250).
        let hybrid_dynamics = checked_hybrid_models
            .get(checked_claim.model.get())
            .ok_or_else(unkeyable)?
            .variables
            .iter()
            .any(|variable| variable.class == hybrid::VariableClass::Hybrid);
        let mut domains = std::collections::BTreeMap::new();
        if !bounded {
            domains.insert(
                filament_semantic_value::bound::DomainKey::Node {
                    node: claims::wire(lowered.key.clone()),
                    path: Vec::new(),
                },
                fsl_foundation::bound::DomainKind::InfiniteTrace,
            );
        }
        let requirement = crate::family::Requirements::new(
            filament_checked::model::capability::Capability::TemporalSatisfaction,
            crate::family::ClaimExtent::from_domains(domains),
        );
        let record = claims::RequirementRecord::unguarded(
            if hybrid_dynamics {
                requirement.with_hybrid_dynamics()
            } else {
                requirement
            },
            ValueType::Boolean,
            claims::wire(lowered.boolean),
            references::ModelReferences::new(Default::default(), [], None),
        );
        match requirements.entry(OccurrenceKey::new(claims::wire(lowered.key), claim.clone())) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
    }
    // FR-144 "Requirement record and request": one `temporal-satisfaction`
    // record per refinement the package emits, keyed by the `declaration`
    // occurrence of its V2 node (FSpec FR-375), with the TP-5 form. A
    // refinement the V2 slice does not emit is refused below unless a
    // test asked for its package unwritten, and then has no node to key.
    for checked in &mut refinements {
        if !checked.v2_emittable() {
            continue;
        }
        let location = root(Origin::TypeDeclaration {
            name: refinement_origin(checked.name()),
        });
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let identity = checked.v2_identity().map_err(|_| unkeyable())?;
        let node = claims::wire(identity.clone());
        let boolean = refinement_booleans
            .get(checked.name())
            .cloned()
            .ok_or_else(unkeyable)?;
        let occurrence = OccurrenceKey::new(
            node.clone(),
            filament_exact::Origin::new(filament_exact::Role::new("declaration"), 0),
        );
        // FR-430: a refinement whose concrete model is `time dense` is
        // EN-6's item. EN-6's refinement product reads only a dense
        // concrete subject, so a `tick` refinement is not marked and
        // goes to the explicit-state engines.
        let concrete = models.iter().find(|model| {
            model.alias() == Some(checked.concrete_model())
                && model.selection() == checked.concrete_model_selection()
        });
        let dense = self_time_sources.iter().any(|source| {
            concrete.is_some_and(|model| source.times(model))
                && source.source == TimeSourceKind::Dense
        });
        let wanted = checked.requirements(node);
        let record = claims::RequirementRecord::unguarded(
            if dense { wanted.over_timed() } else { wanted },
            ValueType::Boolean,
            claims::wire(boolean.clone()),
            references::ModelReferences::new(Default::default(), [], None),
        );
        // Two refinements of one meaning share one node and so one
        // record; S4 refuses the pair naming both (FR-375).
        match requirements.entry(occurrence.clone()) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(slot) if *slot.get() == record => {}
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
        checked.requirement = Some(occurrence);
        // FR-146: the per-step simulation records beside it, each keyed
        // by its O-07 `generated` occurrence at the refinement node.
        let object_node = |object: filament_exact::EffectiveId| {
            object_node_of(&object_types, &object_nodes, object)
        };
        let inputs = step_simulation::ExtentInputs {
            node: identity,
            boolean,
            contracts: &contract_populations,
            clauses: &clause_populations,
            object_node: &object_node,
            types: scope.types(),
            position_limit: limits.nodes(),
            location: &location,
        };
        let written = step_simulation::simulation_records(checked, &state_clauses, &inputs)
            .map_err(|refusal| vec![refusal])?;
        let mut entries = Vec::with_capacity(written.len());
        for (entry, record) in written {
            match requirements.entry(entry.occurrence().clone()) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(slot) if *slot.get() == record => {}
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
            entries.push(entry);
        }
        checked.simulations = entries;
    }
    // FR-114 "Requirements": one `operation-contract` record
    // per attempt's frame, keyed by the frame node's own occurrence,
    // computed by the same `state_clause::frame_record` a `pre`/`post`
    // clause's frame claim uses (SR-770 FND-003), so an attempt and a
    // clause naming one operation always build equal records and the
    // dedup below keeps one (FR-104-AC-5's rule extended to attempts,
    // FR-114-AC-1: "exactly one operation-contract record for the
    // frame"). FR-114 "Outputs": each attempt, fully checked -- its
    // operation's anchor and frame node identity, and each `contracts`
    // entry's own checked state-clause identity.
    for (((bindings, lowered), locations), checked) in protocol_bindings
        .iter()
        .zip(&settled_attempts)
        .zip(&attempt_locations)
        .zip(checked_protocols.iter_mut())
    {
        let mut attempts = Vec::with_capacity(bindings.len());
        let mut recommendations = Vec::new();
        for ((bound, lowered_attempt), location) in bindings.iter().zip(lowered).zip(locations) {
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let OperationBinding {
                anchor,
                frame,
                frame_origin,
            } = lowered_attempt.binding.clone();
            let populations: Vec<(PopulationDomain, filament_exact::NodeKey)> = bound
                .frame_population
                .clone()
                .zip(lowered_attempt.population_object.clone())
                .into_iter()
                .collect();
            let record = state_clause::frame_record(
                &bound.operation,
                frame.clone(),
                &populations,
                lowered_attempt.boolean.clone(),
                scope.types(),
                limits.nodes(),
                location,
            )
            .map_err(|refusal| vec![refusal])?;
            match requirements.entry(OccurrenceKey::new(
                claims::wire(frame.clone()),
                frame_origin,
            )) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(existing)
                    if *existing.get() == record => {}
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
            let contracts = bound
                .contracts
                .iter()
                .map(|&index| lowered_clause_keys.get(index).cloned())
                .collect::<Option<Vec<_>>>()
                .ok_or_else(unkeyable)?;
            let form = self_protocols
                .iter()
                .find(|protocol| protocol.name.name == checked.name)
                .and_then(|protocol| {
                    protocol
                        .attempts
                        .iter()
                        .find(|form| form.declaration == bound.declaration && form.recommendation)
                });
            if let Some(form) = form {
                recommendations.push(filament_checked::construct::checked_recommendation(
                    bound.declaration,
                    form.role.name.clone(),
                    bound.operation.clone(),
                    bound.receiver.clone(),
                    anchor,
                    contracts,
                ));
                continue;
            }
            attempts.push(filament_checked::construct::checked_attempt(
                bound.declaration,
                bound.operation.clone(),
                bound.receiver.clone(),
                anchor,
                frame,
                contracts,
            ));
        }
        checked.attempts = attempts;
        checked.recommendations = recommendations;
    }
    // FR-381 "Compensation registration": each template bound to its
    // operation's one anchor and frame node, with the one frame record
    // FR-114 keys at the frame (equal for every attempt, clause and
    // template naming the operation, so the entry is kept once).
    for ((checked, lowered), locations) in checked_protocols
        .iter_mut()
        .zip(&settled_templates)
        .zip(&template_locations)
    {
        let mut bindings = Vec::with_capacity(lowered.len());
        for ((template, lowered_template), location) in checked
            .obligations
            .compensations()
            .iter()
            .zip(lowered)
            .zip(locations)
        {
            let OperationBinding {
                anchor,
                frame,
                frame_origin,
            } = lowered_template.binding.clone();
            let populations: Vec<(PopulationDomain, filament_exact::NodeKey)> =
                template
                    .frame_population().cloned()
                    .zip(lowered_template.population_object.clone())
                    .into_iter()
                    .collect();
            let record = state_clause::frame_record(
                &template.operation(),
                frame.clone(),
                &populations,
                lowered_template.boolean.clone(),
                scope.types(),
                limits.nodes(),
                location,
            )
            .map_err(|refusal| vec![refusal])?;
            match requirements.entry(OccurrenceKey::new(
                claims::wire(frame.clone()),
                frame_origin,
            )) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(existing)
                    if *existing.get() == record => {}
                std::collections::hash_map::Entry::Occupied(_) => {
                    return Err(vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]);
                }
            }
            bindings.push(filament_checked::construct::checked_operation_nodes(anchor, frame));
        }
        checked.compensation_operations = bindings;
    }
    checkin!(cx; attempt_locations,checked_hybrid_claim_list,checked_hybrid_models,checked_protocols,clause_populations,contract_populations,limits,lowered_clause_keys,models,object_nodes,object_types,occurrences,protocol_bindings,refinement_booleans,refinements,requirements,scope,self_hybrid_claims,self_protocols,self_time_sources,settled_attempts,settled_templates,state_clauses,template_locations,hybrid_claim_sites);
    Ok(())
}

pub(super) fn stage_assemble_graph(
    cx: &mut Cx<'_>,
) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    checkout!(cx; checked_hybrid_claim_list,checked_hybrid_models,checked_hybrid_syntheses,checked_node_keys,checked_protocols,checked_relations,checked_syntheses,checked_task_sets,clause_declaration_spans,contract_diagnostics,contract_meter,declaration_keys,dispatch_producer_decisions,dispatch_tables,drafts,embedding,equality_producer_data,equality_producer_identities,evaluation_units,extension_definitions,extension_selections,finite_hyper_nodes,form_spans,function_check_modes,function_formed,header_layers,hybrid_claim_sites,hyper_clause_facts,hyper_nodes,identities,limits,lowered_protocol_members,lowered_relations,lowered_syntheses,model_correspondence,model_names,model_non_owners,model_objects,model_owners,model_populations,model_root_locations,model_roots,model_selections,models,object_nodes,object_types,occurrences,operation_bodies,operation_clauses,operation_effects,operation_frames,owner_types,package_name,parameter_spans,population_bounds,population_keys,predicate_names,probabilistic_model,protocol_bindings,protocol_check_refusals,protocol_places,protocol_population_types,refinements,regions,requirements,reward_evaluator,scope,self_abstractions,self_compositions,self_emit_unwritten_refinements,self_emit_unwritten_timed_members,self_function_sources,self_guarantees,self_inductions,self_profile_selections,self_protocols,self_refinements,self_selected_rows,self_selected_views,self_source_owners,self_sources,self_time_sources,self_unit_alias_names,self_verification_plans,semantic_graph,site_spans,source,source_object_identity_fields,source_packages,source_parameter_nodes,state_clauses,state_graph_claim_facts,state_graph_nodes,synthesized_spans,temporal_clauses,temporal_clause_facts,temporal_subject_aliases,terminals,time_units,timed_models,type_invariants,type_nodes,type_spans,unit_refusals,use_captures);
    let state_clause_facts = scope.facts.take_state_clause_facts();
    let operation_clause_facts = scope.facts.take_operation_clause_facts();
    let functions = CheckedFunctions::new(
        drafts
            .into_iter()
            .zip(identities)
            .zip(function_formed)
            .filter_map(|(((signature, body, _), identity), formed_units)| {
                let function = super::checked_function(
                    &signature,
                    identity?,
                    body.body,
                    body.slots,
                    formed_units,
                );
                Some((signature, function))
            })
            .collect(),
    );
    let unwritten = graph_parts::unwritten_members(
        self_emit_unwritten_refinements,
        self_emit_unwritten_timed_members,
        &self_refinements,
        &refinements,
        &timed_models,
    );
    if !unwritten.is_empty() {
        return Err(unwritten);
    }
    let published_timed: (Vec<_>, Vec<_>) = timed_models
        .into_iter()
        .map(timed_model::TimedModelDraft::publish)
        .unzip();
    let protocol_classes = graph_parts::protocol_classes(
        &self_protocols,
        &protocol_places,
        &protocol_bindings,
        &checked_protocols,
        &lowered_protocol_members,
        scope.types(),
    );
    let mut dependency_references = Vec::new();
    for pending in contract_diagnostics.take_dependency_references() {
        let referring_declaration = match &pending.site.origin {
            Origin::Body { function, .. } | Origin::Measure { function, .. } => function.clone(),
            Origin::StateClause { clause, .. } => clause.clone(),
            Origin::TypeDeclaration { name } => {
                if let Some(index) = temporal_declaration_index(name) {
                    let Some(temporal) = temporal_clauses.get(index) else {
                        continue;
                    };
                    temporal.clause().name().to_owned()
                } else {
                    name.clone()
                }
            }
            Origin::ProtocolAttempt { protocol, .. } => {
                let Some(protocol) = self_protocols.get(*protocol) else {
                    continue;
                };
                protocol.name.name.clone()
            }
            Origin::ModelOperationClause { operation, .. } => operation.clone(),
            Origin::Expression => continue,
        };
        let Some(source_region) = regions.region(&pending.site) else {
            // A compiler-synthesized expression has no authored source
            // occurrence and therefore is not a static reference row.
            continue;
        };
        let source = source_region.source().clone();
        let (target, library) = match pending.target {
            PendingDependencyTarget::LocalFunction(index) => (
                functions
                    .get(index)
                    .map(|(_, function)| function.identity().clone()),
                None,
            ),
            PendingDependencyTarget::Imported { library, target } => (Some(target), Some(library)),
        };
        let Some(target) = target else {
            continue;
        };
        dependency_references.push(CheckedDependencyReference {
            source,
            referring_declaration,
            kind: CheckedDependencyKind::PredicateCall,
            site: CheckedDependencySite::Expression(pending.site),
            name: pending.name,
            target,
            library,
        });
    }
    for (source_index, form) in self_protocols.iter().enumerate() {
        let Some(checked_index) = protocol_places.get(source_index).copied().flatten() else {
            continue;
        };
        let Some(checked) = checked_protocols.get(checked_index) else {
            continue;
        };
        let source_owner = self_source_owners
            .get(&form.name.name)
            .unwrap_or(&source)
            .clone();
        for attempt in &form.attempts {
            let Some(checked_attempt) = checked
                .attempts
                .iter()
                .find(|entry| entry.declaration() == attempt.declaration)
            else {
                continue;
            };
            for (contract, target) in attempt.contracts.iter().zip(checked_attempt.contracts()) {
                dependency_references.push(CheckedDependencyReference {
                    source: source_owner.clone(),
                    referring_declaration: form.name.name.clone(),
                    kind: CheckedDependencyKind::OperationContract,
                    site: CheckedDependencySite::OperationContract(contract.span),
                    name: contract.name.clone(),
                    target: target.clone(),
                    library: None,
                });
            }
        }
        for requirement in &form.requirements {
            let target = checked.requirements.iter().find_map(|bound| {
                temporal_clauses
                    .get(bound.temporal())
                    .filter(|temporal| temporal.clause().name() == requirement.temporal.name)
                    .map(|temporal| temporal.identity().clone())
            });
            if let Some(target) = target {
                dependency_references.push(CheckedDependencyReference {
                    source: source_owner.clone(),
                    referring_declaration: form.name.name.clone(),
                    kind: CheckedDependencyKind::TemporalObligation,
                    site: CheckedDependencySite::TemporalRequirement(requirement.temporal.span),
                    name: requirement.temporal.name.clone(),
                    target,
                    library: None,
                });
            }
        }
    }
    dependency_references.sort_by(|left, right| {
        let source_span = |reference: &CheckedDependencyReference| match &reference.site {
            CheckedDependencySite::Expression(location) => regions
                .region(location)
                .map_or((u64::MAX, u64::MAX), |region| {
                    (region.start(), region.end())
                }),
            CheckedDependencySite::OperationContract(span)
            | CheckedDependencySite::TemporalRequirement(span) => (
                u64::try_from(span.start).unwrap_or(u64::MAX),
                u64::try_from(span.end).unwrap_or(u64::MAX),
            ),
        };
        left.source
            .cmp(&right.source)
            .then_with(|| source_span(left).cmp(&source_span(right)))
            .then_with(|| left.referring_declaration.cmp(&right.referring_declaration))
            .then_with(|| left.kind.cmp(&right.kind))
            .then_with(|| left.name.cmp(&right.name))
            .then_with(|| left.target.cmp(&right.target))
    });
    dependency_references.dedup();
    if !protocol_check_refusals.is_empty() || !unit_refusals.is_empty() {
        // A continuation graph may retain clean siblings beside a
        // refusal. It must not publish a partial package reference set.
        dependency_references.clear();
    }
    // FSL FR-246-AC-4: one `schedulability` requirement record per
    // checked task-set claim, keyed by the claim's `claim` occurrence. A
    // claim of a refused task set has no node and writes none.
    for claim in checked_task_sets.claims() {
        let Some(occurrence) = task_set::schedule_claim_occurrence(claim) else {
            continue;
        };
        let unkeyable = || {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let boolean = builtin_boolean_type_key(&package_name).map_err(|_| unkeyable())?;
        let mut claim_requirements = task_set::schedule_claim_requirements(claim);
        if matches!(
            claim.claim(),
            filament_checked::model::task::ScheduleClaim::Schedulable(_)
        ) && checked_task_sets
            .releases()
            .any(|release| release.task_set() == claim.task_set())
        {
            claim_requirements = claim_requirements.for_task_product();
        }
        let record =
            claims::RequirementRecord::model_claim(claim_requirements, claims::wire(boolean));
        match requirements.entry(occurrence) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
    }
    let verification_plan_domain_keys = self_verification_plans
        .iter()
        .map(|plan| {
            // FR-480-AC-21: a domain `N::T` is the `T` of the package the
            // plan's own unit binds `N` to.
            let unit = self_source_owners.get(&plan.name.name);
            plan.steps
                .iter()
                .map(|step| {
                    let (alias, object) = step
                        .domain
                        .name
                        .split_once("::")
                        .unwrap_or(("", step.domain.name.as_str()));
                    let object = Identifier::new(object.to_owned()).ok()?;
                    let package = scope.model_spellings().package_identity(unit, alias);
                    model_objects
                        .read(alias, package)
                        .and_then(|objects| objects.get(&object))
                        .cloned()
                        .or_else(|| {
                            self_unit_alias_names
                                .iter()
                                .any(|name| name == &step.domain.name)
                                .then(|| filament_checked::key::DeclarationKey {
                                    package: package_name.clone(),
                                    node: step.domain.name.clone(),
                                })
                        })
                })
                .collect()
        })
        .collect();
    let source_clock_members: BTreeMap<filament_exact::NodeKey, SourceClockMembers> = models
        .iter()
        .flat_map(AdmittedModel::source_clock_members)
        .map(|(key, members)| (key.clone(), members.clone()))
        .collect();
    let evaluator_scope = scope.evaluator_view();
    let evaluator_dispatch_tables = evaluator_dispatch_tables(&dispatch_tables);
    let (checked_task_sets, task_set_facts) = checked_task_sets.publish();
    let (refinements, refinement_facts): (Vec<_>, Vec<_>) = refinements
        .into_iter()
        .map(refinement::RefinementDraft::publish)
        .unzip();
    let (protocols, protocol_facts): (Vec<_>, Vec<_>) = checked_protocols
        .into_iter()
        .map(protocol_clause::ProtocolDraft::publish)
        .unzip();
    let (probabilistic, probabilistic_facts) = probabilistic_model.publish();
    let assurance_profile_selected = self_profile_selections.iter().any(|profile| {
        profile::AssuranceProfile::from_identity(&profile.selection.identity).is_some()
    });
    let mut published_type_invariants = Vec::with_capacity(type_invariants.len());
    let mut type_invariant_facts = BTreeMap::new();
    for draft in type_invariants {
        let (checked, key, facts) = draft.publish();
        published_type_invariants.push(checked);
        type_invariant_facts.insert(key, facts);
    }
    let mut graph = SourceCheckedGraph {
        graph_identity: CheckedGraphIdentity::fresh(),
        source,
        profile_selections: self_profile_selections,
        sources: self_sources,
        source_owners: self_source_owners,
        function_sources: self_function_sources,
        package_name,
        scope,
        evaluator_scope,
        evaluation_units,
        functions: std::sync::Arc::new(functions),
        dispatch_tables,
        evaluator_dispatch_tables,
        occurrences,
        occurrences_by_location: OccurrencesByLocation::default(),
        parameter_spans,
        requirements: requirements.into(),
        model_correspondence,
        // A later entry for a key replaces an earlier one, as an insert
        // would: the ranking is stable and collecting keeps the last.
        type_nodes: key_order::sorted_by_key(type_nodes, |(node, _)| node)
            .into_iter()
            .collect(),
        function_check_modes,
        semantic_graph,
        checked_node_keys: std::sync::Arc::new(checked_node_keys),
        use_captures: std::sync::Arc::new(use_captures),
        dependency_references,
        equality_producer_data,
        equality_producer_identities,
        dispatch_producer_decisions,
        effective_limits: limits,
        form_spans,
        type_spans,
        site_spans,
        synthesized_spans,
        clause_declaration_spans,
        embedding,
        model_selections,
        selected_views: self_selected_views,
        selected_rows: self_selected_rows,
        operation_effects,
        operation_bodies,
        protocol_population_types,
        model_roots,
        model_root_locations,
        header_layers,
        assurance_profile_selected,
        source_packages,
        source_object_identity_fields,
        extension_selections,
        extension_definitions,
        time_sources: self_time_sources,
        time_units: time_units.clone(),
        state_clause_facts: std::sync::Arc::new(state_clause_facts),
        state_clauses: std::sync::Arc::new(state_clauses),
        operation_clause_facts: std::sync::Arc::new(operation_clause_facts),
        operation_clauses: std::sync::Arc::new(operation_clauses),
        type_invariants: std::sync::Arc::new(published_type_invariants),
        type_invariant_facts: std::sync::Arc::new(type_invariant_facts),
        terminals: std::sync::Arc::new(
            terminals
                .into_iter()
                .map(terminal::TerminalDraft::publish)
                .collect(),
        ),
        timed_models: std::sync::Arc::new(published_timed.0),
        timed_model_facts: std::sync::Arc::new(published_timed.1),
        source_clock_members,
        source_parameter_nodes,
        clock_declaration_table: Default::default(),
        refinements: std::sync::Arc::new(refinements),
        refinement_facts: std::sync::Arc::new(refinement_facts),
        abstractions: self_abstractions,
        guarantee_forms: self_guarantees,
        guarantees: Vec::new(),
        induction_forms: self_inductions,
        inductions: Vec::new(),
        composition_forms: self_compositions,
        compositions: Vec::new(),
        verification_plans: self_verification_plans,
        verification_plan_domain_keys,
        temporal_subject_aliases,
        predicate_names,
        model_names,
        protocol_classes,
        protocols,
        protocol_facts,
        protocol_order: self_protocols
            .iter()
            .map(|protocol| protocol.name.name.clone())
            .collect(),
        protocol_refusals: std::sync::Arc::new(std::mem::take(protocol_check_refusals)),
        unit_refusals: std::sync::Arc::new(unit_refusals),
        unit_refusal_region: None,
        protocol_node_keys: lowered_protocol_members
            .into_iter()
            .map(|(name, members)| {
                (
                    name,
                    filament_checked::construct::checked_protocol_node_keys(
                        Some(members.clause),
                        members.nodes,
                        members.channels,
                        members.roles,
                        members.compensations,
                        members.terminal,
                        members.binders,
                        members.expressions,
                    ),
                )
            })
            .collect(),
        temporal_clauses,
        temporal_clause_facts: std::sync::Arc::new(temporal_clause_facts),
        hyper_nodes,
        hyper_clause_facts: std::sync::Arc::new(hyper_clause_facts),
        finite_hyper_nodes,
        step_relations: std::sync::Arc::new(Vec::new()),
        step_relation_facts: std::sync::Arc::new(Vec::new()),
        step_relation_lowerings: Vec::new(),
        state_graph_claims: std::sync::Arc::new(state_graph_nodes),
        state_graph_claim_facts: std::sync::Arc::new(state_graph_claim_facts),
        synthesis_claims: checked_syntheses
            .iter()
            .zip(&lowered_syntheses)
            .map(|(checked, node)| {
                CheckedSynthesisClaim::new(
                    node.clone(),
                    checked.form.name.name.clone(),
                    checked.form.span,
                )
            })
            .collect(),
        syntheses: checked_syntheses.clone(),
        hybrid_syntheses: checked_hybrid_syntheses,
        hybrid_models: checked_hybrid_models,
        hybrid_claims: checked_hybrid_claim_list,
        hybrid_claim_sites,
        probabilistic: std::sync::Arc::new(probabilistic),
        probabilistic_facts: std::sync::Arc::new(probabilistic_facts),
        task_sets: checked_task_sets,
        task_set_facts,
        operation_frames,
        model_objects,
        model_owners,
        model_non_owners,
        owner_types,
        object_types,
        object_nodes,
        model_populations,
        population_bounds,
        population_keys,
        declaration_keys,
        attempt_spans: regions.attempt_spans,
        abstraction: None,
    };
    graph.check_clock_declaration_table()?;
    // FR-304: the unit's `abstraction` declarations check to the one
    // relation the package carries.
    match graph.check_declared_abstraction() {
        Ok(relation) => graph.abstraction = relation,
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.abstraction_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(refusal))),
                })
                .collect());
        }
    }
    // FSpec FR-490: the unit's `guarantee` declarations check against the
    // relation and the temporal clauses.
    match graph.derive_guarantees() {
        Ok(()) => {}
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.guarantee_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(
                        AbstractionRefusal::Guarantee(Box::new(refusal)),
                    ))),
                })
                .collect());
        }
    }
    // FR-1064: the unit's `induction` declarations check against the
    // unit's own functions.
    match graph.check_declared_inductions() {
        Ok(inductions) => graph.inductions = inductions,
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.induction_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(
                        AbstractionRefusal::Induction(Box::new(refusal)),
                    ))),
                })
                .collect());
        }
    }
    // FSpec FR-491: the unit's `compose` declarations check against the
    // imported component packages.
    match graph.check_declared_compositions() {
        Ok(compositions) => graph.compositions = compositions,
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| SemanticCheckRefusal {
                    location: graph.composition_location(index),
                    cause: Box::new(CheckCause::Abstraction(Box::new(
                        AbstractionRefusal::Composition(Box::new(refusal)),
                    ))),
                })
                .collect());
        }
    }
    graph.step_relation_lowerings = lowered_relations;
    let lowered_relations = graph.step_relation_lowerings.clone();
    finish_step_relations(&mut graph, checked_relations, lowered_relations)?;
    // FSpec FR-746 admits no empty checked graph. A type alias is a
    // name for another node and does not itself populate the wire graph,
    // so refuse it here at S3 rather than letting E4 report an empty
    // projection later. Type declarations are kept separately from the
    // expression semantic graph, which is why both inventories are
    // checked.
    if graph.semantic_graph.nodes().next().is_none()
        && graph.type_nodes.is_empty()
        && graph.model_roots.is_empty()
    {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::EmptyPackage {
                package_name: graph.package_name.clone(),
                sources: graph.sources.clone(),
            }),
        }]);
    }
    // Every occurrence is recorded by now.
    graph.occurrences_by_location = occurrences_by_location(&graph.occurrences);
    reward_validation::check_reward_signs(
        &graph,
        reward_evaluator,
        &mut contract_meter,
        limits.work_budget(),
    )?;
    Ok(graph)
}
