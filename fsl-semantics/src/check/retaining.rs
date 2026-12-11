// SPDX-License-Identifier: AGPL-3.0-or-later
//! The stages of `PackageDeclarations::check_retaining_protocols`, and what
//! they share. Assembly is still here; the others have a module each.

use super::*;

pub(super) mod admission;
pub(super) mod claim_drafts;
pub(super) mod clauses;
mod cx;
pub(super) mod environment;
pub(super) mod functions;
mod graph_parts;
pub(super) mod lowering;
pub(super) mod protocols;
pub(super) mod records;
pub(super) use cx::Cx;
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
    let (function_index, checked_functions) = functions.publish();
    // FR-400: the checked graph is built here, once. `finish_step_relations`
    // below binds its step relations and what goes with them.
    let checked = filament_checked::construct::checked_graph(
        filament_checked::construct::graph_identity(),
        filament_checked::construct::CheckedGraphParts {
            package_name,
            scope: scope.evaluator_view(),
            functions: checked_functions,
            dispatch_tables,
            occurrences: filament_checked::construct::occurrence_map(Vec::new()),
            model_correspondence,
            // A later entry for a key replaces an earlier one, as an insert
            // would: the ranking is stable and collecting keeps the last.
            type_nodes: key_order::sorted_by_key(type_nodes, |(node, _)| node)
                .into_iter()
                .collect(),
            semantic_graph: filament_checked::construct::semantic_graph_projection(Vec::new()),
            node_keys: filament_checked::construct::node_key_table(
                checked_node_keys
                    .into_values()
                    .map(|retained| (retained.owner, retained.keys))
                    .collect(),
            ),
            effective_limits: limits,
            model_selections,
            protocol_population_types,
            state_clauses,
            operation_clauses,
            type_invariants: published_type_invariants,
            terminals: terminals
                .into_iter()
                .map(terminal::TerminalDraft::publish)
                .collect(),
            timed_models: published_timed.0,
            refinements,
            protocols,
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
            hyper_clauses: hyper_nodes,
            step_relations: Vec::new(),
            state_graph_claims: state_graph_nodes,
            probabilistic,
            task_sets: checked_task_sets,
            operation_frames,
            population_domains: model_populations.into_by_alias(),
            population_bounds,
            population_keys,
            declaration_keys,
            time_sources: self_time_sources
                .iter()
                .map(ModelTimeSource::checked_ref)
                .collect(),
            time_units: time_units.publish(),
            model_packages: model_names.by_alias(|names| names.package().to_owned()),
            model_objects: model_objects.into_by_alias(),
            model_owners: model_owners.into_by_alias(),
            owner_types,
            object_types,
            object_nodes,
            claim_populations: BTreeMap::new(),
        },
    );
    let mut graph = SourceCheckedGraph {
        checked: std::sync::Arc::new(checked),
        source,
        profile_selections: self_profile_selections,
        sources: self_sources,
        source_owners: self_source_owners,
        function_sources: self_function_sources,
        scope,
        evaluation_units,
        functions: std::sync::Arc::new(function_index),
        occurrences,
        parameter_spans,
        requirements: requirements.into(),
        function_check_modes,
        semantic_graph,
        use_captures: std::sync::Arc::new(use_captures),
        dependency_references,
        equality_producer_data,
        equality_producer_identities,
        dispatch_producer_decisions,
        form_spans,
        type_spans,
        site_spans,
        synthesized_spans,
        clause_declaration_spans,
        embedding,
        selected_views: self_selected_views,
        selected_rows: std::sync::Arc::new(self_selected_rows),
        operation_effects,
        operation_bodies,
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
        operation_clause_facts: std::sync::Arc::new(operation_clause_facts),
        type_invariant_facts: std::sync::Arc::new(type_invariant_facts),
        timed_model_facts: std::sync::Arc::new(published_timed.1),
        source_clock_members,
        source_parameter_nodes,
        clock_declaration_table: Default::default(),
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
        protocol_facts,
        protocol_order: self_protocols
            .iter()
            .map(|protocol| protocol.name.name.clone())
            .collect(),
        protocol_refusals: std::sync::Arc::new(std::mem::take(protocol_check_refusals)),
        unit_refusals: std::sync::Arc::new(unit_refusals),
        unit_refusal_region: None,
        temporal_clause_facts: std::sync::Arc::new(temporal_clause_facts),
        hyper_clause_facts: std::sync::Arc::new(hyper_clause_facts),
        finite_hyper_nodes,
        step_relation_facts: std::sync::Arc::new(Vec::new()),
        step_relation_lowerings: Vec::new(),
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
        probabilistic_facts: std::sync::Arc::new(probabilistic_facts),
        task_set_facts,
        model_non_owners,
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
        && graph.checked.checked_type_nodes().next().is_none()
        && graph.model_roots.is_empty()
    {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::EmptyPackage {
                package_name: graph.checked.package_name().to_owned(),
                sources: graph.sources.clone(),
            }),
        }]);
    }
    reward_validation::check_reward_signs(
        &graph,
        reward_evaluator,
        &mut contract_meter,
        limits.work_budget(),
    )?;
    Ok(graph)
}
