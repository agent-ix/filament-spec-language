// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Assembly stage: the checked graph built from every earlier stage's
//! output, and the checks that run over the graph as a whole.

use super::super::stage_exec::StageExec;
use super::super::*;
use super::claim_drafts::{ClaimScope, ReleasedTaskSets};
use super::environment::{Declarations, Environment, Remaining, Spans};
use super::functions::PublishedFunctions;
use super::lowering::{AnchoredTimeSources, Lowered};
use super::records::{RecordedProtocols, RecordedStage};
use super::{graph_parts, Budget, CheckRun};
use crate::check::model_spelling::ModelSpellings;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::{NodeKey, SemanticStop, Stop};
use fsl_foundation::source::provenance::RawSourceRef;
use ix_trace_rs::implements;

/// What assembly takes: what the earlier stages left for the graph.
pub(in crate::check) struct Input<'a> {
    pub(in crate::check) remaining: Remaining<()>,
    pub(in crate::check) environment: Environment<ClaimScope>,
    pub(in crate::check) spans: Spans,
    pub(in crate::check) functions: PublishedFunctions,
    pub(in crate::check) budget: Budget,
    pub(in crate::check) task_sets: ReleasedTaskSets,
    pub(in crate::check) lowered: Lowered,
    pub(in crate::check) time_sources: AnchoredTimeSources,
    pub(in crate::check) recorded: RecordedStage,
    /// The refusals kept on the unit.
    pub(in crate::check) unit_refusals: &'a [SemanticCheckRefusal],
}

/// Build the checked graph and check it. The protocol refusals move onto it;
/// the caller attaches the borrowed unit refusals after assembly succeeds.
///
/// # Errors
///
/// The refusals of the first step that refuses.
#[implements("FR-093-CON-2", "FR-503-AC-8")]
#[implements("FR-400-AC-74")]
pub(in crate::check) fn assemble(
    input: Input<'_>,
    run: &CheckRun<'_>,
    protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let Input {
        remaining,
        environment,
        spans,
        functions,
        mut budget,
        task_sets,
        lowered,
        time_sources,
        recorded,
        unit_refusals,
    } = input;
    let Remaining {
        declarations: unit,
        regions,
    } = remaining;
    let RecordedStage {
        mut records,
        clauses,
        protocols,
        claims,
    } = recorded;
    let mut scope = environment.scope.into_scope();
    let authoring = scope.authoring.take();
    let tables = environment.model_tables;
    let roots = environment.model_roots;
    let time_sources = time_sources.into_time_sources();
    let checked_syntheses = bind_plan_time_sources(
        environment.checked_syntheses,
        &time_sources,
        &budget.contract_exec,
    )
    .map_err(|stop| {
        vec![super::super::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop,
        )]
    })?;
    let task_sets = task_sets.into_task_sets();
    let checked_functions = checked_functions(
        functions.drafts,
        lowered.identities,
        lowered.function_formed,
        &budget.contract_exec,
    )
    .map_err(|stop| {
        vec![super::super::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop,
        )]
    })?;
    let unwritten = graph_parts::unwritten_members(
        unit.emit_unwritten_refinements,
        unit.emit_unwritten_timed_members,
        &unit.refinements,
        &protocols.refinements,
        &clauses.timed_models,
    );
    if !unwritten.is_empty() {
        return Err(unwritten);
    }
    let (timed_models, timed_facts): (Vec<_>, Vec<_>) = clauses
        .timed_models
        .into_iter()
        .map(timed_model::TimedModelDraft::publish)
        .unzip();
    let protocol_classes = graph_parts::protocol_classes(
        &unit.protocols,
        &protocols.protocol_places,
        &protocols.protocol_bindings,
        &protocols.checked_protocols,
        &lowered.lowered_protocol_members,
        scope.types(),
        crate::check::exact_ops::Exact::new(
            budget.contract_exec.bounds(),
            budget.contract_exec.storage(),
        ),
    )
    .map_err(|stop| {
        vec![super::super::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop,
        )]
    })?;
    let mut dependency_references = dependency_references(
        budget.contract_diagnostics.take_dependency_references(),
        &Referring {
            unit: &unit,
            regions: &regions,
            source: &environment.source,
            functions: &checked_functions,
            protocols: &protocols,
            temporal_clauses: &records.temporal_clauses,
        },
    );
    if !protocol_check_refusals.is_empty() || !unit_refusals.is_empty() {
        // A continuation graph may retain clean siblings beside a
        // refusal. It must not publish a partial package reference set.
        dependency_references.clear();
    }
    record_schedule_claims(
        &task_sets,
        &environment.package_name,
        &mut records.requirements,
        &budget.contract_exec,
    )?;
    let verification_plan_domain_keys = verification_plan_domain_keys(
        &unit,
        &environment.package_name,
        scope.model_spellings(),
        &tables.model_objects,
        &budget.contract_exec,
    )
    .map_err(|stop| {
        vec![super::super::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop,
        )]
    })?;
    let (source_clock_members, source_clock_results) = source_clock_facts(&environment.models);
    let (checked_task_sets, task_set_facts) = task_sets.publish();
    let mut refinements = Vec::with_capacity(protocols.refinements.len());
    let mut refinement_facts = Vec::with_capacity(protocols.refinements.len());
    for draft in protocols.refinements {
        let (refinement, facts) = draft
            .publish(super::super::exact_ops::Exact::new(
                budget.contract_exec.bounds(),
                budget.contract_exec.storage(),
            ))
            .map_err(|stop| {
                vec![super::super::stage_exec::stop_refusal(
                    &Location::root(Origin::Expression),
                    &stop,
                )]
            })?;
        refinements.push(refinement);
        refinement_facts.push(facts);
    }
    let (checked_protocols, protocol_facts): (Vec<_>, Vec<_>) = protocols
        .checked_protocols
        .into_iter()
        .map(protocol_clause::ProtocolDraft::publish)
        .unzip();
    let contract_exact = super::super::exact_ops::Exact::new(
        budget.contract_exec.bounds(),
        budget.contract_exec.storage(),
    );
    let at_root = |stop: Stop| {
        vec![super::super::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop,
        )]
    };
    let (probabilistic, probabilistic_facts) = records
        .probabilistic_model
        .publish(contract_exact)
        .map_err(at_root)?;
    let assurance_profile_selected = unit.profile_selections.iter().any(|profile| {
        profile::AssuranceProfile::from_identity(&profile.selection.identity).is_some()
    });
    let (published_type_invariants, type_invariant_facts) =
        publish_type_invariants(clauses.type_invariants);
    let (function_index, published_functions) = checked_functions.publish();
    let protocol_order = unit
        .protocols
        .iter()
        .map(|protocol| protocol.name.name.clone())
        .collect();
    // FR-400: finish_step_relations binds relations on this one checked graph.
    let checked = filament_checked::construct::checked_graph(
        filament_checked::construct::graph_identity(),
        filament_checked::construct::CheckedGraphParts {
            package_name: environment.package_name,
            scope: scope
                .scope_view(contract_exact.bounds(), contract_exact.storage())
                .map_err(at_root)?,
            functions: published_functions,
            dispatch_tables: environment.dispatch_tables,
            occurrences: filament_checked::construct::occurrence_map(Vec::new()),
            model_correspondence: lowered.model_correspondence,
            // A later entry for a key replaces an earlier one, as an insert
            // would: the ranking is stable and collecting keeps the last.
            type_nodes: key_order::sorted_by_key(
                functions.type_nodes,
                |(node, _)| node,
                budget.contract_exec.bounds(),
                budget.contract_exec.storage(),
            )
            .map_err(|stop| {
                vec![super::super::stage_exec::stop_refusal(
                    &Location::root(Origin::Expression),
                    &stop,
                )]
            })?
            .into_iter()
            .collect(),
            semantic_graph: filament_checked::construct::semantic_graph_projection(Vec::new()),
            node_keys: filament_checked::construct::node_key_table(
                lowered
                    .checked_node_keys
                    .into_values()
                    .map(|retained| (retained.owner, retained.keys))
                    .collect(),
            ),
            effective_limits: run.limits,
            model_selections: roots.model_selections,
            protocol_population_types: tables.protocol_population_types,
            state_clauses: records.state_clauses,
            operation_clauses: clauses.operation_clauses,
            type_invariants: published_type_invariants,
            terminals: clauses
                .terminals
                .into_iter()
                .map(terminal::TerminalDraft::publish)
                .collect(),
            timed_models,
            refinements,
            protocols: checked_protocols,
            protocol_node_keys: lowered
                .lowered_protocol_members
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
            temporal_clauses: records.temporal_clauses,
            hyper_clauses: records.hyper_nodes,
            step_relations: Vec::new(),
            state_graph_claims: records.state_graph_nodes,
            probabilistic,
            task_sets: checked_task_sets,
            operation_frames: lowered.operation_frames,
            population_domains: tables.model_populations.into_by_alias(),
            population_bounds: tables.population_bounds,
            population_keys: tables.population_keys,
            declaration_keys: tables.declaration_keys,
            time_sources: time_sources
                .iter()
                .map(|source| source.checked_ref(contract_exact.bounds(), contract_exact.storage()))
                .collect::<Result<_, _>>()
                .map_err(at_root)?,
            time_units: claims.time_units.publish(contract_exact).map_err(at_root)?,
            model_packages: tables
                .model_names
                .by_alias(|names| names.package().to_owned()),
            model_objects: tables.model_objects.into_by_alias(),
            model_owners: tables.model_owners.into_by_alias(),
            owner_types: tables.owner_types,
            object_types: tables.object_types,
            object_nodes: tables.object_nodes,
            claim_populations: BTreeMap::new(),
        },
    );
    // The retained records the graph shares with its copies.
    let retained = |stop: filament_exact::Stop| {
        vec![super::super::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop,
        )]
    };
    let (bounds, storage) = (
        budget.contract_exec.bounds(),
        budget.contract_exec.storage(),
    );
    let evaluation_units =
        filament_exact::StorageBox::admitted(lowered.evaluation_units, bounds, storage)
            .map_err(retained)?;
    let checked_syntheses =
        filament_exact::StorageBox::admitted(checked_syntheses, bounds, storage)
            .map_err(retained)?;
    let checked_hybrid_syntheses =
        filament_exact::StorageBox::admitted(claims.checked_hybrid_syntheses, bounds, storage)
            .map_err(retained)?;
    let requirements =
        claims::RequirementMap::from_records(records.requirements, bounds, storage)
            .map_err(retained)?;
    let mut graph = SourceCheckedGraph {
        checked: std::sync::Arc::new(checked),
        source: environment.source,
        profile_selections: unit.profile_selections,
        sources: unit.sources,
        source_owners: unit.source_owners,
        function_sources: unit.function_sources,
        scope,
        evaluation_units,
        functions: std::sync::Arc::new(function_index),
        occurrences: lowered.occurrences,
        parameter_spans: lowered.parameter_spans,
        requirements,
        function_check_modes: functions.function_check_modes,
        semantic_graph: lowered.semantic_graph,
        use_captures: std::sync::Arc::new(lowered.use_captures),
        dependency_references,
        equality_producer_data: lowered.equality_producer_data,
        equality_producer_identities: lowered.equality_producer_identities,
        dispatch_producer_decisions: lowered.dispatch_producer_decisions,
        clause_populations: lowered.clause_populations,
        form_spans: environment.form_spans,
        type_spans: spans.type_spans,
        site_spans: spans.site_spans,
        synthesized_spans: environment.synthesized_spans,
        clause_declaration_spans: environment.clause_declaration_spans,
        embedding: environment.embedding,
        selected_views: unit.selected_views,
        selected_rows: std::sync::Arc::new(unit.selected_rows),
        operation_effects: environment.operation_effects,
        operation_bodies: environment.operation_bodies,
        model_roots: roots.model_roots,
        model_correspondence_keys: Vec::new(),
        model_root_locations: roots.model_root_locations,
        header_layers: environment.header_layers,
        assurance_profile_selected,
        source_packages: environment.source_packages,
        source_object_identity_fields: environment.source_object_identity_fields,
        extension_selections: environment.extension_selections,
        extension_definitions: environment.extension_definitions,
        time_sources,
        time_source_root_keys: Vec::new(),
        time_units: claims.time_units,
        state_clause_facts: std::sync::Arc::new(records.state_clause_facts),
        operation_clause_facts: std::sync::Arc::new(clauses.operation_clause_facts.into()),
        type_invariant_facts: std::sync::Arc::new(type_invariant_facts),
        timed_model_facts: std::sync::Arc::new(timed_facts),
        source_clock_members,
        source_clock_results,
        source_parameter_nodes: lowered.source_parameter_nodes,
        source_value_member_nodes: lowered.source_value_member_nodes,
        source_result_nodes: lowered.source_result_nodes,
        clock_declaration_table: Default::default(),
        refinement_facts: std::sync::Arc::new(refinement_facts),
        abstractions: unit.abstractions,
        guarantee_forms: unit.guarantees,
        guarantees: Vec::new(),
        induction_forms: unit.inductions,
        inductions: Vec::new(),
        composition_forms: unit.compositions,
        compositions: Vec::new(),
        verification_plans: unit.verification_plans,
        verification_plan_domain_keys,
        temporal_subject_aliases: environment.temporal_subject_aliases,
        predicate_names: environment.predicate_names,
        model_names: tables.model_names,
        protocol_classes,
        protocol_facts,
        protocol_order,
        protocol_refusals: std::sync::Arc::new(std::mem::take(protocol_check_refusals)),
        unit_refusals: std::sync::Arc::new(Vec::new()),
        unit_refusal_region: None,
        temporal_clause_facts: std::sync::Arc::new(records.temporal_clause_facts),
        hyper_clause_facts: std::sync::Arc::new(records.hyper_clause_facts),
        finite_hyper_nodes: records.finite_hyper_nodes,
        step_relation_facts: std::sync::Arc::new(Vec::new()),
        step_relation_lowerings: Vec::new(),
        state_graph_claim_facts: std::sync::Arc::new(records.state_graph_claim_facts),
        synthesis_claims: checked_syntheses
            .iter()
            .zip(&lowered.lowered_syntheses)
            .map(|(checked, node)| {
                CheckedSynthesisClaim::new(
                    node.clone(),
                    checked.form.name.name.clone(),
                    checked.form.span,
                )
            })
            .collect(),
        syntheses: checked_syntheses,
        hybrid_syntheses: checked_hybrid_syntheses,
        hybrid_models: claims.checked_hybrid_models,
        hybrid_claims: claims.checked_hybrid_claim_list,
        hybrid_claim_sites: records.hybrid_claim_sites,
        probabilistic_facts: std::sync::Arc::new(probabilistic_facts),
        task_set_facts,
        model_non_owners: tables.model_non_owners,
        attempt_spans: regions.attempt_spans,
        abstraction: None,
    };
    finish(
        &mut graph,
        claims.checked_relations,
        lowered.lowered_relations,
        run,
        &mut budget.contract_exec,
        authoring.as_ref(),
    )?;
    if let Some(authoring) = authoring {
        authoring.settle(&graph);
    }
    Ok(retain_emission_keys(graph, &budget.contract_exec))
}

/// Retain correspondence and declared timed-root keys after graph-wide checks.
#[implements("FR-093-CON-2")]
fn retain_emission_keys(mut graph: SourceCheckedGraph, exec: &StageExec) -> SourceCheckedGraph {
    let (bounds, storage) = (exec.bounds(), exec.storage());
    // Keep formation failures on the checked owner too: emission reports
    // them at the node's position, after its preceding checks and charges.
    graph.model_correspondence_keys = graph
        .checked
        .model_selections()
        .iter()
        .map(|selection| {
            crate::value::node_path::model_correspondence_path(&selection.identity, bounds)
                .and_then(|path| {
                    crate::value::node_path::node_key(
                        graph.checked.package_name(),
                        path,
                        0,
                        bounds,
                        storage,
                    )
                })
        })
        .collect();
    graph.time_source_root_keys = graph
        .time_sources
        .iter()
        .map(|source| timed_root_key(&graph, source, exec))
        .collect();
    graph
}

/// Project each original time source only after its operation anchor is keyed.
///
/// # Errors
///
/// The kernel [`Stop`] of copying a source under `exec`.
#[implements("FR-400-AC-74")]
fn bind_plan_time_sources(
    mut syntheses: Vec<CheckedSynthesis>,
    sources: &[ModelTimeSource],
    exec: &StageExec,
) -> Result<Vec<CheckedSynthesis>, Stop> {
    for synthesis in &mut syntheses {
        let Some(facts) = synthesis.plan_facts.as_mut() else {
            continue;
        };
        if let Some(index) = facts.pending_time_source.take() {
            facts.time_source = Some(sources[index].checked_ref(exec.bounds(), exec.storage())?);
        }
    }
    Ok(syntheses)
}

#[implements("FR-850-AC-9", "FR-850-AC-18")]
fn timed_root_key(
    graph: &SourceCheckedGraph,
    source: &ModelTimeSource,
    exec: &StageExec,
) -> Option<Result<NodeKey, Stop>> {
    use crate::value::identity::Owner;
    use crate::value::node_path::{declared_path, node_key, timed_root_name, timed_root_path};

    let (bounds, storage) = (exec.bounds(), exec.storage());
    let model = graph.semantic_graph().node(source.model_node.clone())?;
    let path = match model.owner()? {
        Owner::Model(owner) => timed_root_path(owner.identity(), bounds),
        Owner::Source(owner) => (|| {
            let (authority, identity) = graph
                .mapped_original_source()
                .filter(|_| {
                    owner.authority() == graph.source().authority()
                        && owner.identity() == graph.source().identity()
                })
                .map_or((owner.authority(), owner.identity()), |original| {
                    (original.authority(), original.identity())
                });
            let authority = fsl_foundation::identifier_mangling::try_module_name(authority)
                .map_err(|refused| Stop::Semantic(SemanticStop::NodeKey(refused)))?;
            let [identity, timed] = timed_root_name(identity, bounds)?;
            declared_path(
                [authority.as_str(), identity.as_str(), timed.as_str()],
                bounds,
            )
        })(),
        Owner::ModelRoot(_) => return None,
    };
    Some(path.and_then(|path| node_key(graph.checked.package_name(), path, 0, bounds, storage)))
}

/// The checked function of each draft lowering gave an identity, in
/// declaration order.
fn checked_functions(
    drafts: Vec<(
        Signature,
        family::CheckedDeclarationBody,
        fsl_forms::DeclarationKind,
    )>,
    identities: Vec<Option<filament_exact::NodeKey>>,
    function_formed: Vec<FormedUnits>,
    exec: &StageExec,
) -> Result<CheckedFunctions, filament_exact::Stop> {
    let mut functions = Vec::with_capacity(drafts.len());
    for (((signature, body, _), identity), formed_units) in
        drafts.into_iter().zip(identities).zip(function_formed)
    {
        let Some(identity) = identity else {
            continue;
        };
        let function = super::super::checked_function(
            &signature,
            identity,
            body.body,
            body.slots,
            formed_units,
            exec.bounds(),
            exec.storage(),
        )?;
        functions.push((signature, function));
    }
    Ok(CheckedFunctions::new(functions))
}

/// The clock members and authored operation results of the admitted models.
fn source_clock_facts(
    models: &[AdmittedModel],
) -> (
    BTreeMap<filament_exact::NodeKey, SourceClockMembers>,
    BTreeMap<filament_checked::key::DeclarationKey, crate::model::spelling::SourceClockEntry>,
) {
    let members = models
        .iter()
        .flat_map(AdmittedModel::source_clock_members)
        .map(|(key, members)| (key.clone(), members.clone()))
        .collect();
    let results = models
        .iter()
        .flat_map(|model| model.source_spellings().clock_results())
        .map(|(operation, clock)| (operation.clone(), clock.clone()))
        .collect();
    (members, results)
}

/// Each type invariant published, with its FSL facts by its key.
fn publish_type_invariants(
    drafts: Vec<type_invariant::TypeInvariantDraft>,
) -> (
    Vec<filament_checked::model::type_invariant::CheckedTypeInvariant>,
    BTreeMap<type_invariant::TypeInvariantKey, type_invariant::TypeInvariantFacts>,
) {
    let mut published = Vec::with_capacity(drafts.len());
    let mut facts = BTreeMap::new();
    for draft in drafts {
        let (checked, key, found) = draft.publish();
        published.push(checked);
        facts.insert(key, found);
    }
    (published, facts)
}

/// What a dependency reference is read from.
struct Referring<'a> {
    unit: &'a Declarations<()>,
    regions: &'a DeclarationRegions,
    /// The source of a declaration with no owner of its own.
    source: &'a RawSourceRef,
    functions: &'a CheckedFunctions,
    protocols: &'a RecordedProtocols,
    temporal_clauses: &'a [CheckedTemporalClauseNode],
}

/// The unit's static references, from the typed expressions (`pending`) and
/// from its protocols, in source order with no repeats.
fn dependency_references(
    pending: Vec<PendingDependencyReference>,
    referring: &Referring<'_>,
) -> Vec<CheckedDependencyReference> {
    let Referring {
        unit,
        regions,
        source,
        functions,
        protocols,
        temporal_clauses,
    } = *referring;
    let mut dependency_references = Vec::new();
    for pending in pending {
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
                let Some(protocol) = unit.protocols.get(*protocol) else {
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
    for (source_index, form) in unit.protocols.iter().enumerate() {
        let Some(checked_index) = protocols
            .protocol_places
            .get(source_index)
            .copied()
            .flatten()
        else {
            continue;
        };
        let Some(checked) = protocols.checked_protocols.get(checked_index) else {
            continue;
        };
        let source_owner = unit
            .source_owners
            .get(&form.name.name)
            .unwrap_or(source)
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
    dependency_references
}

/// FSL FR-246-AC-4: one `schedulability` requirement record per checked
/// task-set claim, keyed by the claim's `claim` occurrence. A claim of a
/// refused task set has no node and writes none.
#[implements("FR-246-AC-4")]
fn record_schedule_claims(
    task_sets: &task_set::TaskSetsDraft,
    package_name: &str,
    requirements: &mut std::collections::HashMap<
        filament_semantic_value::provenance::OccurrenceKey,
        claims::RequirementRecord,
    >,
    exec: &StageExec,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let (bounds, storage) = (exec.bounds(), exec.storage());
    let stopped = |stop: Stop| {
        vec![super::super::stage_exec::stop_refusal(
            &root(Origin::Expression),
            &stop,
        )]
    };
    for claim in task_sets.claims() {
        let Some(occurrence) =
            task_set::schedule_claim_occurrence(claim, bounds, storage).map_err(stopped)?
        else {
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
        let boolean =
            builtin_boolean_type_key(package_name, bounds, storage).map_err(|stop| match stop {
                Stop::Semantic(SemanticStop::NodeKey(_)) => unkeyable(),
                stop => stopped(stop),
            })?;
        let mut claim_requirements = task_set::schedule_claim_requirements(claim);
        if matches!(
            claim.claim(),
            filament_checked::model::task::ScheduleClaim::Schedulable(_)
        ) && task_sets
            .releases()
            .any(|release| release.task_set() == claim.task_set())
        {
            claim_requirements = claim_requirements.for_task_product();
        }
        let record = claims::RequirementRecord::model_claim(
            claim_requirements,
            claims::wire(boolean),
            bounds,
            storage,
        )
        .map_err(stopped)?;
        match requirements.entry(occurrence) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
    }
    Ok(())
}

/// By verification plan and step, the declaration key of the step's domain.
#[implements("FR-480-AC-21")]
fn verification_plan_domain_keys(
    unit: &Declarations<()>,
    package_name: &str,
    spellings: &ModelSpellings,
    model_objects: &ModelTypeTable,
    exec: &StageExec,
) -> Result<Vec<Vec<Option<filament_checked::key::DeclarationKey>>>, Stop> {
    let mut plans = Vec::with_capacity(unit.verification_plans.len());
    for plan in &unit.verification_plans {
        // FR-480-AC-21: a domain `N::T` is the `T` of the package the
        // plan's own unit binds `N` to.
        let owner = unit.source_owners.get(&plan.name.name);
        let mut steps = Vec::with_capacity(plan.steps.len());
        for step in &plan.steps {
            let (alias, object) = step
                .domain
                .name
                .split_once("::")
                .unwrap_or(("", step.domain.name.as_str()));
            let object =
                match Identifier::construct(object.to_owned(), exec.bounds(), exec.storage()) {
                    Ok(object) => object,
                    Err(Stop::Semantic(SemanticStop::InvalidIdentifier)) => {
                        steps.push(None);
                        continue;
                    }
                    Err(stop) => return Err(stop),
                };
            let package = spellings.package_identity(owner, alias);
            steps.push(
                model_objects
                    .read(alias, package)
                    .and_then(|objects| objects.get(&object))
                    .cloned()
                    .or_else(|| {
                        unit.unit_alias_names
                            .iter()
                            .any(|name| name == &step.domain.name)
                            .then(|| filament_checked::key::DeclarationKey {
                                package: package_name.to_owned(),
                                node: step.domain.name.clone(),
                            })
                    }),
            );
        }
        plans.push(steps);
    }
    Ok(plans)
}

/// The checks that run over the built graph, which also bind what they derive
/// to it: until each has run, the graph's relation, guarantees, inductions,
/// compositions, step relations and clock table are empty.
///
/// # Errors
///
/// The refusals of the first check that refuses.
fn finish(
    graph: &mut SourceCheckedGraph,
    checked_relations: Vec<hyper_clause::RelationDraft>,
    lowered_relations: Vec<lowering::LoweredStepRelation>,
    run: &CheckRun<'_>,
    exec: &mut StageExec,
    authoring: Option<&super::AuthoringObservation>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    graph.check_clock_declaration_table(super::super::exact_ops::Exact::new(
        exec.bounds(),
        exec.storage(),
    ))?;
    // FR-304: the unit's `abstraction` declarations check to the one
    // relation the package carries.
    match graph.check_declared_abstraction(super::super::exact_ops::Exact::new(
        exec.bounds(),
        exec.storage(),
    )) {
        Ok(relation) => graph.abstraction = relation,
        Err(found) => {
            return Err(found
                .into_iter()
                .map(|(index, refusal)| {
                    let location = graph.abstraction_location(index);
                    match refusal {
                        AbstractionRefusal::Stopped(stop) => {
                            super::super::stage_exec::stop_refusal(&location, &stop)
                        }
                        refusal => SemanticCheckRefusal {
                            location,
                            cause: Box::new(CheckCause::Abstraction(Box::new(refusal))),
                        },
                    }
                })
                .collect());
        }
    }
    // FSpec FR-490: the unit's `guarantee` declarations check against the
    // relation and the temporal clauses.
    let derived = graph
        .derive_guarantees(super::super::exact_ops::Exact::new(
            exec.bounds(),
            exec.storage(),
        ))
        .map_err(|(index, stop)| {
            vec![super::super::stage_exec::stop_refusal(
                &graph.guarantee_location(index),
                &stop,
            )]
        })?;
    match derived {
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
    let compositions = graph
        .check_declared_compositions(super::super::exact_ops::Exact::new(
            exec.bounds(),
            exec.storage(),
        ))
        .map_err(|(index, stop)| {
            vec![super::super::stage_exec::stop_refusal(
                &graph.composition_location(index),
                &stop,
            )]
        })?;
    match compositions {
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
    finish_step_relations(
        graph,
        checked_relations,
        lowered_relations,
        authoring,
        super::super::exact_ops::Exact::new(exec.bounds(), exec.storage()),
    )?;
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
    reward_validation::check_reward_signs(graph, run.reward_evaluator, exec)?;
    Ok(())
}
