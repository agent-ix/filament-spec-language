// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Lowering stage: every checked declaration lowered into the one
//! semantic graph, callee before caller.

use super::super::*;
use super::claim_drafts::{CheckedTemporal, ClaimDrafts, ClaimScope};
use super::clauses::Clauses;
use super::environment::{Declarations, Environment, Spans};
use super::functions::Functions;
use super::protocols::{GatedClauses, Protocols};
use super::{graph_parts, original_protocol_index, unlowered, Budget, CheckRun};
use filament_checked::model::operation::OperationDeclaration;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::CheckedBody;
use filament_exact::{EffectiveId, NodeKey};
use fsl_foundation::Span;
use ix_trace_rs::implements;

/// A probabilistic claim's node, its over-node and its statement.
pub(in crate::check) type LoweredProbabilisticClaim =
    (NodeKey, Option<NodeKey>, probabilistic::Statement);

/// A lowered terminal: its index, its model and package, and its node.
pub(in crate::check) type LoweredTerminal = (usize, (String, String), NodeKey);

/// What lowering produced.
pub(in crate::check) struct Lowered {
    pub(in crate::check) occurrences: family::DeclarationOccurrences<Location>,
    pub(in crate::check) evaluation_units: FormedUnits,
    pub(in crate::check) function_formed: Vec<FormedUnits>,
    pub(in crate::check) semantic_graph: SemanticGraph,
    pub(in crate::check) checked_node_keys:
        BTreeMap<filament_checked::BodyLookupKey, lowering::CheckedNodeKeys>,
    pub(in crate::check) parameter_spans: BTreeMap<(NodeKey, filament_exact::Origin), Span>,
    pub(in crate::check) source_parameter_nodes: BTreeMap<(NodeKey, String, String), NodeKey>,
    pub(in crate::check) source_value_member_nodes: BTreeMap<(NodeKey, String), NodeKey>,
    pub(in crate::check) source_result_nodes: BTreeMap<(NodeKey, String), NodeKey>,
    pub(in crate::check) use_captures: lowering::use_capture::Captures,
    pub(in crate::check) equality_producer_data:
        BTreeMap<(NodeKey, Location), ir::EqualityProducerData>,
    pub(in crate::check) equality_producer_identities:
        BTreeMap<(NodeKey, Location), ir::EqualityProducerIdentity>,
    pub(in crate::check) dispatch_producer_decisions:
        BTreeMap<(NodeKey, Location), ir::DispatchProducerDecision>,
    pub(in crate::check) clause_populations: BTreeMap<Location, ClausePopulationAuthority>,
    pub(in crate::check) model_correspondence:
        filament_checked::model::correspondence::ModelCorrespondence,
    pub(in crate::check) identities: Vec<Option<NodeKey>>,
    pub(in crate::check) operation_frames: Vec<CheckedOperationFrame>,
    pub(in crate::check) lowered_protocol_members:
        BTreeMap<String, lowering::AdmittedProtocolMembers>,
    pub(in crate::check) lowered_relations: Vec<lowering::LoweredStepRelation>,
    pub(in crate::check) lowered_syntheses: Vec<NodeKey>,
}

/// The lowered nodes only the Records stage reads, which it consumes.
pub(in crate::check) struct RecordInputs {
    pub(in crate::check) binders: BTreeMap<claims::BinderSite, NodeKey>,
    pub(in crate::check) lowered_clause_keys: Vec<NodeKey>,
    pub(in crate::check) settled_clauses: Vec<lowering::LoweredClause>,
    pub(in crate::check) settled_attempts: Vec<Vec<lowering::LoweredAttempt>>,
    pub(in crate::check) settled_templates: Vec<Vec<lowering::LoweredAttempt>>,
    pub(in crate::check) settled_temporal_keys: Option<Vec<NodeKey>>,
    pub(in crate::check) attempt_locations: Vec<Vec<Location>>,
    pub(in crate::check) template_locations: Vec<Vec<Location>>,
    pub(in crate::check) lowered_temporal: Vec<Option<lowering::LoweredTemporalClause>>,
    pub(in crate::check) lowered_hyper: Vec<lowering::LoweredHyperClause>,
    pub(in crate::check) lowered_finite_hyper: Vec<lowering::LoweredFiniteHyperClause>,
    pub(in crate::check) lowered_state_graph: Vec<lowering::LoweredStateGraphClaim>,
    pub(in crate::check) lowered_rewards: Vec<Option<lowering::LoweredReward>>,
    pub(in crate::check) lowered_probabilistic: Option<Vec<LoweredProbabilisticClaim>>,
    pub(in crate::check) lowered_hybrid_claims: Vec<(usize, lowering::LoweredHybridClaim)>,
    pub(in crate::check) lowered_terminals: Vec<LoweredTerminal>,
    pub(in crate::check) refinement_booleans: BTreeMap<String, NodeKey>,
}

/// The clauses with their formed units drained and their timed models and
/// type invariants carrying their lowered nodes.
pub(in crate::check) struct LoweredClauses(Clauses);

impl LoweredClauses {
    pub(in crate::check) fn into_clauses(self) -> Clauses {
        self.0
    }
}

/// The protocols and refinements with their nodes keyed and their `related`
/// ends under their emitted names.
pub(in crate::check) struct LoweredProtocols(Protocols);

impl LoweredProtocols {
    pub(in crate::check) fn into_protocols(self) -> Protocols {
        self.0
    }
}

/// The claim drafts with their formed units drained.
pub(in crate::check) struct LoweredClaimDrafts(ClaimDrafts);

impl LoweredClaimDrafts {
    pub(in crate::check) fn into_claims(self) -> ClaimDrafts {
        self.0
    }
}

/// The time sources with each tick operation's anchor keyed.
pub(in crate::check) struct AnchoredTimeSources(Vec<ModelTimeSource>);

impl AnchoredTimeSources {
    pub(in crate::check) fn time_sources(&self) -> &[ModelTimeSource] {
        &self.0
    }

    pub(in crate::check) fn into_time_sources(self) -> Vec<ModelTimeSource> {
        self.0
    }
}

/// The stage's output, with the hand-overs it made.
pub(in crate::check) struct LoweredStage {
    pub(in crate::check) lowered: Lowered,
    pub(in crate::check) record_inputs: RecordInputs,
    pub(in crate::check) clauses: LoweredClauses,
    pub(in crate::check) protocols: LoweredProtocols,
    pub(in crate::check) claims: LoweredClaimDrafts,
    pub(in crate::check) time_sources: AnchoredTimeSources,
}

/// The earlier outputs the stage reads or adds to.
pub(in crate::check) struct Earlier<'a> {
    pub(in crate::check) unit: &'a Declarations<()>,
    pub(in crate::check) regions: &'a DeclarationRegions,
    pub(in crate::check) environment: &'a Environment<ClaimScope>,
    pub(in crate::check) functions: &'a mut Functions,
    pub(in crate::check) spans: &'a mut Spans,
}

/// The earlier outputs the stage rewrites and hands on under new types.
pub(in crate::check) struct Rewritten {
    pub(in crate::check) clauses: GatedClauses,
    pub(in crate::check) protocols: Protocols,
    pub(in crate::check) claims: ClaimDrafts,
    pub(in crate::check) time_sources: Vec<ModelTimeSource>,
}

type Draft = (
    Signature,
    family::CheckedDeclarationBody,
    fsl_forms::DeclarationKind,
);

/// What every step of the stage lowers from and adds to.
struct Work<'a> {
    unit: &'a Declarations<()>,
    environment: &'a Environment<ClaimScope>,
    drafts: &'a [Draft],
    type_nodes: &'a mut Vec<(NodeKey, CheckedTypeNode)>,
    spans: &'a mut Spans,
    cancel: &'a Cancel,
    protocol_check_refusals: &'a mut Vec<ProtocolCheckRefusal>,
    clauses: Clauses,
    protocols: Protocols,
    claims: ClaimDrafts,
    time_sources: Vec<ModelTimeSource>,
    /// The stage's refusals, in the order they are reported.
    refusals: Vec<SemanticCheckRefusal>,
}

/// A step reached a refusal that ends the check.
struct Halt;

/// What the termination check and unit formation give lowering.
struct Prepared {
    units: filament_semantic_value::quantity::UnitTable,
    evaluation_units: FormedUnits,
    function_edges: Vec<(Vec<usize>, Vec<usize>)>,
    function_formed: Vec<FormedUnits>,
    locations: Vec<Location>,
}

/// What lowering in dependency order leaves for the later steps.
struct Ordered {
    temporal_positions: BTreeMap<usize, usize>,
    deferred_protocol_fairness: BTreeSet<usize>,
    lowered_temporal: Vec<Option<lowering::LoweredTemporalClause>>,
}

/// The dependency edges of the protocols and temporal clauses, and the
/// temporal clauses that wait for protocol nodes.
struct FairnessPlan {
    temporal_positions: BTreeMap<usize, usize>,
    protocol_edges: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)>,
    temporal_edges: Vec<(Vec<usize>, Vec<usize>)>,
    deferred_protocol_fairness: BTreeSet<usize>,
}

/// A `align skip` operation: its clause, source order, declaring type,
/// declaration and site.
type SkippedOperation<'a> = (usize, usize, EffectiveId, &'a OperationDeclaration, Location);

/// A relation execution's declaring type, operation and site.
type RelationOperation<'a> = (EffectiveId, &'a OperationDeclaration, Location);

/// The locations and resolved operations the clause steps lower against.
struct Sites<'a> {
    clause_locations: Vec<Location>,
    clause_name_locations: Vec<Location>,
    reference_locations: Vec<Location>,
    attempt_locations: Vec<Vec<Location>>,
    attempt_reference_locations: Vec<Vec<Location>>,
    template_locations: Vec<Vec<Location>>,
    hyper_skipped: Vec<SkippedOperation<'a>>,
    relation_operations: Vec<Vec<RelationOperation<'a>>>,
}

/// The nodes of the state clauses, attempts and compensation templates.
struct ClauseNodes {
    lowered_clauses: Vec<Option<lowering::LoweredClause>>,
    lowered_attempts: Vec<Vec<Option<lowering::LoweredAttempt>>>,
    lowered_templates: Vec<Vec<Option<lowering::LoweredAttempt>>>,
}

/// The nodes of the claim families.
struct ClaimNodes {
    lowered_hyper: Vec<lowering::LoweredHyperClause>,
    lowered_finite_hyper: Vec<lowering::LoweredFiniteHyperClause>,
    lowered_state_graph: Vec<lowering::LoweredStateGraphClaim>,
    lowered_syntheses: Vec<NodeKey>,
    lowered_rewards: Vec<Option<lowering::LoweredReward>>,
    lowered_probabilistic: Option<Vec<LoweredProbabilisticClaim>>,
    lowered_hybrid_claims: Vec<(usize, lowering::LoweredHybridClaim)>,
}

/// Everything the steps lowered before the graph is finished.
struct Nodes<'a> {
    sites: Sites<'a>,
    clauses: ClauseNodes,
    claims: ClaimNodes,
    abstraction_operation_frames: Vec<(
        filament_checked::model::operation::ClauseOperation,
        lowering::OperationBinding,
    )>,
    lowered_temporal: Vec<Option<lowering::LoweredTemporalClause>>,
    lowered_relations: Vec<lowering::LoweredStepRelation>,
    lowered_terminals: Vec<LoweredTerminal>,
    refinement_booleans: BTreeMap<String, NodeKey>,
}

/// Lower every checked declaration of the unit, drawing on `budget`.
///
/// This takes the gated clauses, the protocols, the claim drafts and the time
/// sources, and returns them as [`LoweredClauses`], [`LoweredProtocols`],
/// [`LoweredClaimDrafts`] and [`AnchoredTimeSources`]. A protocol whose
/// lowering refuses is added to `protocol_check_refusals`.
///
/// # Errors
///
/// The termination refusals; else every refusal up to the first one that ends
/// the check.
pub(in crate::check) fn check(
    earlier: Earlier<'_>,
    rewritten: Rewritten,
    budget: &mut Budget,
    run: &CheckRun<'_>,
    protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
) -> Result<LoweredStage, Vec<SemanticCheckRefusal>> {
    let Earlier {
        unit,
        regions,
        environment,
        functions,
        spans,
    } = earlier;
    let Rewritten {
        clauses,
        protocols,
        claims,
        time_sources,
    } = rewritten;
    let mut work = Work {
        unit,
        environment,
        drafts: &functions.drafts,
        type_nodes: &mut functions.type_nodes,
        spans,
        cancel: &run.cancel,
        protocol_check_refusals,
        clauses: clauses.into_clauses(),
        protocols,
        claims,
        time_sources,
        refusals: Vec::new(),
    };
    let exec = run.stage_exec();
    let prepared = prepare(
        &mut work,
        crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
    )?;
    let mut occurrences = family::DeclarationOccurrences::default();
    let mut lowering = lowering::Lowering::new_with_source_owners(
        environment.scope.scope(),
        &environment.owner,
        &environment.source_owners,
        &environment.models,
        &environment.dispatch_tables,
        prepared.units,
        environment.protocol_profile.as_ref(),
        work.drafts.len(),
        &mut occurrences,
        &mut budget.contract_exec,
        &environment.package_name,
    )
    .with_node_limit(run.limits.nodes(), budget.nodes_used);
    let nodes = lower_all(
        &mut lowering,
        &mut work,
        &prepared.function_edges,
        &prepared.locations,
        &environment.checked_syntheses,
    );
    let Ok(nodes) = nodes else {
        return Err(work.refusals);
    };
    let generated = lowering::generated_location();
    let finished = lowering
        .finish(&generated)
        .map_err(|refusal| vec![refusal])?;
    let (lowered, record_inputs) = settle(
        &mut work,
        regions,
        finished,
        occurrences,
        nodes,
        (prepared.evaluation_units, prepared.function_formed),
        &budget.contract_exec,
    )?;
    Ok(LoweredStage {
        lowered,
        record_inputs,
        clauses: LoweredClauses(work.clauses),
        protocols: LoweredProtocols(work.protocols),
        claims: LoweredClaimDrafts(work.claims),
        time_sources: AnchoredTimeSources(work.time_sources),
    })
}

/// Lower every declaration into `lowering`, step by step.
#[implements("FR-105-AC-20", "FR-105-AC-21")]
fn lower_all<'l, 'w>(
    lowering: &mut lowering::Lowering<'l>,
    work: &mut Work<'w>,
    function_edges: &[(Vec<usize>, Vec<usize>)],
    locations: &[Location],
    checked_syntheses: &'l [CheckedSynthesis],
) -> Result<Nodes<'w>, Halt> {
    lower_model_roots(lowering, work);
    let mut ordered = lower_in_order(lowering, work, function_edges, locations);
    lower_imported_operation_clauses(lowering, work)?;
    let sites = operation_sites(work);
    let (hyper_align, abstraction_operation_frames) = lower_anchors(lowering, work, &sites)?;
    let clauses = lower_clauses_and_attempts(lowering, work, &sites);
    let lowered_relations = lower_relations(lowering, work, &sites, &clauses)?;
    let attempt_nodes_written = lower_attempt_protocols(lowering, work, &clauses, &mut ordered)?;
    key_protocols(lowering, work, attempt_nodes_written)?;
    let claims = lower_claims(lowering, work, &hyper_align, checked_syntheses)?;
    let lowered_terminals = lower_declarations(lowering, work, &sites.clause_locations)?;
    let refinement_booleans = lower_refinements(lowering, work)?;
    Ok(Nodes {
        sites,
        clauses,
        claims,
        abstraction_operation_frames,
        lowered_temporal: ordered.lowered_temporal,
        lowered_relations,
        lowered_terminals,
        refinement_booleans,
    })
}

/// Lower retained imported bodies through the same state-clause binder,
/// expression and capture machinery as unit clauses, without unit names or records.
#[implements("FR-105-AC-20", "FR-105-AC-21")]
fn lower_imported_operation_clauses(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
) -> Result<(), Halt> {
    for clause in &work.clauses.operation_clauses {
        let key = operation_clause::operation_clause_key(clause);
        let Some(facts) = work.clauses.operation_clause_facts.get(&key) else {
            return Err(Halt);
        };
        let location = Location::root(operation_clause::operation_clause_origin(clause));
        let kind = match clause.kind() {
            filament_semantic_value::location::OperationClauseKind::Requires => {
                filament_semantic_value::temporal::StateClauseKind::Precondition
            }
            filament_semantic_value::location::OperationClauseKind::Ensures => {
                filament_semantic_value::temporal::StateClauseKind::Postcondition
            }
        };
        let Ok(position) = u64::try_from(clause.position()) else {
            return Err(Halt);
        };
        let input = lowering::StateClauseInput {
            kind,
            location: &location,
            name_location: &location,
            context: clause.declaring().clone(),
            anchor: Some(lowering::AnchorInput {
                declaring: facts.operation.declaring().clone(),
                operation: facts.operation.declaration(),
                location: &location,
                reference: &location,
            }),
            parameters: clause.parameters(),
            body: clause.body().root(),
            body_slots: &facts.slot_names,
            population_types: &facts.population_types,
            claims: &[],
            census_populations: None,
            bound_populations: None,
            execution_point: None,
            imported_operation_position: Some(position),
        };
        if let Err(refusal) = lowering.state_clause(&input) {
            work.refusals.push(refusal);
            return Err(Halt);
        }
    }
    Ok(())
}

/// Refuse a function group that does not terminate, then form the package's
/// units and each function's own.
#[implements("FR-105-AC-20")]
fn prepare(
    work: &mut Work<'_>,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<Prepared, Vec<SemanticCheckRefusal>> {
    let stopped = |stop: filament_exact::Stop| {
        vec![crate::check::stage_exec::stop_refusal(
            &root(Origin::Expression),
            &stop,
        )]
    };
    let copy = |table: &filament_semantic_value::quantity::UnitTable| {
        table
            .checked_copy(exact.bounds(), exact.storage())
            .map_err(stopped)
    };
    let Work {
        environment,
        drafts,
        clauses,
        protocols,
        claims,
        refusals: carried,
        ..
    } = work;
    let drafts = *drafts;
    let scope = environment.scope.scope();
    let typed_clauses = &mut clauses.typed_clauses;
    let checked_protocols = &mut protocols.checked_protocols;
    let protocol_places = &protocols.protocol_places;
    let probabilistic_formed_units = std::mem::take(&mut claims.probabilistic_formed_units);
    let ClaimDrafts {
        checked_temporal,
        checked_hyper,
        checked_finite_hyper,
        checked_state_graph_claims,
        ..
    } = claims;
    let members: Vec<termination::TerminationSubject<'_>> = drafts
        .iter()
        .map(|(signature, body, _)| termination::TerminationSubject {
            name: &signature.name,
            parameters: &signature.parameters,
            measure: body.measure.as_ref().map(CheckedBody::root),
            calls: &body.calls,
        })
        .collect();
    let mut refusals = termination::check(&members, exact);
    if !refusals.is_empty() {
        return Err(refusals);
    }
    // FR-092/FR-093: lower every function to FR-322 nodes
    // and key them, each callee before its callers, and record every
    // node's source occurrences (FR-062-AC-2/FR-065-AC-3's
    // occurrence-keyed source map). A function's identity is its
    // function node's key; a call's is its `expression` node's key.
    let locations: Vec<Location> = drafts
        .iter()
        .enumerate()
        .map(|(index, (signature, _, _))| body_location(index, &signature.name))
        .collect();
    // What each function's key hashes besides its own body: the
    // functions it calls and the protocols it refers to.
    let function_edges: Vec<(Vec<usize>, Vec<usize>)> = drafts
        .iter()
        .map(|(_, body, _)| {
            let mut callees = body.body.root().callees();
            let mut protocols = body.body.root().protocol_references();
            if let Some(measure) = &body.measure {
                callees.extend(measure.root().callees());
                protocols.extend(measure.root().protocol_references());
            }
            let protocols = protocols
                .into_iter()
                .filter_map(|source| protocol_places.get(source).copied().flatten())
                .collect();
            (callees, protocols)
        })
        .collect();
    // FR-094: the package's units and every compound unit typing formed,
    // kept until lowering has keyed each one's type node.
    let mut units = copy(scope.types().units())?;
    units.append(probabilistic_formed_units);
    for (_, body, _) in drafts.iter() {
        units.append(copy(&body.formed_units)?);
    }
    for synthesis in &environment.checked_syntheses {
        units.append(copy(&synthesis.formed_units)?);
    }
    for clause in typed_clauses.iter_mut() {
        units.append(std::mem::take(&mut clause.formed_units));
    }
    for facts in clauses.operation_clause_facts.values_mut() {
        units.append(std::mem::take(&mut facts.formed_units));
    }
    for (_, _, conditions) in checked_temporal.iter_mut() {
        for condition in conditions.all_mut() {
            units.append(std::mem::take(&mut condition.formed_units));
        }
    }
    for clause in checked_hyper.iter_mut() {
        for table in clause.take_formed_units() {
            units.append(table);
        }
    }
    for clause in checked_finite_hyper.iter_mut() {
        units.append(clause.take_formed_units());
    }
    for claim in checked_state_graph_claims.iter_mut() {
        for table in claim.take_formed_units() {
            units.append(table);
        }
    }
    for protocol in checked_protocols.iter_mut() {
        units.append(std::mem::take(&mut protocol.obligation_units));
        units.append(std::mem::take(&mut protocol.slots.formed_units));
    }
    let evaluation_units = match super::identify_formed_units(&units, exact).map_err(stopped)? {
        Ok(formed) => formed,
        Err(identity) => {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::Identity(identity)),
            });
            FormedUnits::default()
        }
    };
    let function_formed: Vec<FormedUnits> = drafts
        .iter()
        .zip(&locations)
        .map(|((_, body, _), location)| {
            Ok(
                match super::identify_formed_units(&body.formed_units, exact)
                    .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(location, &stop)])?
                {
                    Ok(formed) => formed,
                    Err(identity) => {
                        refusals.push(SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::Identity(identity)),
                        });
                        FormedUnits::default()
                    }
                },
            )
        })
        .collect::<Result<_, Vec<SemanticCheckRefusal>>>()?;
    *carried = refusals;
    Ok(Prepared {
        units,
        evaluation_units,
        function_edges,
        function_formed,
        locations,
    })
}

/// Root the selected models' relationship, object and enum declarations.
fn lower_model_roots(lowering: &mut lowering::Lowering<'_>, work: &mut Work<'_>) {
    let models = work.environment.models.as_slice();
    let refusals = &mut work.refusals;
    // Relationship declarations are model graph roots. No existing
    // checked value type names one, so root them before lowering the
    // unit's functions; otherwise the relation family disappears from
    // the package even though the selected model declares it.
    let relationship_locations: BTreeMap<String, Location> = models
        .iter()
        .filter_map(|model| {
            let alias = model.alias()?.to_owned();
            Some((alias.clone(), root(Origin::TypeDeclaration { name: alias })))
        })
        .collect();
    if let Err(refusal) = lowering.relationship_nodes(&relationship_locations) {
        refusals.push(refusal);
    }
    // Native selected-document projection needs object declarations even
    // when only an unused population or another model member names them.
    if let Err(refusal) = lowering.selected_object_nodes(&relationship_locations) {
        refusals.push(refusal);
    }
    if let Err(refusal) = lowering.selected_enum_nodes(&relationship_locations) {
        refusals.push(refusal);
    }
}

/// The dependency edges lowering orders the protocols and temporal clauses by.
fn fairness_plan(
    protocol_list: &[lowering::ProtocolInput<'_>],
    checked_temporal: &[CheckedTemporal],
    protocol_places: &[Option<usize>],
    signatures: &Signatures,
) -> FairnessPlan {
    let temporal_positions: BTreeMap<usize, usize> = checked_temporal
        .iter()
        .enumerate()
        .map(|(dense, (source, _, _))| (*source, dense))
        .collect();
    let mut protocol_edges: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> = protocol_list
        .iter()
        .map(|protocol| {
            let (functions, source_protocols, required) = protocol.dependencies();
            let protocols = source_protocols
                .into_iter()
                .filter_map(|source| protocol_places.get(source).copied().flatten())
                .collect();
            let required = required
                .iter()
                .filter_map(|source| temporal_positions.get(source).copied())
                .collect();
            (functions, protocols, required)
        })
        .collect();
    // A predicate join is a checked function reference even though the
    // function's public node key is attached after lowering. Include its
    // declaration edge now so protocol/function cycles enter the same
    // SCC before either side is keyed.
    for (protocol_index, protocol) in protocol_list.iter().enumerate() {
        for pending in &protocol.checked.pending_predicate_joins {
            if let Some(function) = signatures.position(&pending.name) {
                protocol_edges[protocol_index].0.push(function);
            }
        }
        protocol_edges[protocol_index].0.sort_unstable();
        protocol_edges[protocol_index].0.dedup();
    }
    let temporal_edges: Vec<(Vec<usize>, Vec<usize>)> = checked_temporal
        .iter()
        .map(|(_, checked, conditions)| {
            let mut functions = Vec::new();
            let mut protocols = Vec::new();
            for condition in conditions.all() {
                let root = condition.body.root();
                functions.extend(root.callees());
                protocols.extend(
                    root.protocol_references()
                        .into_iter()
                        .filter_map(|source| protocol_places.get(source).copied().flatten()),
                );
            }
            for fairness in checked.0.protocol_fairness() {
                if let Some(index) = protocol_list
                    .iter()
                    .position(|protocol| protocol.form.name.name == fairness.protocol())
                {
                    protocols.push(index);
                }
            }
            functions.sort_unstable();
            functions.dedup();
            protocols.sort_unstable();
            protocols.dedup();
            (functions, protocols)
        })
        .collect();
    let deferred_protocol_fairness: BTreeSet<usize> = checked_temporal
        .iter()
        .enumerate()
        .filter_map(|(dense, (source, checked, conditions))| {
            // FSpec FR-828: a clause that reads a step of a protocol with
            // attempts lowers after the protocol's nodes are settled.
            let reads_attempts = conditions.all().any(|condition| {
                condition
                    .body
                    .root()
                    .step_read_protocols()
                    .into_iter()
                    .any(|read| {
                        protocol_places
                            .get(read)
                            .copied()
                            .flatten()
                            .and_then(|place| protocol_list.get(place))
                            .is_some_and(|protocol| {
                                protocol
                                    .checked
                                    .controls
                                    .controls()
                                    .iter()
                                    .any(|control| control.step() == filament_checked::model::protocol::ControlStep::Attempt)
                                    || !protocol.checked.obligations.compensations().is_empty()
                            })
                    })
            });
            if reads_attempts {
                return Some(dense);
            }
            checked
                .0
                .protocol_fairness()
                .iter()
                .any(|fairness| {
                    protocol_list
                        .iter()
                        .find(|protocol| protocol.form.name.name == fairness.protocol())
                        .is_some_and(|protocol| {
                            protocol
                                .checked
                                .controls
                                .controls()
                                .iter()
                                .any(|control| control.step() == filament_checked::model::protocol::ControlStep::Attempt)
                                || !protocol.checked.obligations.compensations().is_empty()
                                // QSL-4214: the protocol lists this clause in
                                // `requires temporal`, so its clause waits for
                                // the nodes the targets name.
                                || protocol
                                    .checked
                                    .requirements
                                    .iter()
                                    .any(|requirement| requirement.temporal() == *source)
                        })
                })
                .then_some(dense)
        })
        .collect();
    FairnessPlan {
        temporal_positions,
        protocol_edges,
        temporal_edges,
        deferred_protocol_fairness,
    }
}

/// FR-092/FR-093: lower the functions, protocols and temporal clauses, each
/// callee and referenced protocol keyed before its referrer.
fn lower_in_order(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
    function_edges: &[(Vec<usize>, Vec<usize>)],
    locations: &[Location],
) -> Ordered {
    let Work {
        unit,
        environment,
        drafts,
        spans,
        protocol_check_refusals,
        protocols,
        claims,
        refusals,
        ..
    } = work;
    let drafts = *drafts;
    let self_protocols = &unit.protocols;
    let self_emit_unwritten_protocols = unit.emit_unwritten_protocols;
    let signatures = &environment.signatures;
    let function_parameter_spans = &environment.function_parameter_spans;
    let model_clauses = &environment.model_clauses;
    let population_targets = &environment.population_targets;
    let result_population_targets = &environment.result_population_targets;
    let Spans {
        site_spans,
        type_spans,
    } = &mut **spans;
    let checked_protocols = &protocols.checked_protocols;
    let protocol_places = &protocols.protocol_places;
    let checked_temporal = &claims.checked_temporal;
    // FR-092/FR-093: the functions and the protocols are lowered in
    // dependency order, each node's callees and referenced protocols
    // keyed before it.
    for (protocol, place) in self_protocols.iter().zip(protocol_places.iter()) {
        let Some(checked) = place.and_then(|place| checked_protocols.get(place)) else {
            continue;
        };
        register_protocol_sites(protocol, checked, &mut *type_spans, &mut *site_spans);
    }
    let protocol_inputs =
        match protocol_reference::inputs(self_protocols, protocol_places, checked_protocols) {
            Ok(inputs) => Some(inputs),
            Err(refusal) => {
                refusals.push(refusal);
                None
            }
        };
    let protocol_list: &[lowering::ProtocolInput<'_>] = protocol_inputs.as_deref().unwrap_or(&[]);
    lowering.begin_protocols(
        self_protocols
            .iter()
            .map(|protocol| protocol.name.name.clone())
            .collect(),
    );
    let FairnessPlan {
        temporal_positions,
        protocol_edges,
        temporal_edges,
        deferred_protocol_fairness,
    } = fairness_plan(protocol_list, checked_temporal, protocol_places, signatures);
    lowering.defer_protocols_for_fairness(
        protocol_list
            .iter()
            .filter(|protocol| {
                protocol.checked.requirements.iter().any(|requirement| {
                    temporal_positions
                        .get(&requirement.temporal())
                        .is_some_and(|dense| deferred_protocol_fairness.contains(dense))
                })
            })
            .map(|protocol| protocol.source_index)
            .collect(),
    );
    let order = lowering::dependency_order(function_edges, &protocol_edges, &temporal_edges);
    let mut lower_protocol = |lowering: &mut lowering::Lowering<'_>,
                              _refusals: &mut Vec<SemanticCheckRefusal>,
                              index: usize,
                              cyclic: bool| {
        let Some(protocol) = protocol_list.get(index) else {
            return;
        };
        match lowering.protocol_node_step(protocol.source_index, protocol, cyclic) {
            // The refusal of a protocol with an unwritten construct is
            // this check's emission gate, as the refinement's is.
            Ok(unsupported) => {
                if !self_emit_unwritten_protocols && !unsupported.is_empty() {
                    protocol_check_refusals.push(ProtocolCheckRefusal {
                        declaration: protocol.form.name.name.clone(),
                        source_index: protocol.source_index,
                        declaration_span: protocol.form.name.span,
                        refusals: unsupported,
                    });
                }
            }
            Err(refusal) => protocol_check_refusals.push(ProtocolCheckRefusal {
                declaration: protocol.form.name.name.clone(),
                source_index: protocol.source_index,
                declaration_span: protocol.form.name.span,
                refusals: vec![refusal],
            }),
        }
    };
    let lower_functions = |lowering: &mut lowering::Lowering<'_>,
                           refusals: &mut Vec<SemanticCheckRefusal>,
                           group: &lowering::FunctionGroup,
                           in_cycle: bool| {
        let inputs: Vec<lowering::FunctionInput<'_>> = group
            .members
            .iter()
            .filter_map(|&index| {
                let (signature, body, kind) = drafts.get(index)?;
                Some(lowering::FunctionInput {
                    name: &signature.name,
                    kind: *kind,
                    location: &locations[index],
                    parameters: &signature.parameters,
                    parameter_spans: function_parameter_spans
                        .get(index)
                        .and_then(|spans| spans.as_deref()),
                    result: &signature.result,
                    body: body.body.root(),
                    body_slots: &body.slot_names,
                    measure: body.measure.as_ref().map(CheckedBody::root),
                    measure_slots: &body.measure_slot_names,
                    population_targets: population_targets
                        .get(index)
                        .map(Vec::as_slice)
                        .unwrap_or_default(),
                    result_population_target: result_population_targets
                        .get(index)
                        .cloned()
                        .flatten(),
                    clause: model_clauses.get(&index),
                })
            })
            .collect();
        if in_cycle {
            refusals.extend(lowering.function_group_in_cycle(group, &inputs));
        } else {
            refusals.extend(lowering.function_group(group, &inputs));
        }
    };
    let mut lowered_temporal: Vec<Option<lowering::LoweredTemporalClause>> =
        std::iter::repeat_with(|| None)
            .take(checked_temporal.len())
            .collect();
    for step in &order {
        match step {
            lowering::LoweringStep::Functions(group) => {
                lower_functions(lowering, &mut *refusals, group, false);
            }
            lowering::LoweringStep::Protocol(index) => {
                lower_protocol(lowering, &mut *refusals, *index, false);
            }
            lowering::LoweringStep::Temporal(index) => {
                if !deferred_protocol_fairness.contains(index) {
                    lower_temporal(
                        lowering,
                        &mut *refusals,
                        checked_temporal,
                        *index,
                        &mut lowered_temporal,
                    );
                }
            }
            lowering::LoweringStep::Cycle {
                protocols,
                functions,
                temporals,
            } => {
                let function_indices: Vec<usize> = functions
                    .iter()
                    .flat_map(|group| group.members.iter().copied())
                    .collect();
                let source_protocols: Vec<usize> = protocols
                    .iter()
                    .filter_map(|index| protocol_list.get(*index))
                    .map(|protocol| protocol.source_index)
                    .collect();
                lowering.begin_mixed_cycle(&source_protocols, &function_indices);
                for index in protocols {
                    lower_protocol(lowering, &mut *refusals, *index, true);
                }
                for group in functions {
                    lower_functions(lowering, &mut *refusals, group, true);
                }
                let defer_attempt_clause = protocols.iter().any(|index| {
                    protocol_list.get(*index).is_some_and(|protocol| {
                        protocol.checked.controls.controls().iter().any(|control| {
                            control.step()
                                == filament_checked::model::protocol::ControlStep::Attempt
                        })
                    })
                });
                if let Err(refusal) = lowering.settle_mixed_cycle(defer_attempt_clause) {
                    refusals.push(refusal);
                }
                for index in temporals {
                    if !deferred_protocol_fairness.contains(index) {
                        lower_temporal(
                            lowering,
                            &mut *refusals,
                            checked_temporal,
                            *index,
                            &mut lowered_temporal,
                        );
                    }
                }
            }
        }
    }
    Ordered {
        temporal_positions,
        deferred_protocol_fairness,
        lowered_temporal,
    }
}

/// Lower the temporal clause at dense position `dense`, recording its node key
/// or its refusal.
fn lower_temporal(
    lowering: &mut lowering::Lowering<'_>,
    refusals: &mut Vec<SemanticCheckRefusal>,
    checked_temporal: &[(
        usize,
        temporal_clause::ClauseCheck,
        temporal_clause::condition::TypedConditions,
    )],
    dense: usize,
    lowered_temporal: &mut [Option<lowering::LoweredTemporalClause>],
) {
    let Some((index, checked, conditions)) = checked_temporal.get(dense) else {
        return;
    };
    match lowering.temporal_clause(&lowering::TemporalClauseInput {
        index: *index,
        clause: &checked.0,
        facts: &checked.1,
        conditions,
    }) {
        Ok(lowered) => {
            lowering.record_temporal_key(*index, lowered.key.clone());
            if let Some(slot) = lowered_temporal.get_mut(dense) {
                *slot = Some(lowered);
            }
        }
        Err(refusal) => {
            lowering.record_temporal_refused(*index);
            refusals.push(refusal);
        }
    }
}

/// The locations and resolved operations of the clauses, attempts, templates,
/// skipped operations and relation executions.
fn operation_sites<'a>(work: &Work<'a>) -> Sites<'a> {
    let scope = work.environment.scope.scope();
    let models = work.environment.models.as_slice();
    let state_clause_forms = &work.clauses.state_clause_forms;
    let protocol_bindings = &work.protocols.protocol_bindings;
    let protocol_places = &work.protocols.protocol_places;
    let checked_protocols = &work.protocols.checked_protocols;
    let checked_hyper = &work.claims.checked_hyper;
    let checked_relations = &work.claims.checked_relations;
    // FR-104 "Requirements" (SR-736 FND-008): mint every named
    // operation's frame occurrence up front, in ascending (declaring,
    // name) order, before any clause is lowered, so its ordinal never
    // depends on which clause names it first. FR-105 (SR-751 round 2):
    // each anchor still carries a real clause location (never
    // `generated_location`), because `frame`/`operation_anchor` name no
    // position of their own -- the operation is declared in the domain
    // package, not the unit.
    let clause_locations: Vec<Location> = state_clause_forms
        .iter()
        .enumerate()
        .map(|(index, form)| clause_location(index, &form.name))
        .collect();
    let clause_name_locations: Vec<Location> = (0..state_clause_forms.len())
        .map(lowering::state_clause_name_location)
        .collect();
    // FR-105 "Outputs": each clause's qualified operation reference, where
    // the frame's `generated` occurrence is placed if the clause is the
    // first to name the operation.
    let reference_locations: Vec<Location> = (0..state_clause_forms.len())
        .map(lowering::state_operation_location)
        .collect();
    // FR-114: every protocol attempt's own real location
    // (never `generated_location`), the same reason a clause's own
    // `AnchorInput::location` must be real (FR-096).
    let attempt_locations: Vec<Vec<Location>> = protocol_bindings
        .iter()
        .enumerate()
        .map(|(protocol_index, bindings)| {
            let source_protocol_index = original_protocol_index(protocol_places, protocol_index);
            (0..bindings.len())
                .map(|attempt_index| {
                    root(Origin::ProtocolAttempt {
                        protocol: source_protocol_index,
                        attempt: attempt_index,
                    })
                })
                .collect()
        })
        .collect();
    let attempt_reference_locations: Vec<Vec<Location>> = protocol_bindings
        .iter()
        .enumerate()
        .map(|(protocol_index, bindings)| {
            let source_protocol_index = original_protocol_index(protocol_places, protocol_index);
            (0..bindings.len())
                .map(|attempt_index| {
                    lowering::protocol_attempt_operation_location(
                        source_protocol_index,
                        attempt_index,
                    )
                })
                .collect()
        })
        .collect();
    // FR-381: each `compensate` template's own location, under which its
    // operation is lowered to the same shared anchor and frame nodes an
    // attempt naming the operation is (index-aligned with each checked
    // protocol's `obligations.compensations`).
    let template_locations: Vec<Vec<Location>> = checked_protocols
        .iter()
        .map(|checked| {
            checked
                .obligations
                .compensations()
                .iter()
                .map(|template| {
                    root(Origin::TypeDeclaration {
                        name: lowering::compensation_origin(&checked.name, template.name()),
                    })
                })
                .collect()
        })
        .collect();
    // FR-105-AC-11: a frame occurrence uses the first operation-naming
    // clause or protocol attempt in source order. The declaration span
    // start orders candidates; the reference location itself resolves to
    // the qualified operation name in that declaration.
    // FR-488: each `align skip` operation of a hyper clause, resolved to
    // its declaring type and operation, anchored like a clause's.
    let hyper_skipped: Vec<SkippedOperation<'a>> = checked_hyper
        .iter()
        .enumerate()
        .flat_map(|(clause_index, clause)| {
            clause
                .align_skip()
                .iter()
                .enumerate()
                .filter_map({
                    let models = &models;
                    let scope = &scope;
                    move |(skip_index, key)| {
                        let declaring = models
                            .iter()
                            .find_map(|model| model.effective_id(&key.declaring))?;
                        let operation = scope
                            .operation_declaration(declaring.clone(), key.operation.as_str())?;
                        Some((
                            clause_index,
                            clause.span().start,
                            declaring,
                            operation,
                            hyper_clause::lowering::hyper_location(
                                clause_index,
                                hyper_clause::lowering::Site::AlignSkip(skip_index),
                            ),
                        ))
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect();
    let relation_operations: Vec<Vec<RelationOperation<'a>>> = checked_relations
        .iter()
        .enumerate()
        .map(|(relation_index, relation)| {
            relation
                .executions
                .iter()
                .zip(relation.execution_aliases())
                .enumerate()
                .filter_map(|(execution_index, (execution, alias))| {
                    use hyper_clause::lowering::{hyper_location, Site};
                    let operation = execution.operation();
                    let model = scope.declared_model(models, &relation.name, alias.as_str())?;
                    let declaring = model.effective_id(&operation.declaring)?;
                    let declaration =
                        scope.operation_declaration(declaring.clone(), operation.operation.as_str())?;
                    let site = Site::RelationExecution(relation_index, execution_index);
                    Some((declaring, declaration, hyper_location(relation_index, site)))
                })
                .collect()
        })
        .collect();
    Sites {
        clause_locations,
        clause_name_locations,
        reference_locations,
        attempt_locations,
        attempt_reference_locations,
        template_locations,
        hyper_skipped,
        relation_operations,
    }
}

/// Register every named or abstraction-bound operation's frame occurrence,
/// key the time sources' anchors and clock places, and return each hyper
/// clause's `align skip` anchors.
#[implements("FR-305-AC-1")]
#[allow(clippy::type_complexity)]
fn lower_anchors(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
    sites: &Sites<'_>,
) -> Result<
    (
        Vec<Vec<NodeKey>>,
        Vec<(
            filament_checked::model::operation::ClauseOperation,
            lowering::OperationBinding,
        )>,
    ),
    Halt,
> {
    let Work {
        unit,
        environment,
        clauses,
        protocols,
        claims,
        time_sources: self_time_sources,
        refusals,
        ..
    } = work;
    let scope = environment.scope.scope();
    let models = environment.models.as_slice();
    let self_protocols = &unit.protocols;
    let state_clause_forms = &clauses.state_clause_forms;
    let timed_models = &mut clauses.timed_models;
    let protocol_bindings = &protocols.protocol_bindings;
    let protocol_places = &protocols.protocol_places;
    let checked_protocols = &protocols.checked_protocols;
    let checked_hyper = &claims.checked_hyper;
    let checked_relations = &claims.checked_relations;
    let Sites {
        clause_locations,
        reference_locations,
        attempt_locations,
        attempt_reference_locations,
        template_locations,
        hyper_skipped,
        relation_operations,
        ..
    } = sites;
    let mut source_ordered_anchors: Vec<(usize, lowering::AnchorInput<'_>)> = state_clause_forms
        .iter()
        .zip(clause_locations.iter().zip(reference_locations.iter()))
        .filter_map(|(form, (location, reference))| {
            form.operation.as_ref().map(|operation| {
                (
                    form.spans.declaration.start,
                    lowering::AnchorInput {
                        declaring: operation.declaring().clone(),
                        operation: operation.declaration(),
                        location,
                        reference,
                    },
                )
            })
        })
        .collect();
    for (protocol_index, ((bindings, locations), references)) in protocol_bindings
        .iter()
        .zip(attempt_locations.iter())
        .zip(attempt_reference_locations.iter())
        .enumerate()
    {
        let source_protocol_index = original_protocol_index(protocol_places, protocol_index);
        for ((bound, location), reference) in bindings.iter().zip(locations).zip(references) {
            let source_order = self_protocols
                .get(source_protocol_index)
                .and_then(|protocol| protocol.declarations.get(bound.declaration))
                .map_or(usize::MAX, |declaration| declaration.name.span.start);
            source_ordered_anchors.push((
                source_order,
                lowering::AnchorInput {
                    declaring: bound.operation.declaring().clone(),
                    operation: bound.operation.declaration(),
                    location,
                    reference,
                },
            ));
        }
    }
    for (_, source_order, declaring, operation, location) in hyper_skipped.iter() {
        source_ordered_anchors.push((
            *source_order,
            lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference: location,
            },
        ));
    }
    for (relation_index, executions) in relation_operations.iter().enumerate() {
        for (declaring, operation, location) in executions {
            source_ordered_anchors.push((
                checked_relations[relation_index].span().start,
                lowering::AnchorInput {
                    declaring: declaring.clone(),
                    operation,
                    location,
                    reference: location,
                },
            ));
        }
    }
    source_ordered_anchors.sort_by_key(|(source_order, _)| *source_order);
    let mut anchors: Vec<lowering::AnchorInput<'_>> = source_ordered_anchors
        .into_iter()
        .map(|(_, anchor)| anchor)
        .collect();

    for (checked, locations) in checked_protocols.iter().zip(template_locations.iter()) {
        for (template, location) in checked.obligations.compensations().iter().zip(locations) {
            anchors.push(lowering::AnchorInput {
                declaring: template.operation().declaring().clone(),
                operation: template.operation().declaration(),
                location,
                reference: location,
            });
        }
    }
    // FR-230-AC-35: resolve each admitted tick operation to the same
    // declaration and operation-anchor machinery used by clauses and
    // protocol attempts, so the anchor joins the canonical
    // frame-registration order above.
    let mut timed_operations: Vec<(
        usize,
        filament_exact::EffectiveId,
        &OperationDeclaration,
        Location,
        Location,
    )> = Vec::new();
    for (index, source) in self_time_sources.iter().enumerate() {
        let TimeSourceKind::Tick { .. } = source.source else {
            continue;
        };
        let Some(key) = source.tick_operation_key.as_ref() else {
            continue;
        };
        let location = root(Origin::TypeDeclaration {
            name: time_source_origin(index),
        });
        let model = match crate::check::temporal_clause::timed::timed_model_of(
            source,
            models,
            lowering.exact(),
        ) {
            Ok(Some(model)) => model,
            Ok(None) => continue,
            Err(stop) => {
                refusals.push(crate::check::stage_exec::stop_refusal(&location, &stop));
                return Err(Halt);
            }
        };
        let Some((declaring, name)) = model.operation_anchor_declaration(key) else {
            continue;
        };
        let Some(operation) = scope.operation_declaration(declaring.clone(), &name) else {
            continue;
        };
        timed_operations.push((
            index,
            declaring,
            operation,
            location,
            root(Origin::TypeDeclaration {
                name: time_operation_origin(index),
            }),
        ));
    }
    for (_, declaring, operation, location, reference) in &timed_operations {
        anchors.push(lowering::AnchorInput {
            declaring: declaring.clone(),
            operation,
            location,
            reference,
        });
    }
    // Retain each abstraction binding's argument sites. An operation that
    // has no named anchor also contributes its frame to the checked relation.
    let mut abstraction_operations = Vec::new();
    let mut named: BTreeSet<(filament_exact::EffectiveId, String)> = anchors
        .iter()
        .map(|anchor| (anchor.declaring.clone(), anchor.operation.name().to_owned()))
        .collect();
    for declaration in &unit.abstractions {
        for (ordinal, binding) in declaration.bindings.iter().enumerate() {
            let fsl_forms::AbstractionBindingForm::Frame(form) = binding else {
                continue;
            };
            for model in models {
                for key in model.tick_operation_keys(&form.operation) {
                    let Some((declaring, name)) = model.operation_anchor_declaration(key) else {
                        continue;
                    };
                    let Some(operation) = scope.operation_declaration(declaring.clone(), &name)
                    else {
                        continue;
                    };
                    let needs_frame = named.insert((declaring.clone(), name));
                    if !needs_frame && operation.parameters().is_empty() {
                        continue;
                    }
                    let location = root(Origin::TypeDeclaration {
                        name: super::super::abstraction::frame_binding_origin(
                            &declaration.name.name,
                            ordinal,
                        ),
                    });
                    abstraction_operations.push((declaring, operation, location, needs_frame));
                }
            }
        }
    }
    for (declaring, operation, location, needs_frame) in &abstraction_operations {
        if *needs_frame {
            anchors.push(lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference: location,
            });
        }
    }
    if let Err(refusal) = lowering.register_frame_occurrences(&anchors) {
        refusals.push(refusal);
    }
    let abstraction_operation_frames = abstraction_operations
        .iter()
        .filter_map(|(declaring, operation, location, needs_frame)| {
            let anchor = lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference: location,
            };
            let copied = lowering
                .record_operation_arguments(&anchor, location)
                .and_then(|()| {
                    if !*needs_frame {
                        return Ok(None);
                    }
                    let binding = lowering.abstraction_operation_anchor(&anchor, location)?;
                    let exact = lowering.exact();
                    let operation = operation
                        .checked_copy(exact.bounds(), exact.storage())
                        .map_err(|stop| crate::check::stage_exec::stop_refusal(location, &stop))?;
                    Ok(Some((
                        filament_checked::construct::clause_operation(declaring.clone(), operation),
                        binding,
                    )))
                });
            match copied {
                Ok(frame) => frame,
                Err(refusal) => {
                    refusals.push(refusal);
                    None
                }
            }
        })
        .collect();
    for (index, declaring, operation, location, reference) in &timed_operations {
        let anchor = lowering::AnchorInput {
            declaring: declaring.clone(),
            operation,
            location,
            reference,
        };
        match lowering.time_source_anchor(&anchor) {
            Ok(key) => self_time_sources[*index].tick_operation_anchor = Some(key),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FSpec FR-322 "Timed-model nodes": the `clock_place` template of
    // each clock of each dense model, located at its time declaration,
    // which a `presence_read` and a clause name, before any clause whose
    // body reads a presence (FSpec FR-322 `CW-05`).
    for model in timed_models.iter_mut() {
        let Some((index, source)) = self_time_sources
            .iter()
            .enumerate()
            .find(|(_, source)| model.is_timed_by(source))
        else {
            continue;
        };
        let declaration = root(Origin::TypeDeclaration {
            name: time_source_origin(index),
        });
        match lowering.clock_places(model.clocks(), source.model_node.clone(), &declaration) {
            Ok(places) => model.set_place_nodes(places),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FR-488: the `operation_anchor` of each `align skip` operation.
    let mut hyper_align: Vec<Vec<filament_exact::NodeKey>> = vec![Vec::new(); checked_hyper.len()];
    for (clause_index, _, declaring, operation, location) in hyper_skipped.iter() {
        let anchor = lowering::AnchorInput {
            declaring: declaring.clone(),
            operation,
            location,
            reference: location,
        };
        match lowering.align_skip_anchor(&anchor) {
            Ok(key) => hyper_align[*clause_index].push(key),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // S3 resolves every listed operation, so a clause whose anchors fall
    // short of its list is a broken invariant, never a silent drop.
    for (clause, align) in checked_hyper.iter().zip(&hyper_align) {
        if align.len() != clause.align_skip().len() && refusals.is_empty() {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S3",
                        "align-skip-operation-resolves",
                    ),
                )))),
            });
        }
    }
    Ok((hyper_align, abstraction_operation_frames))
}

/// FR-104, FR-114: lower the state clauses, attempts and compensation
/// templates in source order.
fn lower_clauses_and_attempts(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
    sites: &Sites<'_>,
) -> ClauseNodes {
    let Work {
        unit,
        clauses,
        protocols,
        refusals,
        ..
    } = work;
    let self_protocols = &unit.protocols;
    let state_clause_forms = &clauses.state_clause_forms;
    let typed_clauses = &clauses.typed_clauses;
    let protocol_bindings = &protocols.protocol_bindings;
    let protocol_places = &protocols.protocol_places;
    let checked_protocols = &protocols.checked_protocols;
    let Sites {
        clause_locations,
        clause_name_locations,
        attempt_locations,
        template_locations,
        ..
    } = sites;
    // FR-104: each state clause after every function it may call,
    // minting its node identity and recording its `claim` occurrence.
    // FR-114: each protocol attempt, bound (S3) to its
    // operation, lowered to that operation's `operation_anchor` and
    // `frame` node identity through the same machinery a `pre`/`post`
    // clause's own binding calls (`Lowering::protocol_attempt`) -- no
    // second frame node concept. Clauses and attempts are lowered in one
    // pass, in source order of their declarations (SR-770 FND-004), so
    // the `anchor` occurrences of an operation named by both get
    // ordinals in source order, as FR-114 "Behavior" requires.
    enum Lowerable {
        Clause(usize),
        Attempt(usize, usize),
        Template(usize, usize),
    }
    let mut lowering_order: Vec<(usize, Lowerable)> = state_clause_forms
        .iter()
        .enumerate()
        .map(|(index, form)| (form.spans.declaration.start, Lowerable::Clause(index)))
        .collect();
    for (protocol_index, bindings) in protocol_bindings.iter().enumerate() {
        let source_protocol_index = original_protocol_index(protocol_places, protocol_index);
        let declarations = self_protocols
            .get(source_protocol_index)
            .map(|protocol| protocol.declarations.as_slice())
            .unwrap_or_default();
        for (attempt_index, bound) in bindings.iter().enumerate() {
            let start = declarations
                .get(bound.declaration)
                .map(|declaration| declaration.name.span.start)
                .unwrap_or_default();
            lowering_order.push((start, Lowerable::Attempt(protocol_index, attempt_index)));
        }
    }
    for (protocol_index, checked) in checked_protocols.iter().enumerate() {
        let source_protocol_index = original_protocol_index(protocol_places, protocol_index);
        let forms = self_protocols
            .get(source_protocol_index)
            .map(|protocol| protocol.compensations.as_slice())
            .unwrap_or_default();
        for template_index in 0..checked.obligations.compensations().len() {
            let start = forms
                .get(template_index)
                .map(|form| form.name.span.start)
                .unwrap_or_default();
            lowering_order.push((start, Lowerable::Template(protocol_index, template_index)));
        }
    }
    lowering_order.sort_by_key(|(start, _)| *start);
    let mut lowered_templates: Vec<Vec<Option<lowering::LoweredAttempt>>> = checked_protocols
        .iter()
        .map(|checked| {
            std::iter::repeat_with(|| None)
                .take(checked.obligations.compensations().len())
                .collect()
        })
        .collect();
    let mut lowered_clauses: Vec<Option<lowering::LoweredClause>> = std::iter::repeat_with(|| None)
        .take(state_clause_forms.len())
        .collect();
    let mut lowered_attempts: Vec<Vec<Option<lowering::LoweredAttempt>>> = protocol_bindings
        .iter()
        .map(|bindings| {
            std::iter::repeat_with(|| None)
                .take(bindings.len())
                .collect()
        })
        .collect();
    for (_, item) in lowering_order {
        match item {
            Lowerable::Clause(index) => {
                let (Some(form), Some(typed), Some(location), Some(name_location), Some(slot)) = (
                    state_clause_forms.get(index),
                    typed_clauses.get(index),
                    clause_locations.get(index),
                    clause_name_locations.get(index),
                    lowered_clauses.get_mut(index),
                ) else {
                    continue;
                };
                let input = lowering::StateClauseInput {
                    kind: form.kind,
                    location,
                    name_location,
                    context: form.context.clone(),
                    anchor: form
                        .operation
                        .as_ref()
                        .map(|operation| lowering::AnchorInput {
                            declaring: operation.declaring().clone(),
                            operation: operation.declaration(),
                            location,
                            reference: location,
                        }),
                    parameters: &typed.parameters,
                    body: typed.body.root(),
                    body_slots: &typed.slot_names,
                    population_types: &typed.population_types,
                    claims: &typed.claims,
                    census_populations: typed.census_populations.as_deref(),
                    bound_populations: typed.bound_populations.as_deref(),
                    execution_point: form.execution_point.clone(),
                    imported_operation_position: None,
                };
                match lowering.state_clause(&input) {
                    Ok(lowered) => *slot = Some(lowered),
                    Err(refusal) => refusals.push(refusal),
                }
            }
            Lowerable::Attempt(protocol_index, attempt_index) => {
                let (Some(bound), Some(location), Some(slot)) = (
                    protocol_bindings
                        .get(protocol_index)
                        .and_then(|bindings| bindings.get(attempt_index)),
                    attempt_locations
                        .get(protocol_index)
                        .and_then(|locations| locations.get(attempt_index)),
                    lowered_attempts
                        .get_mut(protocol_index)
                        .and_then(|lowered| lowered.get_mut(attempt_index)),
                ) else {
                    continue;
                };
                let input = lowering::AttemptInput {
                    location,
                    anchor: lowering::AnchorInput {
                        declaring: bound.operation.declaring().clone(),
                        operation: bound.operation.declaration(),
                        location,
                        reference: location,
                    },
                    frame_population: bound.frame_population.clone(),
                };
                match lowering.protocol_attempt(&input) {
                    Ok(lowered) => *slot = Some(lowered),
                    Err(refusal) => refusals.push(refusal),
                }
            }
            Lowerable::Template(protocol_index, template_index) => {
                let (Some(template), Some(location), Some(slot)) = (
                    checked_protocols.get(protocol_index).and_then(|checked| {
                        checked.obligations.compensations().get(template_index)
                    }),
                    template_locations
                        .get(protocol_index)
                        .and_then(|locations| locations.get(template_index)),
                    lowered_templates
                        .get_mut(protocol_index)
                        .and_then(|lowered| lowered.get_mut(template_index)),
                ) else {
                    continue;
                };
                let input = lowering::AttemptInput {
                    location,
                    anchor: lowering::AnchorInput {
                        declaring: template.operation().declaring().clone(),
                        operation: template.operation().declaration(),
                        location,
                        reference: location,
                    },
                    frame_population: template.frame_population().cloned(),
                };
                match lowering.protocol_attempt(&input) {
                    Ok(lowered) => *slot = Some(lowered),
                    Err(refusal) => refusals.push(refusal),
                }
            }
        }
    }
    ClauseNodes {
        lowered_clauses,
        lowered_attempts,
        lowered_templates,
    }
}

/// FR-180, FR-105: lower the model relations, then the derived Boolean
/// model-field transitions.
fn lower_relations(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
    sites: &Sites<'_>,
    nodes: &ClauseNodes,
) -> Result<Vec<lowering::LoweredStepRelation>, Halt> {
    let Work {
        environment,
        cancel,
        clauses,
        claims,
        refusals,
        ..
    } = work;
    let scope = environment.scope.scope();
    let models = environment.models.as_slice();
    let state_clause_forms = &clauses.state_clause_forms;
    let checked_relations = &claims.checked_relations;
    let Sites {
        clause_locations,
        relation_operations,
        ..
    } = sites;
    let lowered_clauses = &nodes.lowered_clauses;
    // FR-180: lower every checked model relation once state-clause nodes
    // and operation anchors are available for its closed FR-477 joins.
    let mut lowered_relations = Vec::with_capacity(checked_relations.len());
    for (index, relation) in checked_relations.iter().enumerate() {
        let Some(operations) = relation_operations.get(index) else {
            continue;
        };
        let anchors: Vec<lowering::AnchorInput<'_>> = operations
            .iter()
            .map(|(declaring, operation, location)| lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference: location,
            })
            .collect();
        let mut subjects = Vec::new();
        let mut seen_aliases = BTreeSet::new();
        for alias in relation.execution_aliases() {
            if !seen_aliases.insert(alias) {
                continue;
            }
            let Some(model) = scope.declared_model(models, &relation.name, alias.as_str()) else {
                refusals.push(SemanticCheckRefusal {
                    location: hyper_clause::lowering::hyper_location(
                        index,
                        hyper_clause::lowering::Site::Relation(index),
                    ),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S4",
                            "step-relation-subject-selected",
                        ),
                    )))),
                });
                continue;
            };
            let exact = lowering.exact();
            match model_root_key(model.selection(), exact.bounds(), exact.storage()) {
                Ok(key) => subjects.push((alias.clone(), key)),
                Err(stop) => {
                    refusals.push(crate::check::stage_exec::stop_refusal(
                        &hyper_clause::lowering::hyper_location(
                            index,
                            hyper_clause::lowering::Site::Relation(index),
                        ),
                        &stop,
                    ));
                    return Err(Halt);
                }
            }
        }
        match lowering.step_relation(&lowering::StepRelationInput {
            index,
            relation,
            anchors: &anchors,
            subjects: &subjects,
            state_forms: state_clause_forms,
            state_nodes: lowered_clauses,
        }) {
            Ok(lowered) => lowered_relations.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    // FR-105 "Boolean model-field transitions": the derived
    // `state`/`transition` node of each eligible (operation, Boolean
    // field) pair, from the lowered `pre` and `post` clauses.
    if refusals.is_empty() {
        let transition_clauses: Vec<lowering::TransitionClause<'_>> = state_clause_forms
            .iter()
            .zip(lowered_clauses.iter())
            .zip(clause_locations.iter())
            .filter_map(|((form, lowered), location)| {
                let operation = form.operation.as_ref()?;
                Some(lowering::TransitionClause {
                    kind: form.kind,
                    name: form.name.as_str(),
                    source_order: form.spans.declaration.start,
                    location,
                    context: form.context.clone(),
                    declaring: operation.declaring().clone(),
                    operation: operation.declaration(),
                    has_execution_point: form.execution_point.is_some(),
                    lowered: lowered.as_ref()?,
                })
            })
            .collect();
        if let Err(refusal) = lowering.state_transitions(&transition_clauses) {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(Halt);
            }
        }
    }
    Ok(lowered_relations)
}

/// FR-092: lower the node of each protocol that holds an attempt, then the
/// temporal clauses still deferred. Returns whether the attempt nodes were
/// written.
fn lower_attempt_protocols(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
    nodes: &ClauseNodes,
    ordered: &mut Ordered,
) -> Result<bool, Halt> {
    let Work {
        unit,
        cancel,
        protocols,
        claims,
        refusals,
        ..
    } = work;
    let self_protocols = &unit.protocols;
    let protocol_bindings = &protocols.protocol_bindings;
    let protocol_places = &protocols.protocol_places;
    let checked_protocols = &protocols.checked_protocols;
    let checked_temporal = &claims.checked_temporal;
    let ClauseNodes {
        lowered_clauses,
        lowered_attempts,
        lowered_templates,
    } = nodes;
    let Ordered {
        temporal_positions,
        deferred_protocol_fairness,
        lowered_temporal,
    } = ordered;
    let mut hooked: BTreeSet<usize> = BTreeSet::new();
    // FR-092: the node of each protocol that holds an `attempt`, now that
    // the operation anchors and state clauses its attempts name are keyed.
    let attempt_nodes_written = refusals.is_empty();
    if attempt_nodes_written {
        let attempts: Vec<Vec<lowering::AttemptNodes>> = protocol_bindings
            .iter()
            .zip(lowered_attempts.iter())
            .map(|(bindings, lowered)| {
                bindings
                    .iter()
                    .zip(lowered)
                    .filter_map(|(bound, lowered)| {
                        let contracts = bound
                            .contracts
                            .iter()
                            .map(|&index| {
                                lowered_clauses
                                    .get(index)
                                    .and_then(Option::as_ref)
                                    .map(|clause| clause.key.clone())
                            })
                            .collect::<Option<Vec<_>>>()?;
                        Some(lowering::AttemptNodes {
                            declaration: bound.declaration,
                            anchor: lowered.as_ref()?.binding.anchor.clone(),
                            contracts,
                        })
                    })
                    .collect()
            })
            .collect();
        let compensations: Vec<Vec<lowering::CompensationNodes>> = checked_protocols
            .iter()
            .zip(lowered_templates.iter())
            .map(|(checked, lowered)| {
                checked
                    .obligations
                    .compensations()
                    .iter()
                    .enumerate()
                    .filter_map(|(declaration, _)| {
                        Some(lowering::CompensationNodes {
                            declaration,
                            anchor: lowered.get(declaration)?.as_ref()?.binding.anchor.clone(),
                        })
                    })
                    .collect()
            })
            .collect();
        match protocol_reference::inputs(self_protocols, protocol_places, checked_protocols) {
            Ok(inputs) => {
                // QSL-4214: lower a temporal clause with protocol fairness
                // targets when the protocol that requires it is keyed. It
                // runs only once every protocol the clause targets has
                // recorded its nodes. Order limit: if P2 requires a clause
                // that targets P, declared after P2, the hook does not lower
                // it for P2 (P2 refuses `MissingName`) and the protocols
                // after P2 are not keyed. A two-pass order would lift it.
                let mut lower_required = |lowering: &mut lowering::Lowering<'_>, source: usize| {
                    let Some(&dense) = temporal_positions.get(&source) else {
                        return;
                    };
                    let ready = checked_temporal.get(dense).is_some_and(|(_, c, _)| {
                        c.0.protocol_fairness()
                            .iter()
                            .all(|fairness| lowering.has_protocol_members(fairness.protocol()))
                    });
                    if ready && deferred_protocol_fairness.contains(&dense) && hooked.insert(dense)
                    {
                        lower_temporal(
                            lowering,
                            &mut *refusals,
                            checked_temporal,
                            dense,
                            &mut *lowered_temporal,
                        );
                    }
                };
                if let Err(refusal) = lowering.protocol_nodes_with_attempts(
                    &inputs,
                    &attempts,
                    &compensations,
                    &mut lower_required,
                ) {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(Halt);
                    }
                }
            }
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    for index in std::mem::take(deferred_protocol_fairness) {
        if hooked.contains(&index) {
            continue;
        }
        lower_temporal(
            lowering,
            &mut *refusals,
            checked_temporal,
            index,
            &mut *lowered_temporal,
        );
    }
    Ok(attempt_nodes_written)
}

/// FR-375, FR-135: key each protocol clause's node and each refinement's
/// abstract and selected protocol.
fn key_protocols(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
    attempt_nodes_written: bool,
) -> Result<(), Halt> {
    let Work {
        unit,
        environment,
        cancel,
        protocols,
        refusals,
        ..
    } = work;
    let scope = environment.scope.scope();
    let self_protocols = &unit.protocols;
    let self_emit_unwritten_protocols = unit.emit_unwritten_protocols;
    let Protocols {
        checked_protocols,
        protocol_places,
        refinements,
        selected_protocols,
        ..
    } = protocols;
    // FR-375: a protocol subject's abstract side names the emitted
    // protocol clause node. Resolve it after dependency-ordered protocol
    // lowering (and after attempt-bearing clauses receive their nodes).
    for checked in refinements.iter_mut() {
        let AbstractSide::Protocol { clause, dependency } = &checked.abstract_side else {
            continue;
        };
        checked.abstract_protocol = if let Some(dependency) = dependency {
            scope
                .imported_packages()
                .find(|import| import.identity == *dependency)
                .and_then(|import| import.graph.protocol_clause_key(clause))
                .cloned()
        } else {
            self_protocols
                .iter()
                .position(|protocol| protocol.name.name == *clause)
                .and_then(|index| lowering.protocol_key(index, &root(Origin::Expression)).ok())
        };
        if let Some(dependency) = dependency {
            checked.abstract_external_subject_node = scope
                .imported_packages()
                .find(|import| import.identity == *dependency)
                .and_then(|import| {
                    import
                        .graph
                        .model_roots()
                        .find(|(selection, _)| {
                            selection.identity == checked.abstract_model_selection.identity
                        })
                        .map(|(_, root)| root)
                });
        }
    }
    // FSpec FR-368: each clause's own node, its subject's derived-item
    // anchor; a clause with no node keeps none.
    for (index, place) in protocol_places.iter().enumerate() {
        if let Some(checked) = place.and_then(|place| checked_protocols.get_mut(place)) {
            checked.node = lowering.protocol_key(index, &root(Origin::Expression)).ok();
        }
    }
    // FR-135: the clause a refinement's rows select, by its node. This
    // follows temporal lowering because a selected protocol may require
    // one of those clause nodes.
    for (checked, selected) in refinements.iter_mut().zip(selected_protocols.iter()) {
        let Some(selected) = selected else {
            continue;
        };
        match lowering.protocol_key(selected.protocol(), &root(Origin::Expression)) {
            Ok(key) => checked.concrete_protocol = Some(key),
            Err(refusal)
                if self_emit_unwritten_protocols
                    && matches!(
                        refusal.cause.as_ref(),
                        CheckCause::ProtocolReference(cause)
                            if cause.construct().is_some()
                    ) => {}
            Err(refusal)
                if !attempt_nodes_written
                    && matches!(
                        refusal.cause.as_ref(),
                        CheckCause::ProtocolReference(cause)
                            if cause.construct()
                                == Some(ProtocolConstruct::ReferenceToAttemptProtocol)
                    ) => {}
            Err(refusal) => {
                refusals.push(selected.unkeyed(refusal));
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    Ok(())
}

/// Lower each claim family, after every function its terms may call.
fn lower_claims<'l>(
    lowering: &mut lowering::Lowering<'l>,
    work: &mut Work<'_>,
    hyper_align: &[Vec<NodeKey>],
    checked_syntheses: &'l [CheckedSynthesis],
) -> Result<ClaimNodes, Halt> {
    let Work {
        environment,
        spans,
        cancel,
        clauses,
        claims,
        refusals,
        ..
    } = work;
    let scope = environment.scope.scope();
    let models = environment.models.as_slice();
    let signatures = &environment.signatures;
    let Spans {
        site_spans,
        type_spans,
    } = &mut **spans;
    let timed_models = &mut clauses.timed_models;
    let ClaimDrafts {
        checked_hyper,
        checked_finite_hyper,
        checked_state_graph_claims,
        checked_hybrid_models,
        checked_hybrid_claim_list,
        checked_extension_forms,
        probabilistic_model,
        ..
    } = claims;
    // FR-488: each emitted hyper clause over `behaviours`, after every
    // function its conditions may call.
    let mut lowered_hyper = Vec::with_capacity(checked_hyper.len());
    for (index, clause) in checked_hyper.iter().enumerate() {
        let align = hyper_align.get(index).map_or(&[][..], Vec::as_slice);
        if align.len() != clause.align_skip().len() {
            continue;
        }
        let mut subject_roots = Vec::with_capacity(clause.aliases().len());
        for alias in clause.aliases() {
            let exact = lowering.exact();
            let root = match scope.declared_model(models, clause.name(), alias.as_str()) {
                Some(model) => {
                    match model_root_key(model.selection(), exact.bounds(), exact.storage()) {
                        Ok(root) => Some(root),
                        Err(stop) => {
                            refusals.push(crate::check::stage_exec::stop_refusal(
                                &hyper_clause::lowering::hyper_location(
                                    index,
                                    hyper_clause::lowering::Site::Claim,
                                ),
                                &stop,
                            ));
                            return Err(Halt);
                        }
                    }
                }
                None => None,
            };
            match root {
                Some(root) => subject_roots.push(root),
                None => refusals.push(SemanticCheckRefusal {
                    location: hyper_clause::lowering::hyper_location(
                        index,
                        hyper_clause::lowering::Site::Claim,
                    ),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S4",
                            "hyper-subject-model-root-keyed",
                        ),
                    )))),
                }),
            }
        }
        if subject_roots.len() != clause.aliases().len() {
            continue;
        }
        match lowering.hyper_clause(&lowering::HyperClauseInput {
            index,
            clause,
            align_skip: align,
            subject_roots: &subject_roots,
        }) {
            Ok(lowered) => lowered_hyper.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    let mut lowered_finite_hyper = Vec::with_capacity(checked_finite_hyper.len());
    for (finite_index, clause) in checked_finite_hyper.iter().enumerate() {
        match lowering.finite_hyper_clause(&lowering::FiniteHyperClauseInput {
            index: checked_hyper.len() + finite_index,
            clause,
        }) {
            Ok(lowered) => lowered_finite_hyper.push(lowered),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FR-410: each checked state-graph claim, after every function its
    // predicates may call.
    let mut lowered_state_graph = Vec::with_capacity(checked_state_graph_claims.len());
    for (index, claim) in checked_state_graph_claims.iter().enumerate() {
        match lowering.state_graph_claim(&lowering::StateGraphClaimInput { index, claim }) {
            Ok(lowered) => lowered_state_graph.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    let mut lowered_syntheses = Vec::with_capacity(checked_syntheses.len());
    for checked in checked_syntheses {
        let index = checked.source_index();
        let location = lowering::synthesis_location(index, &checked.form.name.name);
        let Origin::TypeDeclaration { name } = &location.origin else {
            continue;
        };
        type_spans.insert(name.clone(), checked.form.span);
        let satisfies = lowering::synthesis_satisfies_location(index, &checked.form.name.name);
        if let Origin::TypeDeclaration { name } = satisfies.origin {
            site_spans.insert(name, checked.form.satisfies.spans.clone());
        }
        if let Some(objective) = &checked.form.objective {
            let objective_site =
                lowering::synthesis_objective_location(index, &checked.form.name.name);
            if let Origin::TypeDeclaration { name } = objective_site.origin {
                site_spans.insert(name, objective.expression.spans.clone());
            }
        }
        match lowering.synthesis_request(index, checked) {
            Ok(key) => lowered_syntheses.push(key),
            Err(refusal) => refusals.push(refusal),
        }
    }
    // FSpec FR-640: the nodes each checked random parameter and
    // workload refers to.
    let lowered_rewards = match lowering.probabilistic_declarations(probabilistic_model) {
        Ok(keys) => keys,
        Err(refusal) => {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(Halt);
            }
            Vec::new()
        }
    };
    // FR-498: each checked probabilistic claim's node.
    let lowered_probabilistic =
        match lowering.probabilistic_claims(probabilistic_model, &lowered_rewards) {
            Ok(keys) => Some(keys),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
                None
            }
        };
    // FSpec FR-322 "Clock-reading predicate expression": each timed
    // model lists the constraints the claims name on its clocks.
    let exact = lowering.exact();
    for claimed in lowering.claim_constraints() {
        let mut listed = false;
        for model in timed_models.iter_mut() {
            match model.add_claim_constraint(claimed, exact) {
                Ok(true) => {
                    listed = true;
                    break;
                }
                Ok(false) => {}
                Err(stop) => {
                    refusals.push(crate::check::stage_exec::stop_refusal(
                        &root(Origin::Expression),
                        &stop,
                    ));
                    return Err(Halt);
                }
            }
        }
        if !listed {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S3",
                        "clock-predicate-constraint-names-a-timed-clock",
                    ),
                )))),
            });
        }
    }
    // FR-447, FSpec FR-481: each checked hybrid model, then each claim
    // over one, after every function their terms may call.
    let mut lowered_hybrids = Vec::with_capacity(checked_hybrid_models.len());
    for (index, model) in checked_hybrid_models.iter().enumerate() {
        match lowering.hybrid_model(&lowering::HybridModelInput {
            index,
            model,
            signatures: signatures.as_slice(),
        }) {
            Ok(lowered) => lowered_hybrids.push(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    let mut lowered_hybrid_claims = Vec::with_capacity(checked_hybrid_claim_list.len());
    if lowered_hybrids.len() == checked_hybrid_models.len() {
        for (index, claim) in checked_hybrid_claim_list.iter().enumerate() {
            let (Some(model), Some(lowered)) = (
                checked_hybrid_models.get(claim.model.get()),
                lowered_hybrids.get(claim.model.get()),
            ) else {
                continue;
            };
            match lowering.hybrid_claim(&lowering::HybridClaimInput {
                index,
                claim,
                model,
                lowered,
                signatures: signatures.as_slice(),
            }) {
                Ok(lowered) => lowered_hybrid_claims.push((index, lowered)),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(Halt);
                    }
                }
            }
        }
    }
    // FR-354, FSpec FR-469: each checked declaration form of a selected
    // extension, after every function its clause values may call.
    // A node-kind clause references its target form's node, so each
    // form is lowered after the forms it names.
    let mut lowered_extensions: Vec<Option<filament_exact::NodeKey>> =
        vec![None; checked_extension_forms.len()];
    let mut pending: Vec<usize> = (0..checked_extension_forms.len()).collect();
    while !pending.is_empty() {
        let before = pending.len();
        pending.retain(|&index| {
            let Some(form) = &checked_extension_forms[index] else {
                return false;
            };
            let ready = form.clauses.iter().all(|clause| match clause.value {
                extension::ClauseValue::Form(target) => lowered_extensions[target].is_some(),
                extension::ClauseValue::Checked(_) => true,
            });
            if !ready || cancel.tripped().is_some() {
                return true;
            }
            match lowering.extension_form(&lowering::ExtensionFormInput {
                index,
                form,
                lowered: &lowered_extensions,
            }) {
                Ok(key) => lowered_extensions[index] = Some(key),
                Err(refusal) => refusals.push(refusal),
            }
            false
        });
        if cancel.tripped().is_some() {
            return Err(Halt);
        }
        if pending.len() == before {
            break;
        }
    }
    Ok(ClaimNodes {
        lowered_hyper,
        lowered_finite_hyper,
        lowered_state_graph,
        lowered_syntheses,
        lowered_rewards,
        lowered_probabilistic,
        lowered_hybrid_claims,
    })
}

/// Lower the terminals, type invariants, timed clauses and the declared type,
/// unit, enum and dimension nodes.
#[implements("FSpec-FR-322-AC-480")]
fn lower_declarations(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
    clause_locations: &[Location],
) -> Result<Vec<LoweredTerminal>, Halt> {
    let Work {
        unit,
        environment,
        type_nodes,
        cancel,
        clauses,
        time_sources: self_time_sources,
        refusals,
        ..
    } = work;
    let scope = environment.scope.scope();
    let package_unit_ids = &environment.package_unit_ids;
    let self_terminals = &unit.terminals;
    let self_units = &unit.units;
    let self_nominal_spans = &unit.nominal_spans;
    let self_dimension_equivalences = &unit.dimension_equivalences;
    let Clauses {
        terminals,
        type_invariants,
        type_invariant_carried,
        timed_models,
        ..
    } = clauses;
    // FR-411, FSpec FR-476: each checked `terminal` declaration, after
    // every function its predicate may call.
    let mut lowered_terminals = Vec::with_capacity(terminals.len());
    for (index, declaration) in self_terminals.iter().enumerate() {
        let Some(checked) = terminals.iter().find(|checked| {
            checked.model == declaration.model && checked.package == declaration.package
        }) else {
            continue;
        };
        match lowering.terminal(&lowering::TerminalInput {
            index,
            model: &declaration.model,
            package: &declaration.package,
            declaration: &checked.declaration,
            slot_names: &checked.slot_names,
        }) {
            Ok(key) => lowered_terminals.push((
                index,
                (declaration.model.clone(), declaration.package.clone()),
                key,
            )),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    // FR-366, FSpec FR-832: each carried type invariant's original
    // level-zero receiver and checked Boolean body, after every function
    // the body may call.
    for (index, invariant) in type_invariants.iter_mut().enumerate() {
        if !type_invariant_carried[index] {
            continue;
        }
        match lowering.type_invariant(invariant) {
            Ok(lowered) => invariant.lowered = Some(lowered),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    // FR-230, FSpec FR-322 "Timed-model nodes": each `urgent when`
    // predicate's expression node, which its `urgency` node references.
    if graph_parts::lower_urgency_predicates(lowering, &mut *timed_models, &mut *refusals, cancel) {
        return Err(Halt);
    }
    // FR-230, FSpec FR-322 "Clause nodes": the terms of the guards,
    // resets and time invariants of each model S4 writes whole.
    for model in timed_models.iter_mut() {
        if model.unwritten().is_some() {
            continue;
        }
        let Some(source) = self_time_sources
            .iter()
            .position(|source| model.is_timed_by(source))
        else {
            continue;
        };
        let declaration = root(Origin::TypeDeclaration {
            name: time_source_origin(source),
        });
        let name = model.model().to_owned();
        let part_site = |guard: usize, part: usize| {
            timed_model::site_location(&timed_model::guard_part_site(&name, guard, part))
        };
        let invariant_site = |invariant: usize, alternative: usize| {
            timed_model::site_location(&timed_model::invariant_site(&name, invariant, alternative))
        };
        let input = lowering::TimedClauseInput {
            model,
            clause_locations,
            declaration: &declaration,
            part_site: &part_site,
            invariant_site: &invariant_site,
        };
        match lowering.timed_clauses(&input) {
            Ok(nodes) => model.set_clause_nodes(nodes),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    for composite in scope.types().composites() {
        // Opaque runtime identity shapes acquire their node and occurrence
        // only when a source read or capture references the identity type.
        if step_read::identity_of_key(&composite.key()).is_some() {
            continue;
        }
        match lowering.composite_node(composite.key()) {
            Ok(node) => {
                type_nodes.push((
                    node.clone(),
                    filament_checked::construct::checked_type_node_composite(
                        node,
                        composite.key(),
                        identity::composite_form(composite.shape()),
                    ),
                ));
            }
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    // FR-094: selected model type references root their named units even
    // when no expression reaches a unit-typed member.
    let declared_units = check::declared_unit_ids(
        self_units,
        package_unit_ids,
        lowering.exec().bounds(),
        lowering.exec().storage(),
    )
    .map_err(|stop| {
        crate::check::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop)
    });
    if let Err(refusal) =
        declared_units.and_then(|units| lowering.model_type_unit_nodes(&units))
    {
        refusals.push(refusal);
        if cancel.tripped().is_some() {
            return Err(Halt);
        }
    }
    let declared_nominal_nodes: Vec<_> = self_nominal_spans.keys().cloned().collect();
    if let Err(refusal) = lowering.declared_nominal_nodes(&declared_nominal_nodes) {
        refusals.push(refusal);
        if cancel.tripped().is_some() {
            return Err(Halt);
        }
    }
    // FR-092 rule 1: every admitted enum's declaration and member nodes,
    // which enum types and enum literals name by key.
    for enum_binding in scope.enums() {
        if let Err(refusal) = lowering.enum_nodes(enum_binding) {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(Halt);
            }
        }
    }
    // FR-094 "Dimension equivalence": one node per admitted equivalence,
    // whether or not a quantity type names either dimension.
    if let Err(refusal) = lowering.dimension_equivalence_nodes(self_dimension_equivalences) {
        refusals.push(refusal);
        if cancel.tripped().is_some() {
            return Err(Halt);
        }
    }
    Ok(lowered_terminals)
}

/// FR-375, FR-144: key each refinement's class catalog, rows and result type,
/// then end the check on any refusal, else key the operation effects.
fn lower_refinements(
    lowering: &mut lowering::Lowering<'_>,
    work: &mut Work<'_>,
) -> Result<BTreeMap<String, NodeKey>, Halt> {
    let Work {
        spans,
        cancel,
        protocols,
        refusals,
        ..
    } = work;
    let site_spans = &mut spans.site_spans;
    let refinements = &mut protocols.refinements;
    // FR-375: each class catalog, lowered once its protocol clauses'
    // nodes exist; a node no other declaration located takes its one
    // `generated` occurrence at the refinement.
    for checked in refinements.iter_mut() {
        let Some(catalog) = checked.class_catalog.as_ref() else {
            continue;
        };
        let location = root(Origin::TypeDeclaration {
            name: refinement_origin(checked.name()),
        });
        match lowering.class_catalog_keys(catalog, &location) {
            Ok(keys) => checked.class_catalog_keys = keys,
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    // FR-375: each refinement's rows, keyed once its catalog is, each
    // row expression located at its own site. A refinement whose
    // catalog names a node not written yet is not emitted, so its rows
    // are not keyed.
    let mut refinement_booleans = std::collections::BTreeMap::new();
    for checked in refinements.iter_mut() {
        if checked.class_catalog.is_some() && checked.class_catalog_keys.is_none() {
            continue;
        }
        for row in checked.rows() {
            site_spans.insert(row.site.clone(), row.spans.clone());
        }
        let location = root(Origin::TypeDeclaration {
            name: refinement_origin(checked.name()),
        });
        match lowering.refinement_rows(checked, &location) {
            Ok(rows) => checked.row_keys = Some(rows),
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
        // FR-144: the `Boolean` result bound of the refinement's record.
        match lowering.refinement_result_type(&location) {
            Ok(boolean) => {
                refinement_booleans.insert(checked.name().to_owned(), boolean);
            }
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    if !refusals.is_empty() {
        return Err(Halt);
    }
    if let Err(refusal) = lowering.operation_effect_nodes() {
        refusals.push(refusal);
        return Err(Halt);
    }
    Ok(refinement_booleans)
}

/// Order and key the lowered nodes, then assemble the contract frames, the
/// semantic graph and the identities the records are built from.
fn settle<'w>(
    work: &mut Work<'w>,
    regions: &DeclarationRegions,
    lowered: lowering::Lowered,
    mut occurrences: family::DeclarationOccurrences<Location>,
    nodes: Nodes<'w>,
    (evaluation_units, function_formed): (FormedUnits, Vec<FormedUnits>),
    exec: &super::super::stage_exec::StageExec,
) -> Result<(Lowered, RecordInputs), Vec<SemanticCheckRefusal>> {
    let exact = super::super::exact_ops::Exact::new(exec.bounds(), exec.storage());
    let stopped = |stop: filament_exact::Stop| {
        vec![super::super::stage_exec::stop_refusal(
            &Location::root(Origin::Expression),
            &stop,
        )]
    };
    let Work {
        environment,
        spans,
        clauses,
        protocols,
        ..
    } = work;
    let scope = environment.scope.scope();
    let site_spans = &mut spans.site_spans;
    let state_clause_forms = &clauses.state_clause_forms;
    let Protocols {
        checked_protocols,
        protocol_bindings,
        protocol_places,
        ..
    } = protocols;
    let Nodes {
        sites,
        clauses: clause_nodes,
        claims,
        abstraction_operation_frames,
        lowered_temporal,
        lowered_relations,
        lowered_terminals,
        refinement_booleans,
    } = nodes;
    let ClauseNodes {
        lowered_clauses,
        lowered_attempts,
        lowered_templates,
    } = clause_nodes;
    let settled_clause_keys: Option<Vec<NodeKey>> = lowered_clauses
        .iter()
        .map(|clause| {
            clause
                .as_ref()
                .and_then(|clause| lowered.resolve_node_ref(&clause.key))
        })
        .collect();
    let settled_temporal_keys: Option<Vec<NodeKey>> = lowered_temporal
        .iter()
        .map(|clause| {
            clause
                .as_ref()
                .and_then(|clause| lowered.resolve_node_ref(&clause.key))
        })
        .collect();
    // FR-380: a population node's `Type` occurrences take their ordinals
    // in ascending source order, whichever writer recorded one first.
    occurrences.order_by(
        family::OccurrenceRole::Type,
        &lowered.population_nodes,
        |location| regions.region(location).map(|region| region.start()),
        exact,
    )
    .map_err(stopped)?;
    let parameter_spans = lowered.parameter_spans;
    let source_parameter_nodes = lowered.source_parameter_nodes;
    let source_value_member_nodes = lowered.source_value_member_nodes;
    let source_result_nodes = lowered.source_result_nodes;
    let checked_node_keys = lowered.checked_node_keys;
    let use_captures = lowered.use_captures;
    // Every clause and attempt lowered above (a failed one refused, and
    // `refusals` is empty here); a slot left empty is an internal fault,
    // never a silent omission.
    let settled_clauses: Vec<lowering::LoweredClause> = lowered_clauses
        .into_iter()
        .collect::<Option<_>>()
        .ok_or_else(unlowered)?;
    let settled_attempts: Vec<Vec<lowering::LoweredAttempt>> = lowered_attempts
        .into_iter()
        .map(|lowered| lowered.into_iter().collect::<Option<_>>())
        .collect::<Option<_>>()
        .ok_or_else(unlowered)?;
    let settled_templates: Vec<Vec<lowering::LoweredAttempt>> = lowered_templates
        .into_iter()
        .map(|lowered| lowered.into_iter().collect::<Option<_>>())
        .collect::<Option<_>>()
        .ok_or_else(unlowered)?;
    // Each contract entry's own checked identity (FR-114 "Outputs"),
    // captured before `settled_clauses` is consumed below.
    let lowered_clause_keys = settled_clause_keys.ok_or_else(unlowered)?;
    // FR-115: each operation a `pre`/`post` clause or an attempt names,
    // with the frame node lowering bound it to (FR-105, FR-114).
    let clause_frames = state_clause_forms
        .iter()
        .zip(&settled_clauses)
        .filter_map(|(form, lowered)| Some((form.operation.as_ref()?, lowered.binding.as_ref()?)));
    let attempt_frames = protocol_bindings
        .iter()
        .zip(&settled_attempts)
        .flat_map(|(bindings, lowered)| bindings.iter().zip(lowered))
        .map(|(bound, lowered)| (&bound.operation, &lowered.binding));
    // FR-381: a compensation template names its operation too, bound to the
    // same one anchor and frame node, so a requirement record may reference
    // an operation only a template names.
    let template_frames =
        checked_protocols
            .iter()
            .zip(&settled_templates)
            .flat_map(|(checked, lowered)| {
                checked
                    .obligations
                    .compensations()
                    .iter()
                    .zip(lowered)
                    .map(|(template, lowered)| (template.operation(), &lowered.binding))
            });
    let abstraction_frames = abstraction_operation_frames
        .iter()
        .map(|(operation, binding)| (operation, binding));
    let operation_frames = operation_frames(
        clause_frames
            .chain(attempt_frames)
            .chain(template_frames)
            .chain(abstraction_frames),
        exact,
    )
    .map_err(stopped)?;
    // FR-094: `check` is the model correspondence's only writer; it
    // holds exactly the model declaration nodes lowering keyed, and a
    // conflicting entry refused the lowering above (FR-303).
    let (
        semantic_graph,
        mut equality_producer_data,
        mut equality_producer_identities,
        mut dispatch_producer_decisions,
        clause_populations,
        model_correspondence,
        identities,
        binders,
        mut lowered_protocol_members,
        lowered_related_renames,
        related_canonical_positions,
    ) = (
        lowered.graph,
        lowered.equality_producer_data,
        lowered.equality_producer_identities,
        lowered.dispatch_producer_decisions,
        lowered.clause_populations,
        lowered.correspondence,
        lowered.functions,
        lowered.binders,
        lowered.protocol_members,
        lowered.related_renames,
        lowered.related_canonical_positions,
    );
    attach_related_positions(
        checked_protocols,
        &lowered_protocol_members,
        related_canonical_positions,
    )?;
    // FSpec FR-322-AC-388: a `related` end is named by its record's
    // position in the emitted array, which lowering fixed by sorting and
    // collapsing the records. Locate the end under that name now, in its
    // checked body, its recorded occurrences and its expression
    // bindings, so every route reads one `Location`.
    let related_renames: BTreeMap<String, String> = lowered_related_renames
        .into_iter()
        .filter_map(|(location, name)| match location.origin {
            Origin::TypeDeclaration { name: held } => Some((held, name)),
            _ => None,
        })
        .collect();
    if !related_renames.is_empty() {
        let moved = |location: &Location| match &location.origin {
            Origin::TypeDeclaration { name } => related_renames.get(name).map(|renamed| {
                Location::at(
                    Origin::TypeDeclaration {
                        name: renamed.clone(),
                    },
                    &location.path(),
                )
            }),
            _ => None,
        };
        occurrences.relocate(moved);
        equality_producer_data = relocate_application_rows(equality_producer_data, moved);
        for identity in equality_producer_identities.values_mut() {
            identity.relocate(moved);
        }
        equality_producer_identities =
            relocate_application_rows(equality_producer_identities, moved);
        dispatch_producer_decisions = relocate_application_rows(dispatch_producer_decisions, moved);
        // Duplicate authored `related by` rows that canonicalize to the
        // same emitted record share one source occurrence, just as the
        // lowering's canonical record array does.
        let canonical_related_sites: BTreeSet<_> = related_renames.values().cloned().collect();
        occurrences
            .deduplicate_locations(
                |location| match &location.origin {
                    Origin::TypeDeclaration { name } => canonical_related_sites.contains(name),
                    _ => false,
                },
                exact,
            )
            .map_err(stopped)?;
        for checked in checked_protocols.iter_mut() {
            for related in &mut checked.slots.related {
                for end in &mut related.ends {
                    *end = scope.facts.relocate(end, moved, exact).map_err(stopped)?;
                }
            }
        }
        for members in lowered_protocol_members.values_mut() {
            for expression in &mut members.expressions {
                if let Some(location) = moved(expression.location()) {
                    *expression = filament_checked::construct::checked_protocol_expression_bindings(
                        location,
                        expression.binders().to_vec(),
                    );
                }
            }
        }
        for (held, renamed) in &related_renames {
            if let Some(spans) = site_spans.remove(held) {
                site_spans.entry(renamed.clone()).or_insert(spans);
            }
        }
    }
    bind_predicate_joins(checked_protocols, protocol_places, &identities)?;
    let lowered = Lowered {
        occurrences,
        evaluation_units,
        function_formed,
        semantic_graph,
        checked_node_keys,
        parameter_spans,
        source_parameter_nodes,
        source_value_member_nodes,
        source_result_nodes,
        use_captures,
        equality_producer_data,
        equality_producer_identities,
        dispatch_producer_decisions,
        clause_populations,
        model_correspondence,
        identities,
        operation_frames,
        lowered_protocol_members,
        lowered_relations,
        lowered_syntheses: claims.lowered_syntheses,
    };
    let record_inputs = RecordInputs {
        binders,
        lowered_clause_keys,
        settled_clauses,
        settled_attempts,
        settled_templates,
        settled_temporal_keys,
        attempt_locations: sites.attempt_locations,
        template_locations: sites.template_locations,
        lowered_temporal,
        lowered_hyper: claims.lowered_hyper,
        lowered_finite_hyper: claims.lowered_finite_hyper,
        lowered_state_graph: claims.lowered_state_graph,
        lowered_rewards: claims.lowered_rewards,
        lowered_probabilistic: claims.lowered_probabilistic,
        lowered_hybrid_claims: claims.lowered_hybrid_claims,
        lowered_terminals,
        refinement_booleans,
    };
    Ok((lowered, record_inputs))
}

/// Give each `related` slot its position in the emitted record array and each
/// protocol its terminal node.
fn attach_related_positions(
    checked_protocols: &mut [protocol_clause::ProtocolDraft],
    lowered_protocol_members: &BTreeMap<String, lowering::AdmittedProtocolMembers>,
    mut related_canonical_positions: BTreeMap<(String, ProtocolNodeId), Vec<usize>>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    // Source slots retain every authored clause. Attach the positions
    // captured by the canonical sort, never a lookup by alias or key.
    for checked in checked_protocols.iter_mut() {
        checked.terminal_node = lowered_protocol_members
            .get(&checked.name)
            .and_then(|members| members.terminal.clone());
        let mut ordinals = BTreeMap::new();
        for related in &mut checked.slots.related {
            let ordinal = ordinals.entry(related.node).or_insert(0usize);
            let key = (checked.name.clone(), related.node);
            let Some(position) = related_canonical_positions
                .get(&key)
                .and_then(|positions| positions.get(*ordinal))
            else {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UncheckedProtocolFact,
                    ))),
                }]);
            };
            related.canonical_index = Some(*position);
            *ordinal += 1;
        }
        for (node, count) in ordinals {
            if related_canonical_positions
                .remove(&(checked.name.clone(), node))
                .is_none_or(|positions| positions.len() != count)
            {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UncheckedProtocolFact,
                    ))),
                }]);
            }
        }
    }
    if !related_canonical_positions.is_empty() {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::InternalFault(Box::new(
                KeyFault::UncheckedProtocolFact,
            ))),
        }]);
    }
    Ok(())
}

/// FR-218: bind each already-checked predicate join to its function node key
/// after the function declarations have been lowered.
fn bind_predicate_joins(
    checked_protocols: &mut [protocol_clause::ProtocolDraft],
    protocol_places: &[Option<usize>],
    identities: &[Option<NodeKey>],
) -> Result<(), Vec<SemanticCheckRefusal>> {
    for checked_index in protocol_places.iter().flatten().copied() {
        let Some(checked) = checked_protocols.get_mut(checked_index) else {
            return Err(vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]);
        };
        for pending in std::mem::take(&mut checked.pending_predicate_joins) {
            let identity = identities.get(pending.function).cloned().flatten();
            let Some(identity) = identity else {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]);
            };
            checked
                .parallels
                .push(filament_checked::construct::checked_parallel(
                    pending.node,
                    filament_checked::model::protocol::CheckedJoinPolicy::Predicate {
                        function: identity,
                    },
                    pending.joined,
                    pending.outstanding,
                ));
        }
        checked
            .parallels
            .sort_by_key(|parallel| parallel.node().index());
    }
    Ok(())
}
