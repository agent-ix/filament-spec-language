// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Records stage: one requirement record per claim site, and each lowered
//! declaration published with its `claim` occurrence.

use super::super::lowering::{
    hybrid_location, temporal_location, terminal_location, HybridSite, OperationBinding,
    TemporalSite, TerminalSite,
};
use super::super::*;
use super::claim_drafts::{CheckedTemporal, ClaimDrafts, ClaimScope};
use super::clauses::Clauses;
use super::environment::{Declarations, Environment, Spans};
use super::lowering::{
    AnchoredTimeSources, Lowered, LoweredClaimDrafts, LoweredClauses, LoweredProtocols,
    RecordInputs,
};
use super::protocols::Protocols;
use super::{graph_parts, unlowered, CheckRun};
use crate::model::normalize::EffectiveView;
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{EffectiveId, NodeKey};
use ix_trace_rs::implements;

type Requirements = std::collections::HashMap<OccurrenceKey, claims::RequirementRecord>;

type StateFacts = BTreeMap<source_facts::StateClauseKey, source_facts::StateClauseFacts>;

/// The populations each operation's contract clauses range over.
type ContractPopulations =
    BTreeMap<(EffectiveId, String), std::collections::BTreeSet<PopulationDomain>>;

/// The populations each clause ranges over, by its node.
type ClausePopulations = BTreeMap<NodeKey, std::collections::BTreeSet<PopulationDomain>>;

/// The records and the published claim nodes.
pub(in crate::check) struct Records {
    pub(in crate::check) requirements: Requirements,
    pub(in crate::check) state_clauses: Vec<CheckedStateClause>,
    /// The FSL facts of each state clause.
    pub(in crate::check) state_clause_facts: StateFacts,
    pub(in crate::check) temporal_clauses:
        Vec<filament_checked::model::temporal::CheckedTemporalClauseNode>,
    pub(in crate::check) temporal_clause_facts: Vec<source_facts::TemporalClauseFacts>,
    pub(in crate::check) hyper_nodes: Vec<filament_checked::model::hyper::CheckedHyperClause>,
    pub(in crate::check) hyper_clause_facts: Vec<source_facts::HyperClauseFacts>,
    pub(in crate::check) finite_hyper_nodes: Vec<hyper_clause::CheckedFiniteHyperClause>,
    pub(in crate::check) state_graph_nodes:
        Vec<filament_checked::model::state_graph::CheckedStateGraphClaim>,
    pub(in crate::check) state_graph_claim_facts: Vec<source_facts::StateGraphClaimFacts>,
    pub(in crate::check) probabilistic_model: probabilistic::ProbabilisticModelDraft,
    pub(in crate::check) hybrid_claim_sites: Vec<ClauseSite>,
}

/// The clauses the graph still publishes, each terminal with its `claim`
/// occurrence. The state clauses are in [`Records`].
pub(in crate::check) struct RecordedClauses {
    pub(in crate::check) operation_clauses:
        Vec<filament_checked::model::operation_clause::CheckedOperationClause>,
    pub(in crate::check) operation_clause_facts:
        BTreeMap<source_facts::OperationClauseKey, source_facts::OperationClauseFacts>,
    pub(in crate::check) type_invariants: Vec<type_invariant::TypeInvariantDraft>,
    pub(in crate::check) terminals: Vec<terminal::TerminalDraft>,
    pub(in crate::check) timed_models: Vec<timed_model::TimedModelDraft>,
}

/// The protocols with their attempts, accesses and compensation operations,
/// and the refinements with their requirement records.
pub(in crate::check) struct RecordedProtocols {
    pub(in crate::check) checked_protocols: Vec<protocol_clause::ProtocolDraft>,
    pub(in crate::check) protocol_bindings: Vec<Vec<protocol_clause::BoundAttempt>>,
    pub(in crate::check) protocol_places: Vec<Option<usize>>,
    pub(in crate::check) refinements: Vec<RefinementDraft>,
}

/// The claim drafts the graph still reads. The others are published in
/// [`Records`].
pub(in crate::check) struct PublishedClaims {
    pub(in crate::check) checked_relations: Vec<hyper_clause::RelationDraft>,
    pub(in crate::check) checked_hybrid_models: Vec<hybrid::CheckedHybridModel>,
    pub(in crate::check) checked_hybrid_claim_list: Vec<hybrid::CheckedHybridClaim>,
    pub(in crate::check) checked_hybrid_syntheses: Vec<hybrid_synthesis::CheckedHybridSynthesis>,
    pub(in crate::check) time_units: time_units::TimeUnits,
}

/// The stage's output, with the hand-overs it made.
pub(in crate::check) struct RecordedStage {
    pub(in crate::check) records: Records,
    pub(in crate::check) clauses: RecordedClauses,
    pub(in crate::check) protocols: RecordedProtocols,
    pub(in crate::check) claims: PublishedClaims,
}

/// The earlier outputs the stage reads or adds to.
pub(in crate::check) struct Earlier<'a> {
    pub(in crate::check) unit: &'a Declarations<()>,
    pub(in crate::check) time_sources: &'a AnchoredTimeSources,
    pub(in crate::check) environment: &'a Environment<ClaimScope>,
    pub(in crate::check) lowered: &'a Lowered,
    pub(in crate::check) spans: &'a mut Spans,
}

/// The earlier outputs the stage consumes.
pub(in crate::check) struct Rewritten {
    pub(in crate::check) value_claims: Vec<claims::ValueClaim>,
    pub(in crate::check) inputs: RecordInputs,
    pub(in crate::check) clauses: LoweredClauses,
    pub(in crate::check) protocols: LoweredProtocols,
    pub(in crate::check) claims: LoweredClaimDrafts,
}

/// What every step of the stage reads.
struct Reading<'a> {
    unit: &'a Declarations<()>,
    environment: &'a Environment<ClaimScope>,
    occurrences: &'a family::DeclarationOccurrences<Location>,
    node_limit: u64,
    /// The stage's bounded copies, records and orderings.
    exact: crate::check::exact_ops::Exact<'a>,
}

/// The state clauses published, with the populations they range over.
struct StateClauses {
    state_clauses: Vec<CheckedStateClause>,
    facts: StateFacts,
    populations: Populations,
}

struct Populations {
    contract: ContractPopulations,
    clause: ClausePopulations,
}

/// Record every claim site of the unit and publish its claim nodes.
///
/// This takes the lowered clauses, protocols and claim drafts, and returns
/// what the graph still reads of them as [`RecordedClauses`],
/// [`RecordedProtocols`] and [`PublishedClaims`].
///
/// # Errors
///
/// The refusals of the first step that refuses.
pub(in crate::check) fn check(
    earlier: Earlier<'_>,
    rewritten: Rewritten,
    run: &CheckRun<'_>,
) -> Result<RecordedStage, Vec<SemanticCheckRefusal>> {
    let Earlier {
        unit,
        time_sources,
        environment,
        lowered,
        spans,
    } = earlier;
    let Rewritten {
        value_claims,
        inputs,
        clauses,
        protocols,
        claims: drafts,
    } = rewritten;
    let Clauses {
        typed_clauses,
        state_clause_forms,
        state_clause_names: _,
        operation_clauses,
        operation_clause_facts,
        type_invariants,
        type_invariant_carried: _,
        mut terminals,
        precondition_reads: _,
        timed_models,
    } = clauses.into_clauses();
    let Protocols {
        mut checked_protocols,
        protocol_bindings,
        protocol_places,
        access_views,
        mut refinements,
        selected_protocols: _,
    } = protocols.into_protocols();
    let ClaimDrafts {
        checked_temporal,
        checked_hyper,
        checked_relations,
        checked_finite_hyper,
        checked_state_graph_claims,
        checked_hybrid_models,
        checked_hybrid_claim_list,
        checked_hybrid_syntheses,
        checked_extension_forms: _,
        mut probabilistic_model,
        probabilistic_formed_units: _,
        time_units,
    } = drafts.into_claims();
    let RecordInputs {
        binders,
        lowered_clause_keys,
        settled_clauses,
        settled_attempts,
        settled_templates,
        settled_temporal_keys,
        attempt_locations,
        template_locations,
        lowered_temporal,
        lowered_hyper,
        lowered_finite_hyper,
        lowered_state_graph,
        lowered_rewards,
        lowered_probabilistic,
        lowered_hybrid_claims,
        lowered_terminals,
        refinement_booleans,
    } = inputs;
    let exec = run.stage_exec();
    let reading = Reading {
        unit,
        environment,
        occurrences: &lowered.occurrences,
        node_limit: run.limits.nodes(),
        exact: crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
    };
    // ADR-012 §13.5, ADR-011 E7: exactly one record per claim site,
    // keyed by the `expression` occurrence recorded at the site's own
    // location (ADR-013 O-07). A claim that cannot be keyed is a fault,
    // never an omission.
    let exact = crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage());
    let mut requirements = claims::key_claims(
        value_claims,
        &lowered.occurrences,
        &lowered.semantic_graph,
        &binders,
        exact,
    )
    .map_err(|stop| {
        vec![crate::check::stage_exec::stop_refusal(
            &root(Origin::Expression),
            &stop,
        )]
    })?
    .map_err(|fault| {
        vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::InternalFault(Box::new(fault))),
        }]
    })?;
    let StateClauses {
        state_clauses,
        facts: state_clause_facts,
        populations,
    } = publish_state_clauses(
        &reading,
        state_clause_forms,
        typed_clauses,
        settled_clauses,
        &lowered_clause_keys,
        &mut requirements,
    )?;
    if let Some(views) = access_views {
        classify_accesses(
            &reading,
            views,
            &protocol_places,
            &protocol_bindings,
            &state_clauses,
            &mut checked_protocols,
        )?;
    }
    // FR-337: each emitted temporal clause's node, its `claim`
    // occurrence and its `over` node; FR-326 "Requirement record": its
    // `temporal-satisfaction` record, keyed by that occurrence.
    if lowered_temporal.len() != checked_temporal.len()
        || lowered_temporal.iter().any(Option::is_none)
    {
        return Err(unlowered());
    }
    if lowered_hyper.len() != checked_hyper.len()
        || lowered_finite_hyper.len() != checked_finite_hyper.len()
        || lowered.lowered_relations.len() != checked_relations.len()
        || lowered_state_graph.len() != checked_state_graph_claims.len()
        || lowered.lowered_syntheses.len() != environment.checked_syntheses.len()
    {
        return Err(unlowered());
    }
    let lowered_probabilistic = lowered_probabilistic.ok_or_else(unlowered)?;
    record_claim_spans(
        &checked_hyper,
        &checked_finite_hyper,
        &checked_relations,
        spans,
    );
    key_terminals(&reading, &lowered_terminals, &mut terminals)?;
    let (hyper_nodes, hyper_clause_facts) = publish_hyper(&reading, checked_hyper, &lowered_hyper)?;
    let finite_hyper_nodes = publish_finite_hyper(
        &reading,
        hyper_nodes.len(),
        checked_finite_hyper,
        &lowered_finite_hyper,
    )?;
    let (state_graph_nodes, state_graph_claim_facts) = publish_state_graph(
        &reading,
        checked_state_graph_claims,
        &lowered_state_graph,
        &mut requirements,
    )?;
    key_probabilistic(
        &reading,
        lowered_rewards,
        lowered_probabilistic,
        &mut probabilistic_model,
    )?;
    let (temporal_clauses, temporal_clause_facts) = publish_temporal(
        &reading,
        checked_temporal,
        lowered_temporal,
        settled_temporal_keys,
        &mut requirements,
    )?;
    let hybrid_claim_sites = record_hybrid_claims(
        &reading,
        &checked_hybrid_models,
        &checked_hybrid_claim_list,
        lowered_hybrid_claims,
        &mut requirements,
    )?;
    record_refinements(
        &reading,
        time_sources.time_sources(),
        &refinement_booleans,
        &populations,
        &state_clauses,
        &mut refinements,
        &mut requirements,
        crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
    )?;
    bind_attempts(
        &reading,
        &protocol_bindings,
        &settled_attempts,
        &attempt_locations,
        &lowered_clause_keys,
        &mut checked_protocols,
        &mut requirements,
    )?;
    bind_compensations(
        &reading,
        &settled_templates,
        &template_locations,
        &mut checked_protocols,
        &mut requirements,
    )?;
    Ok(RecordedStage {
        records: Records {
            requirements,
            state_clauses,
            state_clause_facts,
            temporal_clauses,
            temporal_clause_facts,
            hyper_nodes,
            hyper_clause_facts,
            finite_hyper_nodes,
            state_graph_nodes,
            state_graph_claim_facts,
            probabilistic_model,
            hybrid_claim_sites,
        },
        clauses: RecordedClauses {
            operation_clauses,
            operation_clause_facts,
            type_invariants,
            terminals,
            timed_models,
        },
        protocols: RecordedProtocols {
            checked_protocols,
            protocol_bindings,
            protocol_places,
            refinements,
        },
        claims: PublishedClaims {
            checked_relations,
            checked_hybrid_models,
            checked_hybrid_claim_list,
            checked_hybrid_syntheses,
            time_units,
        },
    })
}

/// FR-104 "Requirements": one `operation-contract` record per clause, keyed
/// by its `claim` occurrence, and one per frame of an operation a `pre` or
/// `post` clause names.
#[implements("FR-104-AC-5")]
fn publish_state_clauses(
    reading: &Reading<'_>,
    state_clause_forms: Vec<StateClauseDeclaration>,
    typed_clauses: Vec<state_clause::TypedStateClause>,
    settled_clauses: Vec<lowering::LoweredClause>,
    lowered_clause_keys: &[NodeKey],
    requirements: &mut Requirements,
) -> Result<StateClauses, Vec<SemanticCheckRefusal>> {
    let Reading {
        environment,
        occurrences,
        node_limit,
        ..
    } = *reading;
    let scope = environment.scope.scope();
    // FR-146 "Claim extent": the populations each operation's contract
    // clauses range over, which its refinement `Step` records add.
    let mut contract_populations = ContractPopulations::new();
    // ... and the populations each clause ranges over, by its node, which
    // a hypothesis adds to every record.
    let mut clause_populations = ClausePopulations::new();
    let mut facts = StateFacts::new();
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
                node_limit,
                &location,
                reading.exact,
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
            facts.insert(
                (checked.identity().clone(), checked.claim().clone()),
                source_facts::StateClauseFacts {
                    spans: form.spans,
                    presence_only: form.presence_only_postcondition,
                },
            );
            Ok(checked)
        })
        .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
    Ok(StateClauses {
        state_clauses,
        facts,
        populations: Populations {
            contract: contract_populations,
            clause: clause_populations,
        },
    })
}

/// FR-220: each attempt inside a `parallel` classified as a load, a
/// store, a read-modify-write or local over the places its enclosing
/// `parallel` controls share, with its ordering admitted and, under a
/// weak default, its shape.
#[implements("FR-503-AC-7")]
fn classify_accesses(
    reading: &Reading<'_>,
    views: Vec<EffectiveView>,
    protocol_places: &[Option<usize>],
    protocol_bindings: &[Vec<protocol_clause::BoundAttempt>],
    state_clauses: &[CheckedStateClause],
    checked_protocols: &mut [protocol_clause::ProtocolDraft],
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let unit = reading.unit;
    let scope = reading.environment.scope.scope();
    let exact = reading.exact;
    let types = scope
        .types()
        .checked_copy(exact.bounds(), exact.storage())
        .map_err(|stop| {
            vec![crate::check::stage_exec::stop_refusal(
                &root(Origin::Expression),
                &stop,
            )]
        })?;
    let model = crate::model::state::StateModel::from_views(
        views,
        types,
        crate::model::accounting::ModelNormalizationLimits::default(),
    );
    let mut access_refusals = Vec::new();
    for (index, protocol) in unit.protocols.iter().enumerate() {
        let Some(checked_index) = protocol_places.get(index).copied().flatten() else {
            continue;
        };
        let (Some(checked), Some(bound)) = (
            checked_protocols.get_mut(checked_index),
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
                    crate::model::footprint::parameter_target(value_type)
                        .map(|target| (name.clone(), target))
                })
                .collect();
            crate::model::footprint::derive_from(
                scope.types(),
                state_clauses,
                &model,
                None,
                None,
                crate::model::footprint::Operation {
                    receiver_type: binding.receiver.clone(),
                    declaring,
                    operation: binding.operation.declaration(),
                    arguments: &arguments,
                },
                &|_| true,
                exact.bounds(),
                exact.storage(),
            )
        });
        match classified {
            Ok(accesses) => checked.set_accesses(accesses),
            Err(found) => {
                access_refusals.extend(found.into_iter().map(|(_, refusal)| refusal));
            }
        }
    }
    if !access_refusals.is_empty() {
        return Err(access_refusals);
    }
    Ok(())
}

/// FR-488 "Outputs": locate the sites no declared form spans (slots, conjunct
/// slots, skipped operations) at their conjunct or clause.
fn record_claim_spans(
    checked_hyper: &[hyper_clause::HyperClauseDraft],
    checked_finite_hyper: &[hyper_clause::CheckedFiniteHyperClause],
    checked_relations: &[hyper_clause::RelationDraft],
    spans: &mut Spans,
) {
    let Spans {
        site_spans,
        type_spans,
    } = spans;
    graph_parts::record_hyper_spans(checked_hyper, checked_finite_hyper, type_spans, site_spans);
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
}

/// FR-411: each terminal node's `claim` occurrence, the key a reader of the
/// emitted package finds the declaration's node by.
fn key_terminals(
    reading: &Reading<'_>,
    lowered_terminals: &[super::lowering::LoweredTerminal],
    terminals: &mut [terminal::TerminalDraft],
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let occurrences = reading.occurrences;
    for (index, (model, package), key) in lowered_terminals {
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
    Ok(())
}

/// FR-488 "Outputs": each hyper clause carries its `claim` occurrence, the
/// `clause` of FR-315's `HyperProductIdentity`.
#[allow(
    clippy::type_complexity,
    reason = "the nodes and their facts, side by side"
)]
fn publish_hyper(
    reading: &Reading<'_>,
    checked_hyper: Vec<hyper_clause::HyperClauseDraft>,
    lowered_hyper: &[lowering::LoweredHyperClause],
) -> Result<
    (
        Vec<filament_checked::model::hyper::CheckedHyperClause>,
        Vec<source_facts::HyperClauseFacts>,
    ),
    Vec<SemanticCheckRefusal>,
> {
    let occurrences = reading.occurrences;
    let hyper_nodes = checked_hyper
        .into_iter()
        .zip(lowered_hyper)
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
    Ok(hyper_nodes.into_iter().unzip())
}

/// Each finite hyper clause assembled at its `claim` occurrence, numbered
/// after the `behaviours` hyper clauses.
fn publish_finite_hyper(
    reading: &Reading<'_>,
    behaviours: usize,
    checked_finite_hyper: Vec<hyper_clause::CheckedFiniteHyperClause>,
    lowered_finite_hyper: &[lowering::LoweredFiniteHyperClause],
) -> Result<Vec<hyper_clause::CheckedFiniteHyperClause>, Vec<SemanticCheckRefusal>> {
    let occurrences = reading.occurrences;
    checked_finite_hyper
        .into_iter()
        .zip(lowered_finite_hyper)
        .enumerate()
        .map(|(finite_index, (checked, lowered))| {
            let location = hyper_clause::lowering::hyper_location(
                behaviours + finite_index,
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
        .collect()
}

/// FR-410 "Outputs": each state-graph claim carries its `claim` occurrence;
/// FR-165 "Requirement record": its `temporal-satisfaction` record, keyed by
/// that occurrence.
#[allow(
    clippy::type_complexity,
    reason = "the nodes and their facts, side by side"
)]
fn publish_state_graph(
    reading: &Reading<'_>,
    checked_state_graph_claims: Vec<state_graph_claim::StateGraphClaimDraft>,
    lowered_state_graph: &[lowering::LoweredStateGraphClaim],
    requirements: &mut Requirements,
) -> Result<
    (
        Vec<filament_checked::model::state_graph::CheckedStateGraphClaim>,
        Vec<source_facts::StateGraphClaimFacts>,
    ),
    Vec<SemanticCheckRefusal>,
> {
    let occurrences = reading.occurrences;
    let mut state_graph_nodes = Vec::with_capacity(checked_state_graph_claims.len());
    for (index, (checked, lowered)) in checked_state_graph_claims
        .into_iter()
        .zip(lowered_state_graph)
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
            reading.exact,
        )
        .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)])?;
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
    Ok(state_graph_nodes.into_iter().unzip())
}

/// FR-498 "Outputs": each probabilistic claim carries its node's one `claim`
/// occurrence.
fn key_probabilistic(
    reading: &Reading<'_>,
    lowered_rewards: Vec<Option<lowering::LoweredReward>>,
    lowered_probabilistic: Vec<super::lowering::LoweredProbabilisticClaim>,
    probabilistic_model: &mut probabilistic::ProbabilisticModelDraft,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let occurrences = reading.occurrences;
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
    Ok(())
}

/// FR-337: each temporal clause's node, `claim` occurrence and `over` node,
/// with its FR-326 `temporal-satisfaction` record.
#[allow(
    clippy::type_complexity,
    reason = "the nodes and their facts, side by side"
)]
fn publish_temporal(
    reading: &Reading<'_>,
    checked_temporal: Vec<CheckedTemporal>,
    lowered_temporal: Vec<Option<lowering::LoweredTemporalClause>>,
    settled_temporal_keys: Option<Vec<NodeKey>>,
    requirements: &mut Requirements,
) -> Result<
    (
        Vec<filament_checked::model::temporal::CheckedTemporalClauseNode>,
        Vec<source_facts::TemporalClauseFacts>,
    ),
    Vec<SemanticCheckRefusal>,
> {
    let Reading {
        unit,
        environment,
        occurrences,
        ..
    } = *reading;
    let scope = environment.scope.scope();
    let models = environment.models.as_slice();
    let object_types = &environment.model_tables.object_types;
    let object_nodes = &environment.model_tables.object_nodes;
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
                    NamedScope::of(models, scope, unit.source_owners.get(checked.name()));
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
                        .map(|domain| population_domain_key(object_types, object_nodes, domain))
                        .collect::<Result<Vec<_>, _>>()
                };
                {
                    let claimed = checked.claim().clone();
                    let extent = claimed
                        .populations()
                        .iter()
                        .map(|domain| {
                            population_domain_key(
                                object_types,
                                object_nodes,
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
                        reading.exact,
                    )
                    .map_err(|stop| {
                        vec![crate::check::stage_exec::stop_refusal(&location, &stop)]
                    })?;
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
    Ok(temporal_clauses.into_iter().unzip())
}

fn record_hybrid_claims(
    reading: &Reading<'_>,
    checked_hybrid_models: &[hybrid::CheckedHybridModel],
    checked_hybrid_claim_list: &[hybrid::CheckedHybridClaim],
    lowered_hybrid_claims: Vec<(usize, lowering::LoweredHybridClaim)>,
    requirements: &mut Requirements,
) -> Result<Vec<ClauseSite>, Vec<SemanticCheckRefusal>> {
    let Reading {
        unit, occurrences, ..
    } = *reading;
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
        let declared = unit.hybrid_claims.get(index).ok_or_else(unkeyable)?;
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
            reading.exact,
        )
        .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)])?;
        match requirements.entry(OccurrenceKey::new(claims::wire(lowered.key), claim.clone())) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(record);
            }
            std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
        }
    }
    Ok(hybrid_claim_sites)
}

#[allow(clippy::too_many_arguments)]
fn record_refinements(
    reading: &Reading<'_>,
    time_sources: &[ModelTimeSource],
    refinement_booleans: &BTreeMap<String, NodeKey>,
    populations: &Populations,
    state_clauses: &[CheckedStateClause],
    refinements: &mut [RefinementDraft],
    requirements: &mut Requirements,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let Reading {
        environment,
        node_limit,
        ..
    } = *reading;
    let scope = environment.scope.scope();
    let models = environment.models.as_slice();
    let object_types = &environment.model_tables.object_types;
    let object_nodes = &environment.model_tables.object_nodes;
    // FR-144 "Requirement record and request": one `temporal-satisfaction`
    // record per refinement the package emits, keyed by the `declaration`
    // occurrence of its V2 node (FSpec FR-375), with the TP-5 form. A
    // refinement the V2 slice does not emit is refused below unless a
    // test asked for its package unwritten, and then has no node to key.
    for checked in refinements {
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
        let stopped = |stop: filament_exact::Stop| {
            vec![crate::check::stage_exec::stop_refusal(&location, &stop)]
        };
        let identity = checked
            .v2_identity(exact)
            .map_err(stopped)?
            .map_err(|_| unkeyable())?;
        let node = claims::wire(identity.clone());
        let boolean = refinement_booleans
            .get(checked.name())
            .cloned()
            .ok_or_else(unkeyable)?;
        let role = filament_exact::Role::construct(
            "declaration".to_owned(),
            exact.bounds(),
            exact.storage(),
        )
        .map_err(stopped)?;
        let occurrence = OccurrenceKey::new(
            node.clone(),
            filament_exact::Origin::construct(role, 0, exact.bounds(), exact.storage())
                .map_err(stopped)?,
        );
        // FR-430: a refinement whose concrete model is `time dense` is
        // EN-6's item. EN-6's refinement product reads only a dense
        // concrete subject, so a `tick` refinement is not marked and
        // goes to the explicit-state engines.
        let concrete = models.iter().find(|model| {
            model.alias() == Some(checked.concrete_model())
                && model.selection() == checked.concrete_model_selection()
        });
        let concrete_source = match concrete {
            Some(model) => crate::check::temporal_clause::timed::time_source_of(
                time_sources
                    .iter()
                    .filter(|source| source.source == TimeSourceKind::Dense),
                model,
                exact,
            )
            .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)])?,
            None => None,
        };
        let dense = concrete_source.is_some();
        let wanted = checked.requirements(node);
        let record = claims::RequirementRecord::unguarded(
            if dense { wanted.over_timed() } else { wanted },
            ValueType::Boolean,
            claims::wire(boolean.clone()),
            references::ModelReferences::new(Default::default(), [], None),
            reading.exact,
        )
        .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)])?;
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
            object_node_of(object_types, object_nodes, object)
        };
        let inputs = step_simulation::ExtentInputs {
            node: identity,
            boolean,
            contracts: &populations.contract,
            clauses: &populations.clause,
            object_node: &object_node,
            types: scope.types(),
            position_limit: node_limit,
            location: &location,
            exact,
        };
        let written = step_simulation::simulation_records(checked, state_clauses, &inputs)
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
    Ok(())
}

#[implements("FR-114-AC-1")]
fn bind_attempts(
    reading: &Reading<'_>,
    protocol_bindings: &[Vec<protocol_clause::BoundAttempt>],
    settled_attempts: &[Vec<lowering::LoweredAttempt>],
    attempt_locations: &[Vec<Location>],
    lowered_clause_keys: &[NodeKey],
    checked_protocols: &mut [protocol_clause::ProtocolDraft],
    requirements: &mut Requirements,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let Reading {
        unit,
        environment,
        node_limit,
        ..
    } = *reading;
    let scope = environment.scope.scope();
    let copy_operation = |operation: &filament_checked::model::operation::ClauseOperation| {
        operation
            .checked_copy(reading.exact.bounds(), reading.exact.storage())
            .map_err(|stop| {
                vec![crate::check::stage_exec::stop_refusal(
                    &root(Origin::Expression),
                    &stop,
                )]
            })
    };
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
        .zip(settled_attempts)
        .zip(attempt_locations)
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
                node_limit,
                location,
                reading.exact,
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
            let form =
                unit.protocols
                    .iter()
                    .find(|protocol| protocol.name.name == checked.name)
                    .and_then(|protocol| {
                        protocol.attempts.iter().find(|form| {
                            form.declaration == bound.declaration && form.recommendation
                        })
                    });
            if let Some(form) = form {
                recommendations.push(filament_checked::construct::checked_recommendation(
                    bound.declaration,
                    form.role.name.clone(),
                    copy_operation(&bound.operation)?,
                    bound.receiver.clone(),
                    anchor,
                    contracts,
                ));
                continue;
            }
            attempts.push(filament_checked::construct::checked_attempt(
                bound.declaration,
                copy_operation(&bound.operation)?,
                bound.receiver.clone(),
                anchor,
                frame,
                contracts,
            ));
        }
        checked.attempts = attempts;
        checked.recommendations = recommendations;
    }
    Ok(())
}

fn bind_compensations(
    reading: &Reading<'_>,
    settled_templates: &[Vec<lowering::LoweredAttempt>],
    template_locations: &[Vec<Location>],
    checked_protocols: &mut [protocol_clause::ProtocolDraft],
    requirements: &mut Requirements,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let Reading {
        environment,
        node_limit,
        ..
    } = *reading;
    let scope = environment.scope.scope();
    // FR-381 "Compensation registration": each template bound to its
    // operation's one anchor and frame node, with the one frame record
    // FR-114 keys at the frame (equal for every attempt, clause and
    // template naming the operation, so the entry is kept once).
    for ((checked, lowered), locations) in checked_protocols
        .iter_mut()
        .zip(settled_templates)
        .zip(template_locations)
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
            let populations: Vec<(PopulationDomain, filament_exact::NodeKey)> = template
                .frame_population()
                .cloned()
                .zip(lowered_template.population_object.clone())
                .into_iter()
                .collect();
            let record = state_clause::frame_record(
                template.operation(),
                frame.clone(),
                &populations,
                lowered_template.boolean.clone(),
                scope.types(),
                node_limit,
                location,
                reading.exact,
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
            bindings.push(filament_checked::construct::checked_operation_nodes(
                anchor, frame,
            ));
        }
        checked.compensation_operations = bindings;
    }
    Ok(())
}
