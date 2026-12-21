// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Claim families stage of the checking pass: the temporal clauses,
//! probabilistic and extension declarations, task set releases and mode
//! switches, state-graph claims, hybrid declarations and hyper clauses.

use super::super::*;
use super::clauses::Clauses;
use super::environment::{AdmittedTaskSets, Declarations, Environment};
use super::functions::Functions;
use super::protocols::{GatedClauses, Protocols};
use super::{Budget, CheckRun};
use crate::check::assemble::task_set_owner;
use filament_semantic_value::quantity::UnitTable;

/// What the claim families checked to.
pub(in crate::check) struct ClaimDrafts {
    /// Each temporal clause that checked, with its declaration index and its
    /// typed conditions.
    pub(in crate::check) checked_temporal: Vec<CheckedTemporal>,
    pub(in crate::check) checked_hyper: Vec<hyper_clause::HyperClauseDraft>,
    pub(in crate::check) checked_relations: Vec<hyper_clause::RelationDraft>,
    pub(in crate::check) checked_finite_hyper: Vec<hyper_clause::CheckedFiniteHyperClause>,
    pub(in crate::check) checked_state_graph_claims: Vec<state_graph_claim::StateGraphClaimDraft>,
    pub(in crate::check) checked_hybrid_models: Vec<hybrid::CheckedHybridModel>,
    pub(in crate::check) checked_hybrid_claim_list: Vec<hybrid::CheckedHybridClaim>,
    pub(in crate::check) checked_hybrid_syntheses: Vec<hybrid_synthesis::CheckedHybridSynthesis>,
    pub(in crate::check) checked_extension_forms: Vec<Option<extension::CheckedExtensionForm>>,
    pub(in crate::check) probabilistic_model: probabilistic::ProbabilisticModelDraft,
    pub(in crate::check) probabilistic_formed_units: UnitTable,
    pub(in crate::check) time_units: time_units::TimeUnits,
}

/// A temporal clause's declaration index, check and typed conditions.
pub(in crate::check) type CheckedTemporal = (
    usize,
    temporal_clause::ClauseCheck,
    temporal_clause::condition::TypedConditions,
);

/// The scope the claims were checked in and the later stages go on with: it
/// holds the step identity types when a temporal clause can read a protocol's
/// steps.
pub(in crate::check) struct ClaimScope(Scope);

impl ClaimScope {
    pub(in crate::check) fn scope(&self) -> &Scope {
        &self.0
    }

    pub(in crate::check) fn into_scope(self) -> Scope {
        self.0
    }
}

/// The task sets with their releases and mode switches checked.
pub(in crate::check) struct ReleasedTaskSets(task_set::TaskSetsDraft);

impl ReleasedTaskSets {
    pub(in crate::check) fn into_task_sets(self) -> task_set::TaskSetsDraft {
        self.0
    }
}

/// The stage's output, with the two hand-overs it made.
pub(in crate::check) struct CheckedStage {
    pub(in crate::check) claims: ClaimDrafts,
    pub(in crate::check) environment: Environment<ClaimScope>,
    pub(in crate::check) task_sets: ReleasedTaskSets,
}

/// A step reached a refusal that ends the check.
struct Halt;

/// What every step of the stage checks against and adds to.
struct Typing<'a, 'r> {
    unit: &'a Declarations,
    environment: &'a Environment<ClaimScope>,
    run: &'a CheckRun<'r>,
    budget: &'a mut Budget,
    /// The check's working refusals, in the order they are reported.
    refusals: Vec<SemanticCheckRefusal>,
}

/// The earlier outputs the stage only reads.
pub(in crate::check) struct Earlier<'a> {
    pub(in crate::check) functions: &'a Functions,
    pub(in crate::check) clauses: &'a GatedClauses,
    pub(in crate::check) protocols: &'a Protocols,
}

/// Check every claim family of `unit`, drawing on `budget`.
///
/// This takes the environment's scope and the admitted task sets, and returns
/// them as [`ClaimScope`] and [`ReleasedTaskSets`]. It succeeds only when the
/// working refusals are empty.
///
/// # Errors
///
/// The internal fault of a step identity environment that does not form; the
/// refused hybrid synthesis forms alone; else the working `refusals` with
/// every refusal of this stage up to the first one that ends the check.
#[implements("FSpec-FR-322-AC-481", "FSpec-FR-828-AC-3", "FSpec-FR-828-AC-10")]
pub(in crate::check) fn check(
    unit: &Declarations,
    environment: Environment,
    task_sets: AdmittedTaskSets,
    earlier: Earlier<'_>,
    budget: &mut Budget,
    run: &CheckRun<'_>,
    refusals: Vec<SemanticCheckRefusal>,
) -> Result<CheckedStage, Vec<SemanticCheckRefusal>> {
    let Earlier {
        functions,
        clauses,
        protocols,
    } = earlier;
    let environment = claim_scope(unit, environment, protocols, &budget.contract_exec)?;
    let time_units = time_units::TimeUnits::new(
        &unit.units,
        &unit.nominal_spans,
        &environment.models,
        &unit.dimension_equivalences,
        &environment.source,
        &environment.package_name,
        crate::check::exact_ops::Exact::new(
            budget.contract_exec.bounds(),
            budget.contract_exec.storage(),
        ),
    )
    .map_err(|stop| {
        vec![crate::check::stage_exec::stop_refusal(
            &root(Origin::Expression),
            &stop,
        )]
    })?;
    let mut typing = Typing {
        unit,
        environment: &environment,
        run,
        budget,
        refusals,
    };
    let checked = check_families(
        &mut typing,
        task_sets,
        &functions.hybrid_bodies,
        clauses.clauses(),
        &protocols.checked_protocols,
        &time_units,
    );
    let refusals = typing.refusals;
    match checked {
        // The hybrid synthesis forms end the check with their own refusals.
        Err(Stop::Refused(found)) => Err(found),
        Err(Stop::Halt(Halt)) => Err(refusals),
        Ok(_) if !refusals.is_empty() => Err(refusals),
        Ok(families) => Ok(CheckedStage {
            claims: ClaimDrafts {
                checked_temporal: families.temporal,
                checked_hyper: families.hyper.behaviours,
                checked_relations: families.hyper.relations,
                checked_finite_hyper: families.hyper.finite,
                checked_state_graph_claims: families.state_graph,
                checked_hybrid_models: families.hybrid.models,
                checked_hybrid_claim_list: families.hybrid.claims,
                checked_hybrid_syntheses: families.hybrid.syntheses,
                checked_extension_forms: families.declared.extension_forms,
                probabilistic_model: families.declared.probabilistic_model,
                probabilistic_formed_units: families.declared.probabilistic_formed_units,
                time_units,
            },
            task_sets: families.declared.task_sets,
            environment,
        }),
    }
}

/// Why the stage ends before its last step.
enum Stop {
    Halt(Halt),
    /// These refusals alone, without the working list.
    Refused(Vec<SemanticCheckRefusal>),
}

impl From<Halt> for Stop {
    fn from(halt: Halt) -> Self {
        Self::Halt(halt)
    }
}

/// What each step checked to.
struct Families {
    temporal: Vec<CheckedTemporal>,
    declared: Declared,
    state_graph: Vec<state_graph_claim::StateGraphClaimDraft>,
    hybrid: Hybrids,
    hyper: Hypers,
}

/// Run the families in the order their refusals are reported.
fn check_families(
    typing: &mut Typing<'_, '_>,
    task_sets: AdmittedTaskSets,
    hybrid_bodies: &[fsl_forms::Expression],
    clauses: &Clauses,
    checked_protocols: &[protocol_clause::ProtocolDraft],
    time_units: &time_units::TimeUnits,
) -> Result<Families, Stop> {
    let temporal = check_temporal(typing, checked_protocols, time_units)?;
    let declared = check_declared(typing, task_sets, &clauses.precondition_reads, time_units);
    let collided = claim_name_collisions(typing, &clauses.state_clause_names);
    let state_graph = check_state_graph(typing, &collided)?;
    let hybrid = check_hybrids(typing, hybrid_bodies, time_units)?;
    let hyper = check_hyper(typing, checked_protocols, time_units)?;
    Ok(Families {
        temporal,
        declared,
        state_graph,
        hybrid,
        hyper,
    })
}

/// Declare the step identity types in the environment's scope when the unit
/// holds both a checked protocol and a temporal clause.
fn claim_scope(
    unit: &Declarations,
    environment: Environment,
    protocols: &Protocols,
    exec: &crate::check::stage_exec::StageExec,
) -> Result<Environment<ClaimScope>, Vec<SemanticCheckRefusal>> {
    let reads_steps = !protocols.checked_protocols.is_empty() && !unit.temporal_clauses.is_empty();
    let package_name = environment.package_name.clone();
    environment.try_map_scope(|scope| {
        if !reads_steps {
            return Ok(ClaimScope(scope));
        }
        let location = root(Origin::Expression);
        scope
            .with_step_identity_types(&package_name, exec.bounds(), exec.storage())
            .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)])?
            .map(ClaimScope)
            .ok_or_else(|| {
                vec![SemanticCheckRefusal {
                    location,
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "step-identity",
                            "canonical-declarations-form-a-closed-environment",
                        ),
                    )))),
                }]
            })
    })
}

/// FR-326: each `temporal` clause, checked through the `TemporalTrace`
/// family's contract under the unit's one temporal profile, then FR-337: its
/// `holds` conditions and `on each` guard typed over its `over` parameter,
/// now that every function signature is known.
fn check_temporal(
    typing: &mut Typing<'_, '_>,
    checked_protocols: &[protocol_clause::ProtocolDraft],
    time_units: &time_units::TimeUnits,
) -> Result<Vec<CheckedTemporal>, Halt> {
    let unit = typing.unit;
    let environment = typing.environment;
    let run = typing.run;
    let cancel = &run.cancel;
    let scope = &environment.scope.0;
    let budget = &mut *typing.budget;
    let refusals = &mut typing.refusals;
    let step_targets =
        step_read::StepReadTargets::of(&environment.package_name, checked_protocols, |name| {
            scope.protocol_named(name)
        });
    let temporal_declarations = temporal_clause::TemporalDeclarations {
        scope,
        selections: &unit.temporal_selections,
        source: &environment.source,
        package_name: &environment.package_name,
        embedding: environment.embedding.as_deref(),
        position_limit: run.limits.nodes(),
        models: &environment.models,
        protocols: checked_protocols,
        timed: temporal_clause::TimedContext {
            units: time_units,
            time_sources: &unit.time_sources,
            rational_bits: run.limits.rational_bits(),
            clock_units: &unit.clock_units,
        },
    };
    let mut checked_temporal = Vec::with_capacity(unit.temporal_clauses.len());
    for (index, clause) in unit.temporal_clauses.iter().enumerate() {
        let mut contract_cx = crate::family::CheckContext::new(
            &temporal_declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        )
        .with_source_owner(unit.source_owners.get(&clause.form.name.name).cloned());
        let outcome = temporal_clause::TemporalTraceFamily::check(clause, &mut contract_cx);
        // FR-337: the activation precedes the body in source, so a defect
        // of an `on each` guard refuses ahead of a refusal of the body.
        let body_refused = match &outcome {
            Err(StageFailure::Refused(refusal)) => {
                temporal_clause::refuses_after_activation(&clause.form, refusal)
            }
            Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                temporal_clause::refuses_after_activation(&clause.form, refusal)
            }
            Ok(_) | Err(_) => false,
        };
        if body_refused {
            let location = lowering::temporal_location(index, lowering::TemporalSite::Claim);
            let condition_declarations = state_clause::ClauseDeclarations {
                unit: unit.source_owners.get(&clause.form.name.name),
                scope,
                signatures: &environment.signatures,
                dispatch_tables: &environment.dispatch_tables,
                models: &environment.models,
                checking_limits: run.limits,
                location: &location,
                nodes_used: budget.nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut condition_cx = crate::family::CheckContext::new(
                &condition_declarations,
                budget.contract_limits,
                &mut budget.contract_exec,
                &mut budget.contract_diagnostics,
                &mut budget.contract_scopes,
            );
            let guard = temporal_clause::condition::guard_refusal(
                index,
                &clause.form,
                &condition_declarations,
                &step_targets,
                &mut condition_cx.reborrow(scope),
            );
            if !guard.is_empty() {
                refusals.extend(guard);
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
                continue;
            }
        }
        match outcome {
            Ok(staged) => {
                let checked = staged.into_value();
                if let Some(query) = scope.authoring.as_ref().filter(|query| {
                    unit.source_owners
                        .get(&clause.form.name.name)
                        .is_none_or(|owner| owner == query.source().reference())
                }) {
                    let profile = checked.0.profile();
                    if let Some(provider) = unit.temporal_selections.iter().find(|selection| {
                        selection.alias == clause.form.profile.alias
                            && selection.profile == Some(profile)
                    }) {
                        query.direct_context(clause.span, profile.identity(), &provider.identity);
                    }
                }
                let location = lowering::temporal_location(index, lowering::TemporalSite::Claim);
                let condition_declarations = state_clause::ClauseDeclarations {
                    unit: unit.source_owners.get(&clause.form.name.name),
                    scope,
                    signatures: &environment.signatures,
                    dispatch_tables: &environment.dispatch_tables,
                    models: &environment.models,
                    checking_limits: run.limits,
                    location: &location,
                    nodes_used: budget.nodes_used,
                    cancel: Some(cancel),
                    staged: None,
                    preconditions: &[],
                };
                let mut condition_cx = crate::family::CheckContext::new(
                    &condition_declarations,
                    budget.contract_limits,
                    &mut budget.contract_exec,
                    &mut budget.contract_diagnostics,
                    &mut budget.contract_scopes,
                );
                match temporal_clause::condition::check_conditions(
                    index,
                    &clause.form,
                    &checked.0,
                    &condition_declarations,
                    &step_targets,
                    &mut condition_cx.reborrow(scope),
                ) {
                    Ok((conditions, used)) => {
                        budget.nodes_used = used;
                        checked_temporal.push((index, checked, conditions));
                    }
                    Err(failed) => {
                        refusals.extend(failed);
                        if cancel.tripped().is_some() {
                            return Err(Halt);
                        }
                    }
                }
            }
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
            Err(StageFailure::Cancelled(_)) => return Err(Halt),
            Err(StageFailure::Stopped(stop)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::Stopped(stop)),
                });
                return Err(Halt);
            }
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(Halt);
            }
            Err(StageFailure::Refused(refusal)) => refusals.push(refusal),
            Err(StageFailure::RefusedWithPayload(refusal, _)) => refusals.push(*refusal),
        }
    }
    Ok(checked_temporal)
}

/// What the probabilistic, extension and task set declarations checked to.
struct Declared {
    probabilistic_model: probabilistic::ProbabilisticModelDraft,
    probabilistic_formed_units: UnitTable,
    extension_forms: Vec<Option<extension::CheckedExtensionForm>>,
    task_sets: ReleasedTaskSets,
}

/// FR-185: the `random`, `reward` and `workload` declarations, resolved,
/// typed and recorded; FR-186: the `probabilistic` claims; FR-354: the
/// declaration forms of the selected extensions; FSL FR-249: the `release`
/// and `mode` switch declarations.
fn check_declared(
    typing: &mut Typing<'_, '_>,
    task_sets: AdmittedTaskSets,
    precondition_reads: &[probabilistic::PreconditionRead],
    time_units: &time_units::TimeUnits,
) -> Declared {
    let unit = typing.unit;
    let environment = typing.environment;
    let run = typing.run;
    let cancel = &run.cancel;
    let scope = &environment.scope.0;
    let budget = &mut *typing.budget;
    let refusals = &mut typing.refusals;
    let AdmittedTaskSets {
        drafts: mut task_sets,
        admitted,
    } = task_sets;
    // FR-185: the `random`, `reward` and `workload` declarations,
    // resolved, typed and recorded; FR-186: a `probabilistic` claim,
    // resolved, typed and recorded with its obligation identity.
    let task_set_owners: Vec<_> = (0..unit.task_set_forms.len())
        .map(|index| unit.source_owners.get(&task_set_owner(index)).cloned())
        .collect();
    let declaration_owners: Vec<_> = (0..unit.probabilistic.len())
        .map(|index| {
            unit.source_owners
                .get(&format!("probabilistic {index}"))
                .cloned()
        })
        .collect();
    let probabilistic_input = probabilistic::ProbabilisticInput {
        scope,
        signatures: &environment.signatures,
        dispatch_tables: &environment.dispatch_tables,
        models: &environment.models,
        clock_reading: &unit.clock_reading,
        model_objects: &environment.model_tables.model_objects,
        object_types: &environment.model_tables.object_types,
        time_sources: &unit.time_sources,
        time_units,
        preconditions: precondition_reads,
        profiles: &unit.profile_selections,
        limits: run.limits,
        declaration_owners: &declaration_owners,
        task_set_owners: &task_set_owners,
        cancel,
    };
    let mut probabilistic_cx = crate::family::CheckContext::new(
        scope,
        budget.contract_limits,
        &mut budget.contract_exec,
        &mut budget.contract_diagnostics,
        &mut budget.contract_scopes,
    );
    let checked_probabilistic = probabilistic::check(
        &unit.probabilistic,
        &probabilistic_input,
        &mut probabilistic_cx,
        &mut budget.nodes_used,
    );
    refusals.extend(checked_probabilistic.refusals);
    let probabilistic_formed_units = checked_probabilistic.formed_units;
    let probabilistic_model = checked_probabilistic.model;
    // FR-354: each declaration form of a selected extension, checked
    // against the typed-node schema entry of its production.
    let parser_context = fsl_forms::cst::ParserContext::new();
    let extension_input = extension::ExtensionInput {
        parser: &parser_context,
        scope,
        signatures: &environment.signatures,
        held: &unit.held_extensions,
        limits: run.limits,
        cancel,
    };
    let checked_extensions = extension::check_forms(
        &unit.extension_forms,
        &extension_input,
        &mut probabilistic_cx,
        &mut budget.nodes_used,
    );
    refusals.extend(checked_extensions.refusals);
    let checked_extension_forms = checked_extensions.forms;
    // FSL FR-249: the `release` and `mode` switch declarations, resolved
    // against the task sets and the operations of the admitted models.
    if admitted {
        let mut causes =
            task_set::check_releases(
            &unit.task_set_forms,
            &probabilistic_input,
            &mut task_sets,
            crate::check::exact_ops::Exact::new(
                budget.contract_exec.bounds(),
                budget.contract_exec.storage(),
            ),
        );
        if !causes
            .iter()
            .any(|(_, cause)| matches!(cause, crate::check::TemporalCause::Stopped(_)))
        {
            causes.extend(task_set::check_mode_switches(
                &unit.task_set_forms,
                &probabilistic_input,
                &mut task_sets,
                crate::check::exact_ops::Exact::new(
                    budget.contract_exec.bounds(),
                    budget.contract_exec.storage(),
                ),
            ));
        }
        // Each located in the unit that declares it (QSL-4663).
        refusals.extend(
            causes
                .into_iter()
                .map(|(index, cause)| SemanticCheckRefusal {
                    location: root(Origin::TypeDeclaration {
                        name: task_set_owner(index),
                    }),
                    cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
                }),
        );
    }
    Declared {
        probabilistic_model,
        probabilistic_formed_units,
        extension_forms: checked_extension_forms,
        task_sets: ReleasedTaskSets(task_sets),
    }
}

/// FR-940 "Claim names": a claim name names one declaration of any kind, so
/// the later of two declarations that share a name, one of them a
/// state-graph claim, is refused at its name, naming both; the later is the
/// one that follows in source order. Returns the positions of the refused
/// state-graph claims.
fn claim_name_collisions(
    typing: &mut Typing<'_, '_>,
    state_clause_names: &[(String, fsl_foundation::Span)],
) -> BTreeSet<usize> {
    let unit = typing.unit;
    let refusals = &mut typing.refusals;
    let mut named: Vec<(&str, fsl_foundation::Span, Option<usize>)> = Vec::new();
    named.extend(unit.temporal_clauses.iter().map(|temporal| {
        (
            temporal.form.name.name.as_str(),
            temporal.form.name.span,
            None,
        )
    }));
    named.extend(
        state_clause_names
            .iter()
            .map(|(name, span)| (name.as_str(), *span, None)),
    );
    named.extend(
        unit.probabilistic
            .iter()
            .filter_map(|declaration| match declaration {
                ProbabilisticDeclaration::Claim(claim) => {
                    Some((claim.name.name.as_str(), claim.name.span, None))
                }
                _ => None,
            }),
    );
    named.extend(
        unit.state_graph_claims
            .iter()
            .enumerate()
            .map(|(position, claim)| {
                (
                    claim.form.name.name.as_str(),
                    claim.form.name.span,
                    Some(position),
                )
            }),
    );
    named.sort_by_key(|(_, span, _)| span.start);
    let mut collided = BTreeSet::new();
    for (index, (name, span, graph)) in named.iter().enumerate() {
        let earlier = named[..index].iter().find(|(earlier, _, earlier_graph)| {
            earlier == name && (graph.is_some() || earlier_graph.is_some())
        });
        if let Some((_, earlier_span, _)) = earlier {
            refusals.push(SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::StateGraph(Edge::new(
                    StateGraphCause::AmbiguousName {
                        name: (*name).to_owned(),
                        earlier: *earlier_span,
                        span: *span,
                    },
                ))),
            });
            if let Some(position) = graph {
                collided.insert(*position);
            }
        }
    }
    collided
}

/// Check each state-graph claim whose name `collided` does not hold.
fn check_state_graph(
    typing: &mut Typing<'_, '_>,
    collided: &BTreeSet<usize>,
) -> Result<Vec<state_graph_claim::StateGraphClaimDraft>, Halt> {
    let unit = typing.unit;
    let environment = typing.environment;
    let run = typing.run;
    let cancel = &run.cancel;
    let scope = &environment.scope.0;
    let budget = &mut *typing.budget;
    let refusals = &mut typing.refusals;
    // FR-165: each state-graph claim, checked through the `StateGraph`
    // family's contract once every function signature is known, against
    // the same package-wide node total and contract meter.
    let mut checked_state_graph_claims = Vec::with_capacity(unit.state_graph_claims.len());
    for (position, claim) in unit.state_graph_claims.iter().enumerate() {
        let location = root(Origin::Expression);
        if collided.contains(&position) {
            continue;
        }
        let declarations = state_clause::ClauseDeclarations {
            unit: unit.source_owners.get(&claim.form.name.name),
            scope,
            signatures: &environment.signatures,
            dispatch_tables: &environment.dispatch_tables,
            models: &environment.models,
            checking_limits: run.limits,
            location: &location,
            nodes_used: budget.nodes_used,
            cancel: Some(cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        )
        .with_source_owner(unit.source_owners.get(&claim.form.name.name).cloned());
        match state_graph_claim::StateGraphFamily::check(claim, &mut contract_cx) {
            Ok(staged) => {
                let checked = staged.into_value();
                budget.nodes_used = checked.nodes_used;
                checked_state_graph_claims.push(checked);
            }
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location,
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
            Err(StageFailure::Cancelled(_)) => return Err(Halt),
            Err(StageFailure::Stopped(stop)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::Stopped(stop)),
                });
                return Err(Halt);
            }
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(Halt);
            }
            Err(StageFailure::Refused(refusal)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted {
                    return Err(Halt);
                }
            }
            Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(*refusal);
                if exhausted {
                    return Err(Halt);
                }
            }
        }
    }
    Ok(checked_state_graph_claims)
}

/// What the hybrid declarations, claims and synthesis forms checked to.
struct Hybrids {
    models: Vec<hybrid::CheckedHybridModel>,
    claims: Vec<hybrid::CheckedHybridClaim>,
    syntheses: Vec<hybrid_synthesis::CheckedHybridSynthesis>,
}

/// Check the hybrid declarations, the claims over them and the synthesis
/// forms.
fn check_hybrids(
    typing: &mut Typing<'_, '_>,
    hybrid_bodies: &[fsl_forms::Expression],
    time_units: &time_units::TimeUnits,
) -> Result<Hybrids, Stop> {
    let unit = typing.unit;
    let environment = typing.environment;
    let run = typing.run;
    let scope = &environment.scope.0;
    let budget = &mut *typing.budget;
    let refusals = &mut typing.refusals;
    // FR-447: each `hybrid` declaration and each claim over one, checked
    // against the same package-wide node total.
    let hybrid_callees = hybrid::Callees {
        signatures: &environment.signatures,
        bodies: hybrid_bodies,
    };
    let checked_hybrid = hybrid::check_models(
        &unit.hybrids,
        &hybrid_callees,
        run.limits.nodes(),
        &mut budget.nodes_used,
        crate::check::exact_ops::Exact::new(
            budget.contract_exec.bounds(),
            budget.contract_exec.storage(),
        ),
    );
    let checked_hybrid_claims = hybrid::check_claims(
        &unit.hybrid_claims,
        &hybrid::ClaimInputs {
            models: &checked_hybrid.models,
            index: &checked_hybrid.index,
            scope,
            units: time_units,
            rational_bits: run.limits.rational_bits(),
            callees: &hybrid_callees,
            node_limit: run.limits.nodes(),
            bounds: budget.contract_exec.bounds(),
            storage: budget.contract_exec.storage(),
        },
        &mut budget.nodes_used,
    );
    let hybrid_exhausted = checked_hybrid
        .refusals
        .iter()
        .chain(&checked_hybrid_claims.refusals)
        .any(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                CheckCause::ResourceExhausted(_) | CheckCause::Stopped(_)
            )
        });
    refusals.extend(checked_hybrid.refusals);
    refusals.extend(checked_hybrid_claims.refusals);
    if hybrid_exhausted {
        return Err(Halt.into());
    }
    let checked_hybrid_syntheses = hybrid_synthesis::check_forms(
        &unit.synthesis_forms,
        &hybrid_synthesis::SynthesisInputs {
            declarations: &unit.hybrids,
            models: &checked_hybrid.models,
            index: &checked_hybrid.index,
            scope,
            source_owners: &unit.source_owners,
            node_limit: run.limits.nodes(),
            exact: crate::check::exact_ops::Exact::new(
                budget.contract_exec.bounds(),
                budget.contract_exec.storage(),
            ),
        },
        &mut budget.nodes_used,
    )
    .map_err(Stop::Refused)?;
    let checked_hybrid_models = checked_hybrid.models;
    let checked_hybrid_claim_list = checked_hybrid_claims.claims;
    Ok(Hybrids {
        models: checked_hybrid_models,
        claims: checked_hybrid_claim_list,
        syntheses: checked_hybrid_syntheses,
    })
}

/// What the `hyper` clauses and relations checked to.
struct Hypers {
    behaviours: Vec<hyper_clause::HyperClauseDraft>,
    finite: Vec<hyper_clause::CheckedFiniteHyperClause>,
    relations: Vec<hyper_clause::RelationDraft>,
}

/// Check each `hyper` clause and `relation`.
fn check_hyper(
    typing: &mut Typing<'_, '_>,
    checked_protocols: &[protocol_clause::ProtocolDraft],
    time_units: &time_units::TimeUnits,
) -> Result<Hypers, Halt> {
    let unit = typing.unit;
    let environment = typing.environment;
    let run = typing.run;
    let cancel = &run.cancel;
    let scope = &environment.scope.0;
    let budget = &mut *typing.budget;
    let refusals = &mut typing.refusals;
    // FR-172: each `hyper` clause and `relation`, checked through the
    // `TemporalTrace` family under the unit's one temporal profile. A
    // clause that checks is refused as not emitted, as a `temporal`
    // clause is.
    let hyper_declarations = hyper_clause::HyperDeclarations {
        temporal: temporal_clause::TemporalDeclarations {
            scope,
            selections: &unit.temporal_selections,
            source: &environment.source,
            package_name: &environment.package_name,
            embedding: environment.embedding.as_deref(),
            position_limit: run.limits.nodes(),
            models: &environment.models,
            protocols: checked_protocols,
            timed: temporal_clause::TimedContext {
                units: time_units,
                time_sources: &unit.time_sources,
                rational_bits: run.limits.rational_bits(),
                clock_units: &unit.clock_units,
            },
        },
        models: &environment.models,
        signatures: &environment.signatures,
        dispatch_tables: &environment.dispatch_tables,
        checking_limits: run.limits,
        cancel: Some(cancel),
        nodes_used: std::cell::Cell::new(budget.nodes_used),
        behaviours_checked: std::cell::Cell::new(0),
        clause_source: std::cell::RefCell::new(None),
    };
    let mut checked_hyper: Vec<hyper_clause::HyperClauseDraft> = Vec::new();
    let mut checked_finite_hyper: Vec<hyper_clause::CheckedFiniteHyperClause> = Vec::new();
    let mut checked_relations: Vec<hyper_clause::RelationDraft> = Vec::new();
    for clause in &unit.hyper_clauses {
        let mut contract_cx = crate::family::CheckContext::new(
            &hyper_declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        )
        .with_source_owner(unit.source_owners.get(clause.name()).cloned());
        match hyper_clause::HyperTraceFamily::check(clause, &mut contract_cx) {
            Ok(staged) => match staged.into_value() {
                // FR-488: a clause over `behaviours` is emitted unless
                // it is one of the constructs S4 refuses.
                hyper_clause::HyperChecked::Behaviours(checked) => {
                    match hyper_clause::emission::unemitted(&checked, &environment.models, scope) {
                        Some(refusal) => refusals.push(refusal),
                        None => checked_hyper.push(*checked),
                    }
                }
                hyper_clause::HyperChecked::Finite(checked) => {
                    checked_finite_hyper.push(*checked);
                }
                hyper_clause::HyperChecked::Relation(relation) => {
                    checked_relations.push(*relation);
                }
            },
            Err(StageFailure::Limit(limit)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
            Err(StageFailure::LimitWithPayload(limit, _)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(limit_cause(&limit)),
                });
                if cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
            Err(StageFailure::Cancelled(_)) => return Err(Halt),
            Err(StageFailure::Stopped(stop)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::Stopped(stop)),
                });
                return Err(Halt);
            }
            Err(StageFailure::Fault(fault)) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
                return Err(Halt);
            }
            Err(StageFailure::Refused(refusal)) => refusals.push(refusal),
            Err(StageFailure::RefusedWithPayload(refusal, _)) => refusals.push(*refusal),
        }
    }
    // The nodes the hyper conditions checked count against the package's
    // ceiling beside every other declaration's.
    budget.nodes_used = hyper_declarations.nodes_used.get();
    Ok(Hypers {
        behaviours: checked_hyper,
        finite: checked_finite_hyper,
        relations: checked_relations,
    })
}
