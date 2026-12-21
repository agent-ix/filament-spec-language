// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Clauses stage of the checking pass: the state clauses, operation
//! clauses, type invariants, terminal declarations and timed models, each
//! typed against the environment and the checked functions.

use super::super::*;
use super::environment::{ClauseInputs, Declarations, Environment, Remaining, Spans};
use super::functions::Functions;
use super::{Budget, CheckRun};
use crate::check::check::StagedReads;
use crate::check::timed_model::{TimedDrafts, TimedModelDraft};
use filament_checked::model::operation_clause::CheckedOperationClause;
use fsl_foundation::Span;
use ix_trace_rs::implements;

/// What the clauses typed to.
pub(in crate::check) struct Clauses {
    /// Each state clause that typed, in declaration order.
    pub(in crate::check) typed_clauses: Vec<state_clause::TypedStateClause>,
    /// Every declared state clause, typed or refused.
    pub(in crate::check) state_clause_forms: Vec<StateClauseDeclaration>,
    /// The name and name span of every declared state clause.
    pub(in crate::check) state_clause_names: Vec<(String, Span)>,
    pub(in crate::check) operation_clauses: Vec<CheckedOperationClause>,
    /// The FSL facts of each kept operation clause.
    pub(in crate::check) operation_clause_facts: OperationFacts,
    pub(in crate::check) type_invariants: Vec<type_invariant::TypeInvariantDraft>,
    /// By type invariant, in the order of `type_invariants`, its `carried`.
    pub(in crate::check) type_invariant_carried: Vec<bool>,
    /// By model alias and package, in that order.
    pub(in crate::check) terminals: Vec<terminal::TerminalDraft>,
    /// The operation parameter reads of the checked preconditions.
    pub(in crate::check) precondition_reads: Vec<probabilistic::PreconditionRead>,
    pub(in crate::check) timed_models: Vec<TimedModelDraft>,
}

type OperationFacts =
    BTreeMap<source_facts::OperationClauseKey, source_facts::OperationClauseFacts>;

/// A step reached a refusal that ends the check.
struct Halt;

/// What every step of the stage types against and adds to.
struct Typing<'a, 'r> {
    environment: &'a Environment,
    /// The staged model type admission the clauses read through their
    /// immediate parents.
    staged: Option<&'a dyn StagedReads>,
    run: &'a CheckRun<'r>,
    budget: &'a mut Budget,
    /// The stage's refusals, in the order they are reported.
    refusals: Vec<SemanticCheckRefusal>,
}

/// What the state clauses typed to.
struct StateClauses {
    typed: Vec<state_clause::TypedStateClause>,
    forms: Vec<StateClauseDeclaration>,
    names: Vec<(String, Span)>,
}

/// Type every clause of `inputs`, drawing on `budget` and adding the sites of
/// what it types to `spans`.
///
/// On success the refusals are those of the clauses that did not type; the
/// check goes on with them.
///
/// # Errors
///
/// Every refusal found up to the first one that ends the check: a reached
/// limit, a cancellation, a fault or a model alias with no admitted model.
#[allow(clippy::too_many_arguments)]
pub(in crate::check) fn check(
    inputs: ClauseInputs,
    remaining: &Remaining,
    environment: &Environment,
    staged: Option<&dyn StagedReads>,
    functions: &Functions,
    spans: &mut Spans,
    budget: &mut Budget,
    run: &CheckRun<'_>,
) -> Result<(Clauses, Vec<SemanticCheckRefusal>), Vec<SemanticCheckRefusal>> {
    let mut typing = Typing {
        environment,
        staged,
        run,
        budget,
        refusals: Vec::new(),
    };
    match type_clauses(
        &mut typing,
        inputs,
        &remaining.declarations,
        functions,
        spans,
    ) {
        Ok(clauses) => Ok((clauses, typing.refusals)),
        Err(Halt) => Err(typing.refusals),
    }
}

/// The steps of [`check`], in the order their refusals are reported.
fn type_clauses(
    typing: &mut Typing<'_, '_>,
    inputs: ClauseInputs,
    unit: &Declarations,
    functions: &Functions,
    spans: &mut Spans,
) -> Result<Clauses, Halt> {
    let ClauseInputs {
        state_clauses,
        operation_clauses,
        type_invariants,
        timed_drafts,
    } = inputs;
    // FR-185: every read of an operation parameter by a checked
    // precondition, so a read of a random parameter refuses.
    let mut precondition_reads = Vec::new();
    let state = type_state_clauses(typing, state_clauses, unit, &mut precondition_reads)?;
    let (operation_clauses, operation_clause_facts) =
        type_operation_clauses(typing, &operation_clauses, &mut precondition_reads)?;
    let (type_invariants, type_invariant_carried) =
        type_type_invariants(typing, &type_invariants, functions, spans)?;
    let mut terminals = type_terminals(typing, unit, spans)?;
    add_undeclared_terminals(typing, unit, &mut terminals)?;
    let timed_models = type_timed_models(typing, timed_drafts, &state.forms, spans)?;
    Ok(Clauses {
        typed_clauses: state.typed,
        state_clause_forms: state.forms,
        state_clause_names: state.names,
        operation_clauses,
        operation_clause_facts,
        type_invariants,
        type_invariant_carried,
        terminals,
        precondition_reads,
        timed_models,
    })
}

fn type_state_clauses(
    typing: &mut Typing<'_, '_>,
    forms: Vec<StateClauseDeclaration>,
    unit: &Declarations,
    precondition_reads: &mut Vec<probabilistic::PreconditionRead>,
) -> Result<StateClauses, Halt> {
    let Typing {
        environment,
        staged,
        run,
        budget,
        refusals,
    } = typing;
    // FR-104: each state clause, checked through the `ProtocolClause`
    // family's own contract once every function signature is known (a
    // clause body may call a function), against the same package-wide
    // node total and contract meter.
    let state_clause_names: Vec<(String, fsl_foundation::Span)> = forms
        .iter()
        .map(|clause| (clause.name.clone(), clause.name_span))
        .collect();
    let state_clause_forms = forms;
    let mut typed_clauses: Vec<(usize, state_clause::TypedStateClause)> =
        Vec::with_capacity(state_clause_forms.len());
    let clause_order: Vec<usize> = (0..state_clause_forms.len())
        .filter(|index| {
            state_clause_forms[*index].kind
                == filament_semantic_value::temporal::StateClauseKind::Precondition
        })
        .chain((0..state_clause_forms.len()).filter(|index| {
            state_clause_forms[*index].kind
                != filament_semantic_value::temporal::StateClauseKind::Precondition
        }))
        .collect();
    let mut clause_refusals: Vec<(usize, std::ops::Range<usize>)> = Vec::new();
    let loop_start = refusals.len();
    let mut stopped_at: Option<usize> = None;
    let redefinition_family = environment
        .model_inputs
        .as_ref()
        .map_or_else(BTreeSet::new, |(selected, _, _)| {
            redefinition_family_keys(selected)
        });
    let mut operation_precondition_facts: BTreeMap<
        (
            filament_exact::EffectiveId,
            filament_checked::key::DeclarationKey,
        ),
        Vec<facts::CheckedFacts>,
    > = BTreeMap::new();
    for index in clause_order {
        if stopped_at.is_some_and(|stopped| index > stopped) {
            continue;
        }
        if stopped_at.is_some() && run.cancel.tripped().is_some() {
            continue;
        }
        let clause = &state_clause_forms[index];
        if let Some(query) = &environment.scope.authoring {
            query.context(
                clause.spans.declaration,
                &clause.selection,
                false,
                &unit.profile_selections,
            );
        }
        let refusals_before = refusals.len();
        'clause: {
            let location = clause_location(index, &clause.name);
            let preconditions = clause_preconditions(
                clause.kind,
                &clause.context,
                clause.operation_key.as_ref(),
                &redefinition_family,
                &operation_precondition_facts,
            );
            let declarations = state_clause::ClauseDeclarations {
                unit: unit.source_owners.get(&format!("state_clause:{index}")),
                scope: &environment.scope,
                signatures: &environment.signatures,
                dispatch_tables: &environment.dispatch_tables,
                models: &environment.models,
                checking_limits: run.limits,
                location: &location,
                nodes_used: budget.nodes_used,
                cancel: Some(&run.cancel),
                staged: *staged,
                preconditions,
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                budget.contract_limits,
                &mut budget.contract_exec,
                &mut budget.contract_diagnostics,
                &mut budget.contract_scopes,
            );
            match state_clause::ProtocolClauseFamily::check(clause, &mut contract_cx) {
                Ok(staged) => {
                    let checked = staged.into_value();
                    budget.nodes_used = checked.nodes_used;
                    if let Some(refusal) = layer::typed_equalities(
                        &checked.body,
                        Some(&clause.selection),
                        environment.scope.types(),
                        Some(&clause.spans.body),
                        crate::check::exact_ops::Exact::new(
                            contract_cx.exec.bounds(),
                            contract_cx.exec.storage(),
                        ),
                    ) {
                        refusals.push(refusal);
                        break 'clause;
                    }
                    if let (
                        filament_semantic_value::temporal::StateClauseKind::Precondition,
                        Some(operation),
                    ) = (clause.kind, &clause.operation)
                    {
                        precondition_reads.extend(probabilistic::precondition_reads(
                            operation,
                            &checked.parameters,
                            checked.body.root(),
                            &probabilistic::PreconditionSite::Clause(clause.name.clone()),
                        ));
                    }
                    if let (
                        filament_semantic_value::temporal::StateClauseKind::Precondition,
                        Some(operation_key),
                    ) = (clause.kind, &clause.operation_key)
                    {
                        operation_precondition_facts
                            .entry((clause.context.clone(), operation_key.clone()))
                            .or_default()
                            .push(checked.facts.clone());
                    }
                    typed_clauses.push((index, checked));
                }
                Err(StageFailure::Limit(limit)) => {
                    refusals.push(SemanticCheckRefusal {
                        location,
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if run.cancel.tripped().is_some() {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
                Err(StageFailure::LimitWithPayload(limit, _)) => {
                    refusals.push(SemanticCheckRefusal {
                        location,
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if run.cancel.tripped().is_some() {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
                Err(StageFailure::Cancelled(_)) => {
                    stopped_at.get_or_insert(index);
                }
                Err(StageFailure::Stopped(stop)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::Stopped(stop)),
                    });
                    stopped_at = stopped_at_or(stopped_at, index);
                }
                Err(StageFailure::Fault(fault)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            fault,
                        )))),
                    });
                    stopped_at = stopped_at_or(stopped_at, index);
                }
                Err(StageFailure::Refused(refusal)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(refusal);
                    if exhausted {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
                Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(*refusal);
                    if exhausted {
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                }
            }
        }
        clause_refusals.push((
            index,
            refusals_before - loop_start..refusals.len() - loop_start,
        ));
    }
    typed_clauses.sort_by_key(|(index, _)| *index);
    let typed_clauses: Vec<state_clause::TypedStateClause> =
        typed_clauses.into_iter().map(|(_, typed)| typed).collect();
    let clause_stage = refusals.split_off(loop_start);
    refusals.extend(refusals_in_source_order(
        clause_stage,
        clause_refusals,
        stopped_at,
    ));
    if stopped_at.is_some() {
        return Err(Halt);
    }
    Ok(StateClauses {
        typed: typed_clauses,
        forms: state_clause_forms,
        names: state_clause_names,
    })
}

#[implements("FR-103-AC-7", "FR-103-AC-8", "FR-105-AC-21")]
fn type_operation_clauses(
    typing: &mut Typing<'_, '_>,
    forms: &[OperationClauseDeclaration],
    precondition_reads: &mut Vec<probabilistic::PreconditionRead>,
) -> Result<(Vec<CheckedOperationClause>, OperationFacts), Halt> {
    let Typing {
        environment,
        staged: _,
        run,
        budget,
        refusals,
    } = typing;
    // FR-103: each kept operation `requires`/`ensures`, checked as a
    // Boolean under the clause kind its position gives. A kept clause
    // retains its checked body and source facts without creating a unit
    // clause, claim name or requirement record.
    let mut operation_clauses = Vec::with_capacity(forms.len());
    let mut operation_clause_facts = OperationFacts::new();
    for clause in forms {
        let location = clause.location();
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &environment.scope,
            signatures: &environment.signatures,
            dispatch_tables: &environment.dispatch_tables,
            models: &environment.models,
            checking_limits: run.limits,
            location: &location,
            nodes_used: budget.nodes_used,
            cancel: Some(&run.cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        );
        match state_clause::check_operation_clause(clause, &declarations, &mut contract_cx) {
            Ok(checked) => {
                budget.nodes_used = checked.nodes_used;
                if clause.clause.kind
                    == filament_semantic_value::location::OperationClauseKind::Requires
                {
                    precondition_reads.extend(probabilistic::precondition_reads(
                        &clause.operation,
                        &checked.parameters,
                        checked.body.root(),
                        &probabilistic::PreconditionSite::Requires(clause.clause.position),
                    ));
                }
                let exact = crate::check::exact_ops::Exact::new(
                    budget.contract_exec.bounds(),
                    budget.contract_exec.storage(),
                );
                match operation_clause::checked_operation_clause(
                    clause,
                    checked,
                    &mut operation_clause_facts,
                    exact,
                ) {
                    Ok(clause) => operation_clauses.push(clause),
                    Err(refusal) => {
                        let stopped =
                            matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                        refusals.push(refusal);
                        if stopped || run.cancel.tripped().is_some() {
                            return Err(Halt);
                        }
                    }
                }
            }
            Err(refusal) => {
                let exhausted = matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted || run.cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    Ok((operation_clauses, operation_clause_facts))
}

/// The checked type invariants, and the `carried` of each.
type TypeInvariants = (Vec<type_invariant::TypeInvariantDraft>, Vec<bool>);

#[implements("FR-366-AC-14")]
fn type_type_invariants(
    typing: &mut Typing<'_, '_>,
    forms: &[TypeInvariantDeclaration],
    functions: &Functions,
    spans: &mut Spans,
) -> Result<TypeInvariants, Halt> {
    let Typing {
        environment,
        staged: _,
        run,
        budget,
        refusals,
    } = typing;
    // FR-366: each type-level invariant, checked as a Boolean invariant
    // whose `self` is a value of its owner. A checked invariant adds no
    // declaration, claim or requirement record; its body is kept for
    // evaluation per value.
    let mut type_invariants = Vec::with_capacity(forms.len());
    let mut type_invariant_carried = Vec::with_capacity(forms.len());
    let function_bodies: Vec<&filament_checked::CheckedBody> = functions
        .drafts
        .iter()
        .map(|(_, body, _)| &body.body)
        .collect();
    for invariant in forms {
        spans.type_spans.insert(
            lowering::type_invariant_site(&invariant.invariant.clause),
            invariant.span,
        );
        spans.type_spans.insert(
            lowering::type_invariant_expression_site(&invariant.invariant.clause),
            invariant.span,
        );
        let location = lowering::type_invariant_expression_location(&invariant.invariant.clause);
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &environment.scope,
            signatures: &environment.signatures,
            dispatch_tables: &environment.dispatch_tables,
            models: &environment.models,
            checking_limits: run.limits,
            location: &location,
            nodes_used: budget.nodes_used,
            cancel: Some(&run.cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        );
        match state_clause::check_type_invariant(
            invariant,
            &declarations,
            &function_bodies,
            &mut contract_cx,
        ) {
            Ok((checked, used)) => {
                budget.nodes_used = used;
                if !invariant.is_guard {
                    type_invariants.push(checked);
                    type_invariant_carried.push(invariant.carried);
                }
            }
            Err(refusal) => {
                let exhausted = matches!(
                    refusal.type_invariant_cause(),
                    Some(CheckCause::ResourceExhausted(_))
                );
                refusals.push(refusal);
                if exhausted || run.cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    Ok((type_invariants, type_invariant_carried))
}

fn type_terminals(
    typing: &mut Typing<'_, '_>,
    unit: &Declarations,
    spans: &mut Spans,
) -> Result<Vec<terminal::TerminalDraft>, Halt> {
    let Typing {
        environment,
        staged: _,
        run,
        budget,
        refusals,
    } = typing;
    // FR-124: each `terminal` declaration, a `when` predicate checked as a
    // Boolean invariant (FR-104). A model with no declaration is checked
    // to `TerminalDeclaration::None`.
    let mut terminals = Vec::new();
    for (index, terminal) in unit.terminals.iter().enumerate() {
        // FR-411: the declaration and its predicate are located at
        // declaration sites, so the emitted node's occurrences resolve.
        spans.type_spans.insert(
            lowering::terminal_site(index, lowering::TerminalSite::Claim),
            terminal.span,
        );
        let location = lowering::terminal_location(index, lowering::TerminalSite::Predicate);
        if let terminal::TerminalClauseKind::When { predicate, .. } = &terminal.kind {
            spans.site_spans.insert(
                lowering::terminal_site(index, lowering::TerminalSite::Predicate),
                predicate.spans.clone(),
            );
        }
        // STD-492: `terminal any` names no object type to hang its model
        // node on when the model declares none, so S4 would have no node
        // to write. Refused here until FSpec settles the node.
        if matches!(terminal.kind, terminal::TerminalClauseKind::Any)
            && !environment.models.iter().any(|model| {
                model.alias() == Some(terminal.model.as_str())
                    && model.selection().identity == terminal.package
                    && model.terminal_object().is_some()
            })
        {
            refusals.push(SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::TerminalWithoutObjectType {
                    name: terminal.name.clone(),
                    span: terminal.span,
                }),
            });
            continue;
        }
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &environment.scope,
            signatures: &environment.signatures,
            dispatch_tables: &environment.dispatch_tables,
            models: &environment.models,
            checking_limits: run.limits,
            location: &location,
            nodes_used: budget.nodes_used,
            cancel: Some(&run.cancel),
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
        .with_source_owner(unit.source_owners.get(&terminal.name).cloned());
        match terminal::check_terminal(index, terminal, &declarations, &mut contract_cx) {
            Ok((declaration, slot_names, used)) => {
                budget.nodes_used = used;
                terminals.push(terminal::TerminalDraft {
                    model: terminal.model.clone(),
                    package: terminal.package.clone(),
                    name: Some(terminal.name.clone()),
                    declaration,
                    slot_names,
                    occurrence: None,
                });
            }
            Err(refusal) => {
                let exhausted =
                    matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted || run.cancel.tripped().is_some() {
                    return Err(Halt);
                }
            }
        }
    }
    Ok(terminals)
}

/// Add a record with no declaration for each admitted model package that
/// declares no terminal, then order the records by alias and package.
#[implements("FR-480-AC-22")]
fn add_undeclared_terminals(
    typing: &mut Typing<'_, '_>,
    unit: &Declarations,
    terminals: &mut Vec<terminal::TerminalDraft>,
) -> Result<(), Halt> {
    let Typing {
        environment,
        refusals,
        ..
    } = typing;
    // FR-480-AC-22: a record per package under an alias, since two units
    // may bind one alias to two packages.
    for (alias, kind) in &unit.alias_names {
        if *kind != AliasKind::Model {
            continue;
        }
        let mut packages: Vec<&String> = environment
            .models
            .iter()
            .filter(|model| model.alias() == Some(alias.as_str()))
            .map(|model| &model.selection().identity)
            .collect();
        packages.sort();
        packages.dedup();
        if packages.is_empty() && !terminals.iter().any(|terminal| terminal.model == *alias) {
            refusals.push(SemanticCheckRefusal {
                location: Location::root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::MissingAdmittedModel(alias.clone()),
                ))),
            });
            return Err(Halt);
        }
        for package in packages {
            if terminals
                .iter()
                .any(|terminal| terminal.model == *alias && terminal.package == *package)
            {
                continue;
            }
            terminals.push(terminal::TerminalDraft {
                model: alias.clone(),
                package: package.clone(),
                name: None,
                declaration: filament_checked::model::terminal::TerminalDeclaration::None,
                slot_names: Vec::new(),
                occurrence: None,
            });
        }
    }
    terminals
        .sort_by(|left, right| (&left.model, &left.package).cmp(&(&right.model, &right.package)));
    Ok(())
}

fn type_timed_models(
    typing: &mut Typing<'_, '_>,
    drafts: TimedDrafts,
    state_clauses: &[StateClauseDeclaration],
    source_spans: &mut Spans,
) -> Result<Vec<TimedModelDraft>, Halt> {
    let Typing {
        environment,
        staged: _,
        run,
        budget,
        refusals,
    } = typing;
    // FR-230: each timed model's guard parts, time invariants and
    // `urgent when` predicates, each typed as a Boolean over the state.
    let mut timed_models = {
        let location = Location::root(Origin::Expression);
        let declarations = state_clause::ClauseDeclarations {
            unit: None,
            scope: &environment.scope,
            signatures: &environment.signatures,
            dispatch_tables: &environment.dispatch_tables,
            models: &environment.models,
            checking_limits: run.limits,
            location: &location,
            nodes_used: budget.nodes_used,
            cancel: Some(&run.cancel),
            staged: None,
            preconditions: &[],
        };
        let mut contract_cx = crate::family::CheckContext::new(
            &declarations,
            budget.contract_limits,
            &mut budget.contract_exec,
            &mut budget.contract_diagnostics,
            &mut budget.contract_scopes,
        );
        let checking = timed_model::Checking {
            declarations: &declarations,
            state_clauses,
            complete_value: crate::value::layer::HeaderLayer::closure(&environment.header_layers)
                .contains(&crate::value::layer::HeaderLayer::ValueComplete),
            presence_places: &[],
        };
        match timed_model::check(drafts, &checking, &mut contract_cx) {
            Ok((checked, used)) => {
                budget.nodes_used = used;
                checked
            }
            Err(refusal) => {
                let exhausted =
                    matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_));
                refusals.push(refusal);
                if exhausted || run.cancel.tripped().is_some() {
                    return Err(Halt);
                }
                Vec::new()
            }
        }
    };
    // FR-230: each `urgent when` predicate S3 lowers is located at its own
    // site, so its nodes' occurrences resolve.
    for model in &mut timed_models {
        for (_, predicate) in model.urgency_predicates() {
            for (site, spans) in &predicate.sites {
                source_spans.site_spans.insert(site.clone(), spans.clone());
            }
        }
        // FR-230, FSpec FR-322 "Clause nodes": so is each guard part's
        // and time invariant's predicate.
        for (site, spans) in model.predicate_sites() {
            source_spans.site_spans.insert(site.clone(), spans.clone());
        }
    }
    Ok(timed_models)
}
