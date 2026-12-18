// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Contract clauses" and "Invariants": evaluating a state's
//! invariants and the conjunction of an application's `pre` or `post`
//! clauses through FR-107.

use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Incomplete, ObjectReference, Outcome, Value};
use filament_semantic_value::catalog::CatalogCode;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{AdmissionUsage, AdmittedObservations, SelfKind};

use ix_trace_rs::implements;

use super::walk::{exhausted, rows_of, stop, Row, Walk};
use super::{ClauseInfo, ClauseOutcome, ModelFinding, ModelSimState, ModelSystem, NativeCandidateError, BROKEN};
use crate::simulation::expansion::{ExpansionLimit, ExpansionStop};
use crate::value::{ClauseEvaluation, ClauseHost, ClauseSetOutcome, OperationClause};
use fsl_foundation::QualifiedName;

mod imported;
pub(super) use imported::requires;
#[cfg(feature = "test-support")]
pub mod operation_clause_probe;

/// How one clause evaluation decided.
pub enum ClauseEvaluationVerdict {
    /// The evaluated clause returned Boolean true.
    True,
    /// The evaluated clause returned Boolean false.
    False,
    /// The original non-Boolean, partial or incomplete outcome.
    Undecided(ClauseOutcome),
}

/// Read a clause evaluation's outcome as a verdict.
///
/// A `match` over [`FamilyOutcome`] would have to name its probe-only variant
/// (FR-063), so the two real arms are tested in turn.
#[implements("FR-090-AC-27")]
pub fn verdict(
    outcome: FamilyOutcome<Value>,
    location: Option<&filament_semantic_value::location::ExpressionLocation>,
) -> ClauseEvaluationVerdict {
    match outcome {
        FamilyOutcome::Evaluated(kernel) => match kernel {
            Outcome::Completed(Value::Boolean(true)) => ClauseEvaluationVerdict::True,
            Outcome::Completed(Value::Boolean(false)) => ClauseEvaluationVerdict::False,
            Outcome::Completed(_) => ClauseEvaluationVerdict::Undecided(ClauseOutcome::NotBoolean),
            Outcome::Undefined(undefined) => {
                ClauseEvaluationVerdict::Undecided(ClauseOutcome::KernelUndefined(undefined))
            }
            Outcome::Refused(refusal) => {
                ClauseEvaluationVerdict::Undecided(ClauseOutcome::KernelRefused(refusal))
            }
            Outcome::Incomplete(incomplete) => {
                ClauseEvaluationVerdict::Undecided(ClauseOutcome::Incomplete(incomplete))
            }
        },
        FamilyOutcome::FamilyEvaluated(family) => {
            ClauseEvaluationVerdict::Undecided(match family {
                FamilyResult::Refused(cause) => {
                    ClauseOutcome::family_refusal(cause.as_ref(), location)
                }
                FamilyResult::Undefined(cause) => {
                    ClauseOutcome::FamilyUndefined(cause.undefined_record().reason)
                }
                FamilyResult::Incomplete(cause) => ClauseOutcome::FamilyIncomplete(Box::new(
                    crate::semantic_incomplete::snapshot(cause),
                )),
            })
        }
        #[cfg(seam_probe)]
        FamilyOutcome::__SeamProbe => ClauseEvaluationVerdict::Undecided(ClauseOutcome::NotBoolean),
    }
}

/// The observations of an invariant over one object of the state.
#[implements("FR-226-AC-13")]
pub(super) fn invariant_observations(
    walk: &Walk<'_, '_>,
    clause: &ClauseInfo,
    row: usize,
) -> AdmittedObservations {
    AdmittedObservations {
        usage: AdmissionUsage::default(),
        clause: clause.identity.clone(),
        current: Some(walk.observation.as_ref().clone()),
        pre: None,
        post: None,
        self_object: walk.rows[row].reference.clone(),
        self_population: walk
            .observation
            .environment
            .population_node(&PopulationKey::from_declaration(&walk.rows[row].population))
            .cloned(),
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: Vec::new(),
        value_origins: Default::default(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    }
}

/// Every invariant of the package, in ascending name order, for each object
/// of the state whose most-specific type conforms to the clause's context, in
/// ascending reference-key order (FR-120 "Invariants").
pub(super) fn invariants(walk: &Walk<'_, '_>) -> Result<Vec<ModelFinding>, ExpansionStop> {
    evaluate_invariants(walk, false, None, None)
}

/// [`invariants`] with per-record physical scratch admission for FR-101.
pub(super) fn invariants_with_scratch(
    walk: &Walk<'_, '_>,
    scratch: &mut super::walk::SuccessorScratch,
) -> Result<Vec<ModelFinding>, ExpansionStop> {
    evaluate_invariants(walk, false, None, Some(scratch))
}

/// [`invariants`] for a state evaluated for its findings alone (FR-634
/// "Invariant findings"): a clause evaluation that breaks reports that
/// invariant undetermined for that object, with the broken evaluation's
/// cause, and the other clauses and objects are still evaluated.
pub(super) fn invariants_alone(walk: &Walk<'_, '_>) -> Result<Vec<ModelFinding>, ExpansionStop> {
    evaluate_invariants(walk, true, None, None)
}

/// [`invariants_alone`] for one selected invariant, so a named model-based
/// oracle does not evaluate unrelated clauses.
pub(super) fn invariant_alone(
    walk: &Walk<'_, '_>,
    name: &str,
) -> Result<Vec<ModelFinding>, ExpansionStop> {
    evaluate_invariants(walk, true, Some(name), None)
}

/// The rows of `walk` in ascending reference order.
fn reference_order(rows: &[Row]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..rows.len()).collect();
    order.sort_by(|left, right| rows[*left].reference.cmp(&rows[*right].reference));
    order
}

#[implements("FR-120-AC-5", "FR-120-AC-6")]
fn evaluate_invariants(
    walk: &Walk<'_, '_>,
    alone: bool,
    selected: Option<&str>,
    scratch: Option<&mut super::walk::SuccessorScratch>,
) -> Result<Vec<ModelFinding>, ExpansionStop> {
    if let Some(scratch) = scratch {
        scratch.with_reference_order(&walk.rows, |scratch, order| {
            evaluate_invariants_in_order(walk, alone, selected, order, Some(scratch))
        })
    } else {
        let order = reference_order(&walk.rows);
        evaluate_invariants_in_order(walk, alone, selected, &order, None)
    }
}

#[implements("FR-120-AC-5", "FR-120-AC-6")]
fn evaluate_invariants_in_order(
    walk: &Walk<'_, '_>,
    alone: bool,
    selected: Option<&str>,
    order: &[usize],
    mut scratch: Option<&mut super::walk::SuccessorScratch>,
) -> Result<Vec<ModelFinding>, ExpansionStop> {
    let mut findings = Vec::new();
    visit_invariants_in_order(walk, alone, selected, order, |clause, reference, reading| {
        match reading {
            ClauseEvaluationVerdict::True => {}
            ClauseEvaluationVerdict::False => {
                let finding = ModelFinding::InvariantViolated {
                    clause: clause.name.clone(),
                    self_object: reference.clone(),
                    anchor: walk.state.required_anchor()?.clone(),
                };
                if let Some(scratch) = scratch.as_deref_mut() {
                    scratch.push_finding(&mut findings, finding)?;
                } else {
                    findings.push(finding);
                }
            }
            ClauseEvaluationVerdict::Undecided(evaluation) => {
                let finding = ModelFinding::InvariantUndetermined {
                    clause: clause.name.clone(),
                    self_object: reference.clone(),
                    anchor: walk.state.required_anchor()?.clone(),
                    evaluation: std::sync::Arc::new(evaluation),
                };
                if let Some(scratch) = scratch.as_deref_mut() {
                    scratch.push_finding(&mut findings, finding)?;
                } else {
                    findings.push(finding);
                }
            }
        }
        Ok(())
    })?;
    visit_bound_findings(walk.system, walk.state, &walk.rows, order, |finding| {
        if let Some(scratch) = scratch.as_deref_mut() {
            scratch.push_finding(&mut findings, finding)
        } else {
            findings.push(finding);
            Ok(())
        }
    })?;
    Ok(findings)
}

/// Native verdicts for the private generated-state oracle; no observation
/// provenance is claimed by evaluating a predicate over a generated value.
#[implements("FR-752-AC-22")]
pub(super) fn invariant_values(
    walk: &Walk<'_, '_>,
    selected: Option<&str>,
) -> Result<Vec<(ObjectReference, ClauseEvaluationVerdict)>, ExpansionStop> {
    let mut values = Vec::new();
    visit_invariants(walk, true, selected, |_, reference, reading| {
        values.push((reference.clone(), reading));
        Ok(())
    })?;
    Ok(values)
}

#[implements("FR-120-AC-5", "FR-120-AC-6", "FR-752-AC-22")]
#[implements("FR-941-AC-16")]
fn visit_invariants(
    walk: &Walk<'_, '_>,
    alone: bool,
    selected: Option<&str>,
    visit: impl FnMut(
        &ClauseInfo,
        &ObjectReference,
        ClauseEvaluationVerdict,
    ) -> Result<(), ExpansionStop>,
) -> Result<(), ExpansionStop> {
    let order = reference_order(&walk.rows);
    visit_invariants_in_order(walk, alone, selected, &order, visit)
}

#[implements("FR-120-AC-5", "FR-120-AC-6", "FR-752-AC-22")]
#[implements("FR-941-AC-16")]
fn visit_invariants_in_order(
    walk: &Walk<'_, '_>,
    alone: bool,
    selected: Option<&str>,
    order: &[usize],
    mut visit: impl FnMut(
        &ClauseInfo,
        &ObjectReference,
        ClauseEvaluationVerdict,
    ) -> Result<(), ExpansionStop>,
) -> Result<(), ExpansionStop> {
    let system = walk.system;
    for clause in &system.clauses.invariants {
        if selected.is_some_and(|name| clause.name != name) {
            continue;
        }
        for row in order {
            let reference = &walk.rows[*row].reference;
            if !system
                .types
                .conforms(reference.object_type().clone(), clause.context.clone())
            {
                continue;
            }
            let observations = invariant_observations(walk, clause, *row);
            #[cfg(feature = "test-support")]
            super::finite_replay_probe::visit(system, super::finite_replay_probe::ReplayWorkEvent::Invariant);
            let evaluation = match system.evaluator().evaluate_clause(
                &clause.qualified,
                &observations,
                system.types,
                &mut walk.meter(),
            ) {
                Ok(evaluation) => evaluation,
                Err(_) if alone => {
                    visit(
                        clause,
                        reference,
                        ClauseEvaluationVerdict::Undecided(ClauseOutcome::Stopped(BROKEN)),
                    )?;
                    continue;
                }
                Err(_) => return Err(stop(BROKEN)),
            };
            system.check_replay_evaluation(&evaluation.evaluation.outcome)?;
            if walk
                .cancel
                .as_ref()
                .is_some_and(|cancel| cancel.tripped().is_some())
            {
                return Err(exhausted(ExpansionLimit::EvaluationMeter(
                    filament_exact::LimitKind::WorkUnits,
                )));
            }
            let verdict = verdict(
                evaluation.evaluation.outcome,
                evaluation.evaluation.location.as_ref(),
            );
            if let ClauseEvaluationVerdict::Undecided(outcome) = &verdict {
                if let Some(stop) = outcome.allocation_stop() {
                    return Err(stop);
                }
            }
            visit(clause, reference, verdict)?;
        }
    }
    Ok(())
}

/// FR-634 "Invariant findings": the findings of `state` when its evaluation
/// for findings alone stopped with `cause` before deciding: each invariant
/// undetermined, with `cause`, for each object its context admits, in
/// [`invariants`]' order, then the member-bound findings, which read the
/// state's values and evaluate no clause.
///
/// # Errors
///
/// `runtime_invariant`/`established-invariant-broken` when the state's
/// objects cannot be referenced, so no object can be named.
pub(super) fn stopped_invariants(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    cause: CatalogCode,
) -> Result<Vec<ModelFinding>, ExpansionStop> {
    let rows = rows_of(system, state.state())?;
    let order = reference_order(&rows);
    let mut findings = Vec::new();
    for clause in &system.clauses.invariants {
        for row in &order {
            let reference = &rows[*row].reference;
            if system
                .types
                .conforms(reference.object_type().clone(), clause.context.clone())
            {
                findings.push(ModelFinding::InvariantUndetermined {
                    clause: clause.name.clone(),
                    self_object: reference.clone(),
                    anchor: state.required_anchor()?.clone(),
                    evaluation: std::sync::Arc::new(ClauseOutcome::Stopped(cause)),
                });
            }
        }
    }
    findings.extend(bound_findings(system, state, &rows, &order)?);
    Ok(findings)
}

/// FSpec FR-154 "Unit bounds": a state whose value violates a bound
/// violates the constraint as an invariant, recorded rather than pruned.
fn bound_findings(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    rows: &[Row],
    order: &[usize],
) -> Result<Vec<ModelFinding>, ExpansionStop> {
    let mut findings = Vec::new();
    visit_bound_findings(system, state, rows, order, |finding| {
        findings.push(finding);
        Ok(())
    })?;
    Ok(findings)
}

fn visit_bound_findings(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    rows: &[Row],
    order: &[usize],
    mut visit: impl FnMut(ModelFinding) -> Result<(), ExpansionStop>,
) -> Result<(), ExpansionStop> {
    for bound in &system.member_bounds {
        for row in order {
            let row = &rows[*row];
            let violated = state
                .state()
                .populations
                .get(&row.population)
                .and_then(|objects| objects.get(row.key.as_str()))
                .and_then(|object| object.fields.get(&bound.member))
                .and_then(|value| bound.violation(value, system.types))
                .is_some();
            if violated {
                visit(ModelFinding::InvariantViolated {
                    clause: bound.constraint.node.clone(),
                    self_object: row.reference.clone(),
                    anchor: state.required_anchor()?.clone(),
                })?;
            }
        }
    }
    Ok(())
}

/// The conjunction of a set of clauses of one kind (FR-120 "Contract
/// clauses").
pub(super) enum Conjunction {
    /// Every clause is `true`, or there are none.
    True,
    /// Some clause is `false`; this is the first such clause in evaluation
    /// order (ascending name).
    False(String),
    /// No clause is `false` and these did not decide, in name order.
    Undecided(std::sync::Arc<Vec<(String, std::sync::Arc<ClauseOutcome>)>>),
    /// The original diagnostic result remains owned until the same complete
    /// native conjunction reduction decides whether a later false dominates.
    DiagnosticUndecided(
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
    ),
}

impl Conjunction {
    /// Share the evaluated clause table across candidate frames. The typed
    /// outcomes remain owned once; copied conjunctions clone only the `Arc`.
    #[implements("FR-226-AC-16")]
    pub(super) fn copy_ordinary(&self) -> Option<Self> {
        match self {
            Self::True => Some(Self::True),
            Self::False(name) => Some(Self::False(name.clone())),
            Self::Undecided(undecided) => Some(Self::Undecided(std::sync::Arc::clone(undecided))),
            Self::DiagnosticUndecided(_) => None,
        }
    }
}

/// Read imported operation clauses after the ordinary unit clause group,
/// retaining authored positions and each clause's operation-scoped origin.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
#[implements("FR-941-AC-16", "FR-940-AC-85")]
pub(super) fn operation_conjunction<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    walk: &Walk<'_, '_>,
    clauses: &[OperationClause<'_>],
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    combined: Conjunction,
) -> Result<Conjunction, ExpansionStop> {
    use filament_semantic_value::location::OperationClauseKind;

    let (mut combined, mut diagnostic_undecided) = match combined {
        Conjunction::DiagnosticUndecided(original) => (Conjunction::True, Some(original)),
        other => (other, None),
    };
    for clause in clauses {
        let precondition = clause.kind() == OperationClauseKind::Requires;
        if precondition
            && (!matches!(combined, Conjunction::True) || diagnostic_undecided.is_some())
        {
            break;
        }
        if walk.diagnostic_value_constructor.is_some() {
            // Same authored operation order and requires short-circuit as
            // below. A native non-Boolean/stop moves with its actual point;
            // it is never reduced to a synthetic Boolean or scalar cause.
            let OperationClause::Source(package, clause) = *clause else {
                return Err(stop(BROKEN));
            };
            let evaluation = walk.operation_clause_diagnostic(package, clause, observations)?;
            let points = walk.diagnostic_points.ok_or_else(|| stop(BROKEN))?;
            let selection = points.take_selection();
            match &evaluation {
                fsl_foundation::diagnostic::DiagnosticEvaluation::Completed {
                    value: Value::Boolean(true),
                    ..
                } => {}
                fsl_foundation::diagnostic::DiagnosticEvaluation::Completed {
                    value: Value::Boolean(false),
                    ..
                } => {
                    if !matches!(combined, Conjunction::False(_)) {
                        let name = walk.prepare_native_values(&mut |values| {
                            let name = values.formatted(format_args!(
                                "{:?} {:?}",
                                clause.operation(),
                                fsl_semantics::model::operation::operation_clause_member(clause)
                            ));
                            values.required(name)
                        })?;
                        combined = Conjunction::False(name);
                    }
                }
                fsl_foundation::diagnostic::DiagnosticEvaluation::FamilyIncomplete { .. }
                | fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
                    cause:
                        fsl_foundation::budget::DiagnosticStop::KernelAccounting { .. }
                        | fsl_foundation::budget::DiagnosticStop::Budget(_),
                    ..
                } => {
                    walk.discard_diagnostic_selection();
                    walk.hold_diagnostic_selection(selection);
                    return Err(walk.stop_diagnostic_clause(evaluation));
                }
                _ => {
                    // As on the ordinary path, later postcondition false
                    // dominates an undecided postcondition. Keep the actual
                    // first native result until the original group closes.
                    if diagnostic_undecided.is_none() {
                        walk.hold_diagnostic_selection(selection);
                        diagnostic_undecided = Some(evaluation);
                    }
                }
            }
            continue;
        }
        let evaluation = clause
            .evaluate(observations, &mut walk.meter())
            .map_err(|_| stop(BROKEN))?;
        if walk.candidate_visitor.is_none() {
            walk.system.check_replay_evaluation(&evaluation.outcome)?;
        }
        let name = || {
            format!(
                "{:?} {:?}",
                clause.operation(),
                fsl_semantics::model::operation::operation_clause_member_fields(
                    clause.kind(),
                    clause.position(),
                )
            )
        };
        match verdict(evaluation.outcome, evaluation.location.as_ref()) {
            ClauseEvaluationVerdict::True => {}
            ClauseEvaluationVerdict::False => {
                if !matches!(combined, Conjunction::False(_)) {
                    #[cfg(feature = "test-support")]
                    operation_clause_probe::record(
                        clause.operation(),
                        clause.kind(),
                        clause.position(),
                    );
                    combined = Conjunction::False(name());
                }
            }
            ClauseEvaluationVerdict::Undecided(ClauseOutcome::Incomplete(incomplete)) => {
                return Err(contract_accounting_stop(walk, incomplete));
            }
            ClauseEvaluationVerdict::Undecided(outcome) => {
                if let Some(stop) = outcome.allocation_stop() {
                    return Err(stop);
                }
                match &mut combined {
                    Conjunction::True => {
                        combined = Conjunction::Undecided(std::sync::Arc::new(vec![(
                            name(),
                            std::sync::Arc::new(outcome),
                        )]))
                    }
                    Conjunction::Undecided(undecided) => std::sync::Arc::make_mut(undecided)
                        .push((name(), std::sync::Arc::new(outcome))),
                    Conjunction::False(_) => {}
                    Conjunction::DiagnosticUndecided(_) => return Err(stop(BROKEN)),
                }
            }
        }
    }
    if !matches!(combined, Conjunction::False(_)) {
        if let Some(original) = diagnostic_undecided {
            return Ok(Conjunction::DiagnosticUndecided(original));
        }
    }
    walk.discard_diagnostic_selection();
    Ok(combined)
}

/// Evaluate `clauses`, each over the observations `observe` builds for it,
/// each with a fresh meter and in the order given (ascending name).
///
/// # Errors
///
/// An `Incomplete` evaluation stops the expansion with
/// `resource_exhausted`/`insufficient-next-charge`; a call failure stops it
/// with `runtime_invariant`/`established-invariant-broken`.
#[implements("FR-941-AC-16")]
pub(super) fn conjunction(
    walk: &Walk<'_, '_>,
    clauses: &[&ClauseInfo],
    observe: impl Fn(&ClauseInfo) -> Result<AdmittedObservations, ExpansionStop>,
) -> Result<Conjunction, ExpansionStop> {
    if walk.diagnostic_value_constructor.is_some() {
        return super::diagnostic_frames::clause_set::conjunction(walk, clauses, &observe);
    }
    if clauses.is_empty() {
        return Ok(Conjunction::True);
    }
    let observations: Vec<AdmittedObservations> = clauses
        .iter()
        .map(|info| observe(info))
        .collect::<Result<_, _>>()?;
    let set: Vec<_> = clauses
        .iter()
        .zip(&observations)
        .map(|(info, observations)| (info.qualified.clone(), observations))
        .collect();
    if walk.candidate_visitor.is_some() {
        let package: &dyn ClauseHost = match walk.system.source_package() {
            Some(source) => source,
            None => walk.system.input().package_owner().ok_or_else(|| stop(BROKEN))?.package(),
        };
        let evaluation = crate::value::evaluate_plan_clause_set(
            package,
            &set,
            walk.system.types,
            &mut |evaluate| evaluate(&mut walk.meter()),
        )
        .map_err(|_| stop(BROKEN))?;
        return conjunction_outcome(walk, clauses, evaluation.outcome, evaluation.results);
    }
    let evaluation = walk
        .system
        .evaluator()
        .evaluate_clause_set(&set, walk.system.types, &mut || {
            let meter = walk.system.fresh_meter();
            match &walk.cancel {
                Some(cancel) => meter.with_cancel(cancel.clone()),
                None => meter,
            }
        })
        .map_err(|_| stop(BROKEN))?;
    conjunction_outcome(
        walk,
        clauses,
        evaluation.outcome,
        evaluation.results.into_iter().map(|entry| (entry.name, entry.evaluation)),
    )
}

#[implements("FR-941-AC-16", "FR-1012-AC-19")]
fn conjunction_outcome(
    walk: &Walk<'_, '_>,
    clauses: &[&ClauseInfo],
    outcome: ClauseSetOutcome,
    results: impl IntoIterator<Item = (QualifiedName, ClauseEvaluation)>,
) -> Result<Conjunction, ExpansionStop> {
    match outcome {
        ClauseSetOutcome::Incomplete => {
            for (_, entry) in results {
                if walk.candidate_visitor.is_none() && walk.system.replay_denial.is_some() {
                    walk.system.check_replay_evaluation(&entry.evaluation.outcome)?;
                }
                if let FamilyOutcome::Evaluated(Outcome::Incomplete(original)) = entry.evaluation.outcome {
                    return Err(contract_accounting_stop(walk, original));
                }
            }
            Err(stop(BROKEN))
        }
        ClauseSetOutcome::True => Ok(Conjunction::True),
        ClauseSetOutcome::False => {
            let (name, _) = results
                .into_iter()
                .find(|(_, entry)| {
                    matches!(
                        &entry.evaluation.outcome,
                        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
                    )
                })
                .ok_or_else(|| stop(BROKEN))?;
            let name = clauses
                .iter()
                .find(|info| info.qualified == name)
                .map(|info| info.name.clone())
                .ok_or_else(|| stop(BROKEN))?;
            Ok(Conjunction::False(name))
        }
        ClauseSetOutcome::Undecided => {
            let mut undecided = Vec::new();
            for (qualified, entry) in results {
                if let ClauseEvaluationVerdict::Undecided(outcome) = verdict(
                    entry.evaluation.outcome,
                    entry.evaluation.location.as_ref(),
                ) {
                    if let Some(stop) = outcome.allocation_stop() {
                        return Err(stop);
                    }
                    let name = clauses
                        .iter()
                        .find(|info| info.qualified == qualified)
                        .map(|info| info.name.clone())
                        .ok_or_else(|| stop(BROKEN))?;
                    undecided.push((name, std::sync::Arc::new(outcome)));
                }
            }
            Ok(Conjunction::Undecided(std::sync::Arc::new(undecided)))
        }
    }
}

#[implements("FR-941-AC-16", "FR-1012-AC-19")]
fn contract_accounting_stop(walk: &Walk<'_, '_>, original: Incomplete) -> ExpansionStop {
    let expansion = exhausted(ExpansionLimit::EvaluationMeter(original.limit_kind));
    if walk.candidate_visitor.is_some() {
        let cause = walk.cancel.as_ref().and_then(filament_exact::Cancel::tripped);
        let failure = match cause {
            Some(cause) => NativeCandidateError::Cancelled(cause),
            None => NativeCandidateError::ContractAccounting(original),
        };
        walk.plan_candidate_failure.borrow_mut().get_or_insert(failure);
    }
    expansion
}
