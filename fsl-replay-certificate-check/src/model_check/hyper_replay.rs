// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-183 (ADR-023 HX-2, HX-5, PA-7): [`replay_hyper_trace_tuple`], the replay
//! of a hyper counterexample's `Lockstep`, `WitnessExhausted`, `Projected`,
//! `Closed` and `Undefined` arms
//! through each trace variable's `ModelSystem`.
//!
//! It re-executes every trace from its initial snapshot, a step's post-state
//! state key selecting its successor among the post-states of its transition
//! identity, and a terminal-stutter step standing only at a state that
//! enables no transition identity. It needs no model checker and no solver.
//! What it checks of the traces then depends on the arm:
//!
//! - `Lockstep` (HP-2): the traces have equal step counts and one loop entry
//!   that every trace's last state closes; `μ_U` holds at every joint step,
//!   the loop's closing step included; each trace is fair under its own
//!   fairness set on its own loop. It then evaluates the body over the tuple
//!   of lassos by FR-175: `false` settles `Reproduced` at the position that
//!   fixes it, anything else `Inconclusive`.
//! - `WitnessExhausted` (HP-3): its traces are the universal variables' alone.
//!   They are checked as a `Lockstep` lasso is, with no body evaluation. The
//!   replay then recomputes the witness sets `X_0` to `X_position` along them
//!   with `fsl-eval`'s witness product, the code the engine runs, under
//!   `max_witness_set`: an empty `X_position` after non-empty earlier sets
//!   reproduces, any other sets are `Inconclusive`, and a set that would pass
//!   the budget stops the replay at it, stating the count it reached. The
//!   engine rotates the lasso to its canonical form, so `position` can be past
//!   the last step; positions past it read around the loop. An expansion whose
//!   findings say a member was dropped, or could not be told to be kept (an
//!   undefined or refused `μ` or contract), completes no value.
//! - `Closed` (FR-173 "Event-position form"): the traces are closed finite
//!   executions with no loop and no terminal stutter step, each ending at a
//!   terminal state or covering the body's horizon; the replay evaluates the
//!   body over them with `fsl-eval`'s closed-tuple reading, an atom past a
//!   trace's end being false, and settles `Reproduced` when the clause fails
//!   (HP-2) or no closed partner satisfies it (HP-3).
//! - `Undefined`: the traces are paths to the joint position the payload
//!   names. The replay reads `μ_U`, `μ_E`, the body's atoms and each component's
//!   contract conjunctions at the joint positions up to it, in the order EN-1
//!   reads them, and settles `Reproduced` exactly when the first expression
//!   with no value is the payload's, at its position, with its cause.
//!
//! - `Projected` (HP-6): each trace's skipped marks name operations of the
//!   clause's `align skip` list and its visible marks name none, the traces
//!   take equal numbers of visible steps, `trace_position` is that number,
//!   and `μ_U` holds at every joint visible step. The replay then evaluates
//!   the body three-valued over the joint projected prefix, whose position
//!   `j` reads each trace's state after its `j`-th visible step (FR-178):
//!   `false` settles `Reproduced` at the shortest bad prefix's position, anything else
//!   `Inconclusive`. A trace of a projected counterexample has no loop and no
//!   fairness to check.
//!
//! The check entries resolve their clause and reconstruct their systems from
//! the checked owner and native bindings. A counterexample that breaks FSpec FR-400's reader rules
//! is refused here as the shape it breaks. The `step-tuple` arm joins with
//! its replay. An `Undefined` counterexample of an `align skip` clause holds
//! skipped steps, unmarked, and is refused as not yet implemented.

use crate::certificate::automaton::translate_negation;
use crate::certificate::hyper_match::{has_existential_match, has_universal_match};
use fsl_eval::hyper::{
    closed_executions, horizon as closed_horizon, judge_closed_tuple, search_partner,
    ClosedExecution, ClosedInputs, ClosedStep, ClosedStop, ClosedVerdict, ComponentStep,
    HyperFinding, HyperLetters, HyperProductHalt, HyperState, HyperTransition, MatchReading,
    OutputHyperWorkAdmission, ParameterBinding, PartnerSearch, Property, StepLabel, WitnessInputs,
    WitnessProduct,
};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::{
    ModelEvaluator, ModelRelationDescriptor, ModelRelationTuple, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::{
    evaluate_projected_prefix, evaluate_tuple, AtomReading, ComponentPosition, ComponentTrace,
    LetterStop, TemporalOutcome, TemporalPosition, TupleLetters, UndefinedCause,
};
use std::collections::BTreeSet;

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::hyper::HyperForm;
use filament_exact::{Cancel, CancelCause, LimitKind, Meter, ScalarLimits};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::execute::refusal::ReplayRefusal;
use crate::model_check::counterexample::{Lasso, ModelStep};
use crate::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace,
    HyperUndefined, MatchWitness, StepMark,
};
use crate::model_check::replay::{
    disagreement, expand, fault, no_value_cause, refused, state_key_of, unfair_constraint,
    LoopState, ModelTraceObservation, ModelTraceRefusal, ModelTraceSettlement, ModelTraceValue,
    Position,
};
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};

pub(crate) mod letters;

/// The result of checking a candidate non-vacuity witness.
#[derive(Debug)]
pub enum MatchWitnessCheck {
    /// Its universal traces replay as a matched, fair lasso.
    Accepted,
    /// The witness could not be established by replay.
    Refused(ReplayRefusal),
}

/// The seam through which a replay reads the `holds` atoms of its clause.
pub(crate) type HyperAtoms<'a> = &'a dyn HyperLetters;

pub(crate) mod matcher;
mod smt_product;
pub mod subject;
pub use subject::HyperReplayRequest;

/// Bind an SMT candidate to the independently reconstructed hyper selection.
/// A mismatch is data for refusal, never a replay or settlement verdict.
///
/// # Errors
/// Preserves native preflight, allocation, owner and cancellation refusals.
#[implements("FR-1051-AC-43")]
pub fn check_smt_product_binding(
    request: &HyperReplayRequest<'_, '_>,
    candidate: &fsl_replay_base::model_check::hyper_smt_outcome::HyperProductIdentity,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Option<fsl_replay_base::model_check::hyper_smt_outcome::ProductMember>, ReplayRefusal> {
    use fsl_replay_base::model_check::hyper_smt_outcome::ProductMember;
    subject::with_subjects(&request.subject, |clause, systems| {
        smt_product::admit_instance(request, clause, systems)?;
        if clause.occurrence() != Some(candidate.clause()) {
            return Ok(Some(ProductMember::Clause));
        }
        if candidate.subjects().len() != request.subject.subjects.len() {
            return Ok(Some(ProductMember::Subjects));
        }
        for (candidate, selected) in candidate.subjects().iter().zip(&request.subject.subjects) {
            let supplied = candidate
                .to_settlement_scope(owner)
                .map_err(ReplayRefusal::ValueMaterialization)?;
            if supplied != smt_product::checked_scope(selected, owner)? {
                return Ok(Some(ProductMember::Subjects));
            }
        }
        if candidate.instance() != request.instance {
            return Ok(Some(ProductMember::Instance));
        }
        Ok(None)
    })
}

/// What replaying a hyper counterexample reads beside the traces: the
/// recompiled clause, each trace variable's admitted system, the instance the
/// counterexample binds, the seams to the clause's atoms and `match`, and the
/// evaluation budget.
pub(crate) struct HyperReplay<'a, 's> {
    /// The recompiled clause.
    pub clause: &'a CheckedHyperClause,
    /// Span-free evaluator projection of the checked clause.
    pub evaluator_clause: filament_checked::model::hyper::CheckedHyperClause,
    /// The `ModelSystem` of each trace variable's subject, in quantifier
    /// order.
    pub systems: Vec<&'a ModelSystem<'s>>,
    /// The clause instance: each object parameter and its key, in declaration
    /// order.
    pub instance: &'a [ParameterBinding],
    /// The seam to the body's `holds` atoms.
    pub letters: HyperAtoms<'a>,
    /// The checker-owned reader of `μ_U` and `μ_E`.
    pub matcher: &'a matcher::MatchReader<'a, 's>,
    /// The budget of each atom or `μ_U` evaluation.
    pub meter: ScalarLimits,
    /// The most members one witness set may reach (FR-184) when a
    /// `WitnessExhausted` counterexample recomputes its sets.
    pub max_witness_set: u64,
    /// The caller's effective identity limits, used for every state key the
    /// replay re-derives.
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    /// The most closed executions one trace variable may range over (FR-126's
    /// `max_states`) when a `Closed` counterexample of an HP-3 clause
    /// recomputes the existential variables' executions.
    pub max_states: u64,
    /// The replay's cancellation handle.
    pub cancel: &'a Cancel,
}

/// Source-free inputs for replaying the same HP-1 execution tuple.
pub(crate) struct ModelRelationReplayInput<'a, 's> {
    /// The admitted relation's execution facts.
    pub relation: &'a ModelRelationDescriptor,
    /// The route's evaluator, keyed by the claim occurrence.
    pub evaluator: &'a dyn ModelEvaluator,
    /// One original model system per execution in binding order.
    pub systems: Vec<&'a ModelSystem<'s>>,
    /// A fresh relation-body evaluation budget.
    pub meter: ScalarLimits,
    /// The replay cancellation handle.
    pub cancel: &'a Cancel,
}

/// Replay an FR-179 `step-tuple` counterexample against the checked relation.
/// Each trace establishes a reachable pre-state and ends in one transition of
/// the execution's named operation. The relation body is then recomputed over
/// those transitions.
/// This direct API has no settlement owner. Production settlement uses
/// [`replay_model_relation_tuple_with_owner`].
#[implements("FR-1051-AC-4", "FR-179-AC-2", "FR-183-AC-2")]
pub fn replay_model_relation_tuple(
    request: &HyperReplayRequest<'_, '_>,
    counterexample: &HyperCounterexample,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    replay_model_relation_tuple_with_admission(
        request,
        counterexample,
        &fsl_eval::hyper::UNLIMITED_HYPER_WORK_ADMISSION,
    )
}

/// Replay an HP-1 tuple through the same settlement owner that funded its
/// producer and independent certificate checker.
pub fn replay_model_relation_tuple_with_owner(
    request: &HyperReplayRequest<'_, '_>,
    counterexample: &HyperCounterexample,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    let admission =
        OutputHyperWorkAdmission::with_optional_retained(output_owner, request.retained);
    replay_model_relation_tuple_with_admission(request, counterexample, &admission)
}

fn replay_model_relation_tuple_with_admission(
    request: &HyperReplayRequest<'_, '_>,
    counterexample: &HyperCounterexample,
    admission: &dyn fsl_eval::hyper::HyperWorkAdmission,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    subject::with_relation(request, |replay| {
        replay_model_relation_on(replay, counterexample, admission)
    })
    .map(ModelTraceSettlement::new)
}

/// Replay an HP-1 tuple through its route's evaluator without source inputs.
///
/// # Errors
///
/// Refuses malformed execution traces or inconsistent admitted inputs.
#[implements("FR-179-AC-2", "FR-183-AC-2")]
fn replay_model_relation_on(
    replay: &ModelRelationReplayInput<'_, '_>,
    counterexample: &HyperCounterexample,
    admission: &dyn fsl_eval::hyper::HyperWorkAdmission,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let executions = replay.relation.executions();
    let aliases = replay.relation.execution_aliases();
    let undefined_claim = match &counterexample.kind {
        HyperCounterexampleKind::StepTuple => None,
        HyperCounterexampleKind::Undefined(claimed)
            if claimed.position == 0 && claimed.locus == HyperLocus::RelationBody =>
        {
            Some(claimed)
        }
        _ => return Err(shape_error("does not have the checked step-tuple shape")),
    };
    if !counterexample.instance.is_empty()
        || counterexample.trace_position != 0
        || counterexample.traces.len() != executions.len()
        || replay.systems.len() != executions.len()
        || aliases.len() != executions.len()
    {
        return Err(shape_error("does not have the checked step-tuple shape"));
    }
    if let Err(failure) = admission.admit_tuple() {
        return match failure {
            fsl_eval::hyper::HyperAdmissionFailure::Work(value) => {
                Ok(ModelTraceObservation::Stopped {
                    reached: ReachedLimit {
                        limit: ModelCheckLimit::EvaluationMeter {
                            counter: filament_exact::LimitKind::WorkUnits,
                        },
                        value,
                    },
                    count: None,
                })
            }
            fsl_eval::hyper::HyperAdmissionFailure::Retained(value) => {
                Ok(ModelTraceObservation::Stopped {
                    reached: ReachedLimit {
                        limit: ModelCheckLimit::AnalysisRetainedBytes,
                        value,
                    },
                    count: None,
                })
            }
            fsl_eval::hyper::HyperAdmissionFailure::Cancelled(source) => {
                Err(ReplayRefusal::Cancelled(source))
            }
            fsl_eval::hyper::HyperAdmissionFailure::Fault(_) => Err(ReplayRefusal::Fault(
                fault_of("relation-replay-admission-failed"),
            )),
        };
    }

    let mut pre_observations = Vec::with_capacity(executions.len());
    let mut post_observations = Vec::with_capacity(executions.len());
    let mut transitions = Vec::with_capacity(executions.len());
    let mut result_values = Vec::with_capacity(executions.len());
    let mut post_state_keys = Vec::with_capacity(executions.len());
    for index in 0..executions.len() {
        let (variable, operation) = &executions[index];
        let alias = &aliases[index];
        let trace = &counterexample.traces[index];
        let system = replay.systems[index];
        let expected_package = replay
            .relation
            .model_package_identity(alias)
            .unwrap_or_default();
        if trace.variable != *variable
            || trace.alias != *alias
            || system.model() != Some(expected_package)
            || !trace.marks.is_empty()
            || trace.steps.is_empty()
            || trace.results.len() != trace.steps.len()
            || trace
                .steps
                .iter()
                .any(|step| matches!(step, HyperStep::TerminalStutter))
        {
            return Err(shape_error("does not name the checked execution tuple"));
        }
        let positions = match reexecute(system, trace, TraceEdges::Relation(replay.cancel))? {
            Some(positions) => positions,
            None => return Ok(no_value()),
        };
        let Some(HyperStep::Model(last)) = trace.steps.last() else {
            return Err(shape_error("ends with a model transition"));
        };
        if last.transition.operation()
            != fsl_semantics::model::operation::operation_text(operation)
                .map_err(|_| ReplayRefusal::Fault(fault_of("operation-identity-encoding-failed")))?
        {
            return Err(shape_error("ends with the execution's checked operation"));
        }
        let pre = positions
            .get(positions.len().saturating_sub(2))
            .ok_or_else(|| fault("relation-trace-has-a-pre-state"))?;
        let post = positions
            .last()
            .ok_or_else(|| fault("relation-trace-has-a-post-state"))?;
        pre_observations.push(
            system
                .observe(pre.state.state())
                .map_err(|_| fault("relation-pre-state-observes"))?,
        );
        post_observations.push(
            system
                .observe(post.state.state())
                .map_err(|_| fault("relation-post-state-observes"))?,
        );
        post_state_keys.push(post.state_key.clone());
        transitions.push(&last.transition);
        result_values.push(
            trace
                .results
                .last()
                .cloned()
                .ok_or_else(|| fault("relation-final-step-has-a-result-slot"))?,
        );
    }
    let pre: Vec<_> = pre_observations
        .iter()
        .map(|observation| observation.environment())
        .collect();
    let post: Vec<_> = post_observations
        .iter()
        .map(|observation| observation.environment())
        .collect();
    let results: Vec<_> = result_values.iter().map(Option::as_deref).collect();
    let evaluation = replay
        .evaluator
        .evaluate_model_relation(
            replay.relation,
            ModelRelationTuple {
                transitions: &transitions,
                results: &results,
                pre: &pre,
                post: &post,
            },
            &mut Meter::new(replay.meter).with_cancel(replay.cancel.clone()),
        )
        .map_err(|_| fault("checked-relation-body-evaluates"))?;
    Ok(match (undefined_claim, evaluation) {
        (None, fsl_eval::value::ModelRelationEvaluation::Refuted) => {
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                trace_position: Some(0),
            }
        }
        (Some(claimed), fsl_eval::value::ModelRelationEvaluation::Undefined(cause)) => {
            let variables: Vec<_> = replay
                .relation
                .executions()
                .iter()
                .zip(replay.relation.execution_aliases())
                .map(|((variable, _), alias)| (variable.clone(), alias.clone()))
                .collect();
            if claimed.state_keys != post_state_keys
                || claimed.variables != variables
                || claimed.transition.is_some()
                || claimed.cause != cause
            {
                no_value()
            } else {
                ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::HyperUndefined(claimed.clone()),
                    trace_position: Some(0),
                }
            }
        }
        (_, fsl_eval::value::ModelRelationEvaluation::Holds) => {
            ModelTraceObservation::Inconclusive(disagreement(Category::Success))
        }
        (_, fsl_eval::value::ModelRelationEvaluation::Refuted) => no_value(),
        (_, fsl_eval::value::ModelRelationEvaluation::Undefined(_))
        | (_, fsl_eval::value::ModelRelationEvaluation::Undetermined(_)) => no_value(),
    })
}

/// Replay `counterexample` over `replay`'s systems (FR-183).
///
/// Refuses, with no partial result, a counterexample whose traces do not
/// match the clause's variables, whose step counts differ or whose loop entry
/// is not a step (`HyperShape`); an `initial` outside its subject, a step
/// that is not enabled, a post-state key no successor has, a loop that does
/// not close and a stutter step at a state that is not terminal, as FR-128
/// does; an `Undefined` counterexample of an `align skip` clause under the
/// infinite-trace profile (an event-position one is read over its projection,
/// of any step counts, by `closed_undefined`),
/// `HyperProjected`; a `Projected` counterexample with a mark that does not
/// agree with the `align skip` list, unequal visible counts or a step that is a
/// stutter (`HyperShape`); a joint step at which `μ_U` is false
/// (`HyperUnmatched`); and a trace that is unfair on its own loop
/// (`HyperUnfair`). An expansion that stops, a
/// meter that runs out or a cancellation completes no value; a witness set
/// that would pass `max_witness_set` stops the replay at that limit.
///
/// # Errors
///
/// [`ReplayRefusal`] as above.
/// This direct API has no settlement owner. Production settlement uses
/// [`replay_hyper_trace_tuple_with_owner`].
#[implements("FR-1051-AC-4", "FR-183-AC-1")]
pub fn replay_hyper_trace_tuple(
    request: &HyperReplayRequest<'_, '_>,
    counterexample: &HyperCounterexample,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    replay_hyper_trace_tuple_with_admission(
        request,
        counterexample,
        &fsl_eval::hyper::UNLIMITED_HYPER_WORK_ADMISSION,
    )
}

/// Replay a hyper trace through the settlement request's shared work and
/// retained-byte owner.
pub fn replay_hyper_trace_tuple_with_owner(
    request: &HyperReplayRequest<'_, '_>,
    counterexample: &HyperCounterexample,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    let admission =
        OutputHyperWorkAdmission::with_optional_retained(output_owner, request.retained);
    replay_hyper_trace_tuple_with_admission(request, counterexample, &admission)
}

fn replay_hyper_trace_tuple_with_admission(
    request: &HyperReplayRequest<'_, '_>,
    counterexample: &HyperCounterexample,
    admission: &dyn fsl_eval::hyper::HyperWorkAdmission,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    subject::with_replay(request, |replay| {
        replay_hyper_trace_on(replay, counterexample, admission)
    })
    .map(ModelTraceSettlement::new)
}

#[implements("FR-183-AC-1")]
fn replay_hyper_trace_on(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    admission: &dyn fsl_eval::hyper::HyperWorkAdmission,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    if counterexample.kind == HyperCounterexampleKind::StepTuple {
        return Err(shape_error(
            "a step-tuple counterexample is replayed against its checked relation",
        ));
    }
    if !counterexample.marks_match_kind() {
        return Err(shape_error(
            "marks its steps other than as its kind does: every step of a projected one and none of any other",
        ));
    }
    let closed_profile = replay.clause.profile()
        == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension;
    if let HyperCounterexampleKind::Undefined(claimed) = &counterexample.kind {
        // An event-position clause is read over tuples of closed finite
        // executions of any lengths, `align skip` or not, with the producer's
        // own reading (ADR-023 HV-8); a lasso clause marks no step.
        if closed_profile {
            return closed_undefined(replay, counterexample, claimed);
        }
        if counterexample
            .traces
            .iter()
            .any(|trace| !trace.marks.is_empty())
        {
            return Err(shape_error(
                "marks its steps other than as its kind does: every step of a projected one and none of any other",
            ));
        }
    }
    if counterexample.kind == HyperCounterexampleKind::Projected {
        return projected(replay, counterexample);
    }
    if counterexample.kind == HyperCounterexampleKind::Closed {
        return closed(replay, counterexample);
    }
    // A clause with `align skip` is read over projected prefixes, so even an
    // `Undefined` counterexample of one has paths of unequal length and
    // positions that count visible steps: FR-183 does not state their replay.
    if !replay.clause.align_skip().is_empty() {
        return Err(match counterexample.kind {
            HyperCounterexampleKind::Undefined(_) => refused(ModelTraceRefusal::HyperProjected),
            HyperCounterexampleKind::StepTuple => shape_error(WRONG_KIND_FOR_ALIGN_SKIP),
            _ => shape_error(WRONG_KIND_FOR_ALIGN_SKIP),
        });
    }
    shape(replay, counterexample)?;
    let Some(executed) = execute(replay, counterexample)? else {
        return Ok(no_value());
    };
    match &counterexample.kind {
        HyperCounterexampleKind::Lockstep { loop_entry } => {
            lockstep(replay, counterexample, &executed, *loop_entry)
        }
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry,
            position,
        } => witness_exhausted(replay, counterexample, &executed, *loop_entry, *position),
        HyperCounterexampleKind::Undefined(claimed) => {
            undefined(replay, counterexample, &executed, claimed)
        }
        HyperCounterexampleKind::Projected => {
            Err(fault("an-unreplayed-counterexample-is-refused-first"))
        }
        HyperCounterexampleKind::StepTuple => Err(fault("step-tuple-replay-dispatches-first")),
        HyperCounterexampleKind::Closed => Err(fault("closed-replay-dispatches-first")),
    }
}

/// Check an HP-2 candidate witness using the same trace, `μ_U` and fairness
/// checks as counterexample replay, without reading the clause body.
#[implements("FR-1051-AC-4", "FR-183-AC-8")]
pub fn check_match_witness(
    request: &HyperReplayRequest<'_, '_>,
    witness: &MatchWitness,
    replay_limits: ReplayLimits,
) -> MatchWitnessCheck {
    if let Err(bound) = BoundExceeded::check(witness.measured_bytes(), replay_limits) {
        return MatchWitnessCheck::Refused(ReplayRefusal::Request(
            crate::request::ReplayRequestRefusal::BoundExceeded(bound),
        ));
    }
    subject::with_replay(request, |replay| {
        Ok(check_match_witness_on(replay, witness, replay_limits))
    })
    .unwrap_or_else(MatchWitnessCheck::Refused)
}

#[implements("FR-183-AC-8")]
fn check_match_witness_on(
    replay: &HyperReplay<'_, '_>,
    witness: &MatchWitness,
    replay_limits: ReplayLimits,
) -> MatchWitnessCheck {
    if let Err(bound) = BoundExceeded::check(witness.measured_bytes(), replay_limits) {
        return MatchWitnessCheck::Refused(ReplayRefusal::Request(
            crate::request::ReplayRequestRefusal::BoundExceeded(bound),
        ));
    }
    let counterexample = HyperCounterexample {
        kind: HyperCounterexampleKind::Lockstep {
            loop_entry: witness.loop_entry,
        },
        instance: witness.instance.clone(),
        traces: witness.traces.clone(),
        trace_position: 0,
    };
    if !counterexample.marks_match_kind() {
        return MatchWitnessCheck::Refused(shape_error(
            "marks its steps other than as its kind does: every step of a projected one and none of any other",
        ));
    }
    if let Err(refusal) =
        shape(replay, &counterexample).and_then(|()| instance_of_clause(replay, &witness.instance))
    {
        return MatchWitnessCheck::Refused(refusal);
    }
    let executed = match execute(replay, &counterexample) {
        Ok(Some(executed)) => executed,
        Ok(None) => {
            return MatchWitnessCheck::Refused(shape_error(
                "could not be replayed within the subject's expansion limits",
            ));
        }
        Err(refusal) => return MatchWitnessCheck::Refused(refusal),
    };
    match universal_lasso(replay, &counterexample, &executed, witness.loop_entry) {
        Ok(Some(())) => MatchWitnessCheck::Accepted,
        Ok(None) => MatchWitnessCheck::Refused(shape_error(
            "could not be checked within the subject's evaluation limits",
        )),
        Err(refusal) => MatchWitnessCheck::Refused(refusal),
    }
}

/// FR-183: `instance` binds each object parameter of the clause once, in
/// parameter order, to an instance of that parameter (FR-125 "Instancing").
#[implements("FR-183-AC-13")]
fn instance_of_clause(
    replay: &HyperReplay<'_, '_>,
    instance: &[(String, String)],
) -> Result<(), ReplayRefusal> {
    let parameters = replay.clause.parameters();
    if instance.len() != parameters.len()
        || parameters
            .iter()
            .zip(instance)
            .any(|(parameter, (name, _))| parameter.name() != *name)
    {
        return Err(shape_error(
            "does not bind each object parameter once, in parameter order",
        ));
    }
    for (parameter, (_, key)) in parameters.iter().zip(instance) {
        let system = replay
            .clause
            .quantifiers()
            .iter()
            .zip(&replay.systems)
            .find_map(|(quantifier, system)| {
                (quantifier.model_alias() == parameter.alias()).then_some(*system)
            })
            .ok_or_else(|| fault("a-parameter-alias-has-a-trace"))?;
        let listed = system
            .claim_instances(&filament_exact::ValueType::Reference(
                parameter.object().clone(),
            ))
            .map_err(|refusal| match refusal {
                fsl_eval::simulation::model::NoClaimInstances::NotSimulated(refusal) => {
                    refused(ModelTraceRefusal::NotSimulated(Box::new(refusal)))
                }
                fsl_eval::simulation::model::NoClaimInstances::NoInitialState
                | fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
                    shape_error("binds a parameter to a key that is not one of its instances")
                }
            })?;
        if !listed
            .as_slice()
            .iter()
            .any(|instance| instance.key == *key)
        {
            return Err(shape_error(
                "binds a parameter to a key that is not one of its instances",
            ));
        }
    }
    Ok(())
}

/// The reason a lockstep or witness counterexample of an `align skip` clause
/// is refused: that clause is read over projected prefixes (FR-183 "Projected").
const WRONG_KIND_FOR_ALIGN_SKIP: &str =
    "is of a kind that a clause with `align skip` is not read as: it is projected";
const SKIPPED_NOT_LISTED: &str =
    "marks a step skipped whose operation is not in the `align skip` list";
const VISIBLE_LISTED: &str = "marks a step visible whose operation is in the `align skip` list";
const UNEQUAL_VISIBLE: &str = "holds traces of unequal visible step counts";
const POSITION_NOT_VISIBLE: &str = "names a joint position other than its visible step count";

fn no_value() -> ModelTraceObservation {
    ModelTraceObservation::Inconclusive(no_value_cause())
}

fn shape_error(reason: &'static str) -> ReplayRefusal {
    refused(ModelTraceRefusal::HyperShape { reason })
}

/// The counterexample must be about this clause: one trace per variable in
/// quantifier order (the universal variables alone for a `WitnessExhausted`
/// one), each with its variable and alias, equal step counts, a loop entry
/// that is a step of a lasso counterexample, the instance of the request, and
/// for an `Undefined` one the paths' length as its position.
fn shape(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
) -> Result<(), ReplayRefusal> {
    let traced = match counterexample.kind {
        HyperCounterexampleKind::WitnessExhausted { .. } => {
            fsl_semantics::source::hyper_universals(replay.clause)
        }
        _ => replay.clause.quantifiers().len(),
    };
    about_clause(replay, counterexample, traced)?;
    let steps = counterexample.steps();
    if counterexample
        .traces
        .iter()
        .any(|trace| trace.steps.len() != steps)
    {
        return Err(shape_error("holds traces of unequal step counts"));
    }
    match &counterexample.kind {
        HyperCounterexampleKind::Lockstep { loop_entry } => {
            if usize::try_from(*loop_entry).map_or(true, |entry| entry >= steps) {
                return Err(shape_error("re-enters its loop outside its steps"));
            }
        }
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry,
            position,
        } => {
            if replay.clause.form() != Some(HyperForm::ForallExistsSafety) {
                return Err(shape_error(
                    "is of a clause that is not a forall-exists safety hyperproperty",
                ));
            }
            if usize::try_from(*loop_entry).map_or(true, |entry| entry >= steps) {
                return Err(shape_error("re-enters its loop outside its steps"));
            }
            if *position != counterexample.trace_position {
                return Err(shape_error(
                    "names a joint position other than its trace position",
                ));
            }
        }
        HyperCounterexampleKind::Projected => {
            return Err(fault("an-unreplayed-counterexample-is-refused-first"));
        }
        HyperCounterexampleKind::StepTuple => {
            return Err(shape_error(
                "step-tuple is not a hyper-clause counterexample",
            ));
        }
        HyperCounterexampleKind::Closed => {
            return Err(fault("closed-replay-dispatches-first"));
        }
        HyperCounterexampleKind::Undefined(claimed) => {
            let position = u64::try_from(steps).unwrap_or(u64::MAX);
            if claimed.position != position || counterexample.trace_position != position {
                return Err(shape_error(
                    "does not end its paths at the joint position it names",
                ));
            }
            if claimed.state_keys.len() != claimed.variables.len() {
                return Err(shape_error("names a state for other than each variable"));
            }
        }
    }
    Ok(())
}

/// The checks of a counterexample's shape that every kind shares: `traced`
/// traces, each with its quantifier's variable and alias in quantifier order,
/// and the request's instance.
fn about_clause(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    traced: usize,
) -> Result<(), ReplayRefusal> {
    let quantifiers = replay.clause.quantifiers();
    if counterexample.traces.len() != traced || replay.systems.len() != quantifiers.len() {
        return Err(shape_error("does not hold one trace per trace variable"));
    }
    for (trace, quantifier) in counterexample.traces.iter().zip(quantifiers) {
        if trace.variable != quantifier.variable() || trace.alias != quantifier.model_alias() {
            return Err(shape_error(
                "names a trace variable or alias the clause does not",
            ));
        }
    }
    let bound: Vec<(String, String)> = replay
        .instance
        .iter()
        .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
        .collect();
    if counterexample.instance != bound {
        return Err(shape_error("names an instance other than the request's"));
    }
    instance_of_clause(replay, &counterexample.instance)
}

/// Every trace re-executed: one position per state, for each trace variable.
/// `None` when an expansion stops.
fn execute(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
) -> Result<Option<Vec<Vec<Position>>>, ReplayRefusal> {
    let mut executed = Vec::with_capacity(counterexample.traces.len());
    for (trace, system) in counterexample.traces.iter().zip(&replay.systems) {
        match reexecute(system, trace, TraceEdges::Ordinary)? {
            Some(positions) => executed.push(positions),
            None => return Ok(None),
        }
    }
    Ok(Some(executed))
}

/// The edge semantics of the checked claim whose trace is replayed.
#[derive(Clone, Copy)]
enum TraceEdges<'a> {
    Ordinary,
    Relation(&'a Cancel),
}

/// Re-execute `trace` from its initial state (FR-128's rules).
fn reexecute(
    system: &ModelSystem<'_>,
    trace: &HyperTrace,
    edges: TraceEdges<'_>,
) -> Result<Option<Vec<Position>>, ReplayRefusal> {
    if !trace.results.is_empty() && trace.results.len() != trace.steps.len() {
        return Err(shape_error("has one result slot per transition"));
    }
    let initial = system
        .try_initial()
        .map_err(crate::model_check::replay::native_construction)?;
    let count = initial.len();
    let index = usize::try_from(trace.initial).unwrap_or(usize::MAX);
    let state = initial
        .into_iter()
        .nth(index)
        .ok_or_else(|| refused(ModelTraceRefusal::InitialState { index, count }))?;
    let state_key = state_key_of(system, &state)?;
    let mut positions = vec![Position { state, state_key }];
    for (index, step) in trace.steps.iter().enumerate() {
        let current = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let expanded = match edges {
            TraceEdges::Ordinary => expand(system, &current.state)?,
            TraceEdges::Relation(cancel) => {
                if cancel.poll() {
                    if let Some(cause) = cancel.cause() {
                        return Err(ReplayRefusal::Cancelled(cause));
                    }
                }
                match system.relation_successors(&current.state, cancel) {
                    Ok(expansion) => Ok(fsl_eval::simulation::Expansion {
                        successors: expansion
                            .successors
                            .into_iter()
                            .map(|(edge, state)| (edge.transition, state))
                            .collect(),
                        findings: expansion.findings,
                    }),
                    Err(stop) => {
                        if let Some(cause) = cancel.cause() {
                            return Err(ReplayRefusal::Cancelled(cause));
                        }
                        if stop.is_internal_failure() {
                            return Err(fault("model-expansion"));
                        }
                        Err(stop)
                    }
                }
            }
        };
        let Ok(expansion) = expanded else {
            return Ok(None);
        };
        let next = match step {
            HyperStep::TerminalStutter => {
                if !expansion.successors.is_empty() {
                    return Err(refused(ModelTraceRefusal::StutterNotTerminal {
                        position: index,
                    }));
                }
                Position {
                    state: current.state.clone(),
                    state_key: current.state_key.clone(),
                }
            }
            HyperStep::Model(step) => {
                if step.delay.is_some() {
                    return Err(refused(ModelTraceRefusal::UntimedDelay {
                        step: Some(index),
                    }));
                }
                let mut enabled = false;
                let mut reached = None;
                let mut state_keys = Vec::new();
                let expected_result = trace.results.get(index);
                for (transition, next) in expansion.successors {
                    if transition != step.transition {
                        continue;
                    }
                    if expected_result.is_some_and(|expected| {
                        next.reached_by().and_then(|effect| effect.result.as_ref())
                            != expected.as_ref()
                    }) {
                        continue;
                    }
                    enabled = true;
                    let state_key = state_key_of(system, &next)?;
                    state_keys.push(state_key.clone());
                    if state_key == step.post_state {
                        reached = Some(Position {
                            state: next,
                            state_key,
                        });
                        break;
                    }
                }
                if !enabled {
                    return Err(refused(ModelTraceRefusal::NotEnabled {
                        step: index,
                        transition: Box::new(step.transition.clone()),
                    }));
                }
                reached.ok_or_else(|| {
                    refused(ModelTraceRefusal::PostState {
                        step: index,
                        recorded: step.post_state.clone(),
                        reached: state_keys,
                    })
                })?
            }
        };
        positions.push(next);
    }
    Ok(Some(positions))
}

/// The step trace `component` took into joint position `joint` (`1`-based).
fn label<'a>(
    counterexample: &'a HyperCounterexample,
    component: usize,
    joint: usize,
) -> StepLabel<'a> {
    match &counterexample.traces[component].steps[joint - 1] {
        HyperStep::Model(step) => StepLabel::Operation(&step.transition),
        HyperStep::TerminalStutter => StepLabel::Stutter,
    }
}

/// `μ_U` over joint step `joint`, which reads the universal components'
/// steps alone.
fn matched(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    joint: usize,
) -> Result<Option<MatchReading>, ReplayRefusal> {
    if !fsl_semantics::source::has_universal_match(replay.clause) {
        return Ok(Some(MatchReading::Holds));
    }
    let labels: Vec<StepLabel<'_>> = (0..fsl_semantics::source::hyper_universals(replay.clause))
        .map(|component| label(counterexample, component, joint))
        .collect();
    Ok(universal_reading(replay, &labels))
}

/// `μ_U` over the universal components' step `labels`; `None` when its
/// evaluation is refused or incomplete.
fn universal_reading(
    replay: &HyperReplay<'_, '_>,
    labels: &[StepLabel<'_>],
) -> Option<MatchReading> {
    let mut meter = Meter::new(replay.meter);
    replay
        .matcher
        .universal(replay.instance, labels, &mut meter)
        .ok()
}

/// `μ_E` over joint step `joint`, which reads every component's step.
fn matched_existentially(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    joint: usize,
) -> Option<MatchReading> {
    if !fsl_semantics::source::has_existential_match(replay.clause) {
        return Some(MatchReading::Holds);
    }
    let labels: Vec<StepLabel<'_>> = (0..counterexample.traces.len())
        .map(|component| label(counterexample, component, joint))
        .collect();
    let mut meter = Meter::new(replay.meter);
    replay
        .matcher
        .existential(replay.instance, &labels, &mut meter)
        .ok()
}

/// The states of joint position `joint`, one per trace variable.
fn states(executed: &[Vec<Position>], joint: usize) -> Result<Vec<&ModelSimState>, ReplayRefusal> {
    executed
        .iter()
        .map(|positions| {
            positions
                .get(joint)
                .map(|position| &position.state)
                .ok_or_else(|| fault("a-joint-position-is-in-every-trace"))
        })
        .collect()
}

/// The body's atoms on the re-executed lasso: component `c` at joint position
/// `p` reads its own position's state (FR-175 "Indexed atoms").
struct Reexecuted<'a> {
    letters: HyperAtoms<'a>,
    instance: &'a [ParameterBinding],
    executed: &'a [Vec<Position>],
}

impl TupleLetters for Reexecuted<'_> {
    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        _joint: TemporalPosition,
        components: &[ComponentPosition],
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let mut states: Vec<&ModelSimState> = Vec::with_capacity(components.len());
        for (component, read) in components.iter().enumerate() {
            let index = usize::try_from(read.position.index())
                .map_err(|_| LetterStop::Fault(fault_of("a-position-fits-usize")))?;
            let position = self
                .executed
                .get(component)
                .and_then(|positions| positions.get(index))
                .ok_or_else(|| LetterStop::Fault(fault_of("a-position-is-a-state")))?;
            states.push(&position.state);
        }
        self.letters
            .atom(atom, self.instance, &states, meter)
            .map_err(LetterStop::from)
    }
}

fn fault_of(invariant: &'static str) -> filament_semantic_value::catalog::InternalFault {
    filament_semantic_value::catalog::InternalFault::new("replay-hyper-trace-tuple", invariant)
}

fn runtime_invariant(cause: filament_semantic_value::catalog::CatalogCode) -> ReplayRefusal {
    ReplayRefusal::RuntimeInvariant(cause)
}

/// The checks `Lockstep` and `WitnessExhausted` share (FR-183 "Common"): the
/// universal traces close at `loop_entry`, `μ_U` holds at every joint step, the
/// loop's closing step included, and each trace is fair on its own loop.
/// `None` when an evaluation or an expansion completes no value.
fn universal_lasso(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    executed: &[Vec<Position>],
    loop_entry: u64,
) -> Result<Option<()>, ReplayRefusal> {
    let steps = counterexample.steps();
    let entry = usize::try_from(loop_entry).map_err(|_| fault("a-loop-entry-fits-usize"))?;
    for positions in executed {
        let (Some(at_entry), Some(last)) = (positions.get(entry), positions.last()) else {
            return Err(fault("a-trace-holds-its-loop-entry"));
        };
        if at_entry.state_key != last.state_key {
            return Err(refused(ModelTraceRefusal::LoopOpen { entry, steps }));
        }
    }
    for joint in 1..=steps {
        match matched(replay, counterexample, joint)? {
            Some(MatchReading::Holds) => {}
            Some(MatchReading::Refused {
                outcome: fsl_eval::simulation::model::ClauseOutcome::Allocation { requested, .. },
                ..
            }) => {
                return Err(crate::model_check::replay::native_construction(
                    fsl_eval::simulation::ExpansionStop::allocation(requested),
                ))
            }
            Some(MatchReading::RuntimeInvariant(cause)) => {
                return Err(runtime_invariant(cause));
            }
            Some(MatchReading::Fault(_)) => return Err(fault("the-match-evaluates")),
            Some(_) => {
                return Err(refused(ModelTraceRefusal::HyperUnmatched {
                    joint: u64::try_from(joint).unwrap_or(u64::MAX),
                }));
            }
            None => return Ok(None),
        }
    }
    for (component, trace) in counterexample.traces.iter().enumerate() {
        let Some(unfair) = unfair_trace(replay, component, trace, &executed[component], entry)?
        else {
            return Ok(None);
        };
        if unfair {
            return Err(refused(ModelTraceRefusal::HyperUnfair {
                variable: trace.variable.clone(),
            }));
        }
    }
    Ok(Some(()))
}

/// HP-2 (FR-183 "Lockstep"): the traces close at `loop_entry`, `μ_U` holds at
/// every joint step, each trace is fair on its own loop, and the body is
/// false on the tuple.
fn lockstep(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    executed: &[Vec<Position>],
    loop_entry: u64,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    if universal_lasso(replay, counterexample, executed, loop_entry)?.is_none() {
        return Ok(no_value());
    }
    let steps = counterexample.steps();
    let entry = usize::try_from(loop_entry).map_err(|_| fault("a-loop-entry-fits-usize"))?;
    let shape = ComponentTrace::Lasso {
        prefix: u64::try_from(entry).unwrap_or(u64::MAX),
        loop_len: u64::try_from(steps - entry).unwrap_or(u64::MAX),
    };
    let components = vec![shape; executed.len()];
    let mut letters = Reexecuted {
        letters: replay.letters,
        instance: replay.instance,
        executed,
    };
    let mut meter = Meter::new(replay.meter).with_cancel(replay.cancel.clone());
    let outcome = evaluate_tuple(
        &replay.evaluator_clause,
        &components,
        &mut letters,
        &mut meter,
    )
    .map_err(|refusal| match refusal {
        refusal @ fsl_eval::temporal::TemporalRefusal::NativeConstruction(_) => {
            ReplayRefusal::ObservedTemporalRefusal(refusal)
        }
        _ => fault("the-evaluator-reads-the-lasso"),
    })?;
    Ok(match outcome {
        TemporalOutcome::Violated { at } => ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: Some(at.index()),
        },
        TemporalOutcome::Incomplete(_) | TemporalOutcome::WindowLimitReached(_) => no_value(),
        other => ModelTraceObservation::Inconclusive(disagreement(other.category())),
    })
}

/// HP-3 (FR-183 "WitnessExhausted"): the universal traces are checked as a
/// lasso, then the witness sets `X_0` to `X_position` are recomputed along
/// them by the witness product (FR-177's rule, under `max_witness_set`). The
/// counterexample reproduces when `X_position` is empty and every earlier set
/// is not.
#[implements("FR-183-AC-1", "FR-183-AC-4")]
fn witness_exhausted(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    executed: &[Vec<Position>],
    loop_entry: u64,
    position: u64,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    if universal_lasso(replay, counterexample, executed, loop_entry)?.is_none() {
        return Ok(no_value());
    }
    let evaluator_clause = &replay.evaluator_clause;
    let mut product = match WitnessProduct::new(WitnessInputs {
        systems: replay.systems.clone(),
        universal: evaluator_clause
            .quantifiers()
            .iter()
            .filter(|quantifier| {
                quantifier.kind() == filament_checked::model::hyper::QuantifierKind::Forall
            })
            .count(),
        instance: replay.instance,
        body: evaluator_clause.formula(),
        profile: evaluator_clause.profile(),
        letters: replay.letters,
        universal_match: has_universal_match(evaluator_clause).then_some(replay.matcher),
        existential_match: has_existential_match(evaluator_clause).then_some(replay.matcher),
        max_automaton_states: u64::MAX,
        max_witness_set: replay.max_witness_set,
        meter: replay.meter,
        work_admission: admission,
        cancel: replay.cancel,
    }) {
        Ok(product) => product,
        Err(
            fsl_eval::automaton::AutomatonError::Work { .. }
            | fsl_eval::automaton::AutomatonError::Cancelled(_),
        ) => return Ok(no_value()),
        Err(_) => return Err(fault("the-recompiled-body-translates")),
    };
    if product.start().is_err() {
        return halted(replay, &product);
    }
    // The product's state at joint position 0 is the one whose components are
    // the traces' initial states.
    let steps = counterexample.steps();
    let entry = usize::try_from(loop_entry).map_err(|_| fault("a-loop-entry-fits-usize"))?;
    let lasso = Unrolled {
        entry,
        loop_len: steps - entry,
        steps,
    };
    let at = |state: &HyperState, joint: usize| -> Result<bool, ReplayRefusal> {
        for (component, model) in state.components.iter().enumerate() {
            let state_key = state_key_of(replay.systems[component], model)?;
            if executed[component][lasso.state(joint)].state_key != state_key {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let mut current = None;
    for state in product.initial() {
        if at(&state, 0)? {
            current = Some(state);
            break;
        }
    }
    let mut current = current.ok_or_else(|| fault("a-trace-starts-at-an-initial-product-state"))?;
    let position = usize::try_from(position).map_err(|_| fault("a-position-fits-usize"))?;
    for joint in 0..=position {
        if joint > 0 {
            let step = HyperTransition(
                counterexample
                    .traces
                    .iter()
                    .map(|trace| match &trace.steps[lasso.step(joint)] {
                        HyperStep::Model(step) => ComponentStep::Model(step.transition.clone()),
                        HyperStep::TerminalStutter => ComponentStep::Stutter,
                    })
                    .collect(),
            );
            let Ok(expansion) = product.successors(&current) else {
                return halted(replay, &product);
            };
            // A finding says the expansion dropped a member, or could not tell
            // whether it did: the set that follows is not the one the engine
            // computed, so nothing is reproduced (FR-177).
            if expansion.findings.iter().any(drops_a_member) {
                return Ok(no_value());
            }
            let mut next = None;
            for (taken, state) in expansion.successors {
                if taken == step
                    && matches!(state.property, Property::Witnesses(_))
                    && at(&state, joint)?
                {
                    next = Some(state);
                    break;
                }
            }
            current = next.ok_or_else(|| fault("a-matched-step-is-a-product-successor"))?;
        }
        let Property::Witnesses(set) = &current.property else {
            return Ok(ModelTraceObservation::Inconclusive(disagreement(
                Category::Violation,
            )));
        };
        if set.is_empty() {
            return Ok(if joint == position {
                ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    trace_position: Some(counterexample.trace_position),
                }
            } else {
                ModelTraceObservation::Inconclusive(disagreement(Category::Success))
            });
        }
    }
    Ok(ModelTraceObservation::Inconclusive(disagreement(
        Category::Success,
    )))
}

/// A lasso of `steps` steps re-entering at `entry`, read past its last step
/// by going around the loop: the engine's canonical rotation can leave a
/// counterexample fewer steps than its joint position (FR-177).
struct Unrolled {
    entry: usize,
    loop_len: usize,
    steps: usize,
}

impl Unrolled {
    /// The state index of joint position `joint`.
    fn state(&self, joint: usize) -> usize {
        if joint <= self.steps {
            joint
        } else {
            self.entry + (joint - self.entry) % self.loop_len
        }
    }

    /// The index in a trace's steps of the step into joint position `joint`,
    /// which is `1` or more.
    fn step(&self, joint: usize) -> usize {
        let from = joint - 1;
        if from < self.steps {
            from
        } else {
            self.entry + (from - self.entry) % self.loop_len
        }
    }
}

/// Whether `finding` of a witness-product expansion says a member of a
/// witness set was dropped or could not be told to be kept: an undefined or
/// refused contract, an undefined or refused `μ`.
fn drops_a_member(finding: &HyperFinding) -> bool {
    match finding {
        HyperFinding::Contract { finding, .. } => {
            finding.undefined_contract().is_some() || finding.is_refused_contract()
        }
        HyperFinding::Enabled { .. } => false,
        HyperFinding::MatchUndefined { .. }
        | HyperFinding::MatchRefused
        | HyperFinding::ExistentialMatchUndefined { .. }
        | HyperFinding::MemberContract
        | HyperFinding::MemberUndefined { .. } => true,
    }
}

/// The replay of a witness product that halted: a set that would pass
/// `max_witness_set` stops it at that limit and states the count it reached
/// (FR-183, FR-184), any other halt completes no value.
#[implements("FR-090-AC-27")]
#[implements("FR-255-AC-1")]
fn halted(
    replay: &HyperReplay<'_, '_>,
    product: &WitnessProduct<'_, '_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    witness_halt_result(product.take_halt(), replay.max_witness_set)
}

#[implements("FR-255-AC-1")]
fn witness_halt_result(
    halt: Option<HyperProductHalt>,
    max_witness_set: u64,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    match halt {
        Some(HyperProductHalt::Atom(AtomStop::FamilyIncomplete(cause)))
        | Some(HyperProductHalt::ConstraintFamilyIncomplete(cause)) => {
            Ok(ModelTraceObservation::FamilyIncomplete(*cause))
        }
        Some(HyperProductHalt::WitnessSet(count)) => Ok(ModelTraceObservation::Stopped {
            reached: ReachedLimit {
                limit: ModelCheckLimit::MaxWitnessSet,
                value: max_witness_set,
            },
            count: Some(count),
        }),
        Some(HyperProductHalt::Work(value)) => Ok(ModelTraceObservation::Stopped {
            reached: ReachedLimit {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits,
                },
                value,
            },
            count: None,
        }),
        Some(HyperProductHalt::Retained(limit)) => Ok(ModelTraceObservation::Stopped {
            reached: ReachedLimit {
                limit: ModelCheckLimit::AnalysisRetainedBytes,
                value: limit,
            },
            count: None,
        }),
        Some(HyperProductHalt::Encoding(error)) => Err(refused(ModelTraceRefusal::Identity(error))),
        Some(HyperProductHalt::RuntimeInvariant(cause)) => Err(runtime_invariant(cause)),
        Some(HyperProductHalt::Fault(_) | HyperProductHalt::Atom(AtomStop::Fault(_))) => {
            Err(fault("the-witness-product-expands"))
        }
        Some(_) => Ok(no_value()),
        None => Err(fault("a-halted-product-recorded-its-halt")),
    }
}

/// Whether trace `component` is unfair under its variable's own fairness set
/// on its loop from `entry` (ADR-023 HM-1); `None` when an expansion stops.
fn unfair_trace(
    replay: &HyperReplay<'_, '_>,
    component: usize,
    trace: &HyperTrace,
    positions: &[Position],
    entry: usize,
) -> Result<Option<bool>, ReplayRefusal> {
    let system = replay.systems[component];
    let fairness = &replay.clause.quantifiers()[component].fairness();
    let mut states = Vec::new();
    let mut stutters = 0;
    for (index, step) in trace.steps.iter().enumerate().skip(entry) {
        match step {
            HyperStep::TerminalStutter => stutters += 1,
            HyperStep::Model(ModelStep { transition, .. }) => {
                let Ok(expansion) = expand(system, &positions[index].state)? else {
                    return Ok(None);
                };
                states.push(LoopState {
                    position: index - entry,
                    enabled: expansion
                        .successors
                        .into_iter()
                        .map(|(transition, _)| transition)
                        .collect(),
                    taken: Some(transition.clone()),
                });
            }
        }
    }
    // A terminal component stutters from its terminal state on, so its loop
    // is all stutter; a loop mixing the two does not close on a state that
    // both enables a step and does not.
    if stutters != 0 && !states.is_empty() {
        return Err(refused(ModelTraceRefusal::StutterNotTerminal {
            position: entry,
        }));
    }
    let lasso = Lasso {
        entry,
        terminal_stutter: stutters != 0,
        terminal_stutter_delay: None,
    };
    Ok(Some(
        unfair_constraint(system, &states, lasso, fairness)?.is_some(),
    ))
}

/// An expression with no value, as the replay found it.
struct Found {
    position: usize,
    locus: HyperLocus,
    components: Vec<usize>,
    transition: Option<ModelTransition>,
    cause: UndefinedCause,
}

/// FR-183 "Undefined evaluation": the first expression with no value along
/// the paths, at the joint positions in EN-1's reading order.
fn undefined(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    executed: &[Vec<Position>],
    claimed: &HyperUndefined,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let steps = counterexample.steps();
    let automaton = translate_negation(
        replay.evaluator_clause.formula(),
        replay.evaluator_clause.profile(),
        u64::MAX,
    )
    .map_err(|_| fault("the-recompiled-body-translates"))?;
    let mut found = None;
    'positions: for joint in 0..=steps {
        if joint >= 1 {
            match matched(replay, counterexample, joint)? {
                Some(MatchReading::Holds) => {}
                Some(MatchReading::Undefined { conjunct, cause }) => {
                    found = Some(Found {
                        position: joint,
                        locus: HyperLocus::Match { conjunct },
                        components: (0..executed.len()).collect(),
                        transition: None,
                        cause,
                    });
                    break 'positions;
                }
                Some(MatchReading::Fails) => {
                    return Err(refused(ModelTraceRefusal::HyperUnmatched {
                        joint: u64::try_from(joint).unwrap_or(u64::MAX),
                    }));
                }
                Some(MatchReading::Refused {
                    outcome:
                        fsl_eval::simulation::model::ClauseOutcome::Allocation { requested, .. },
                    ..
                }) => {
                    return Err(crate::model_check::replay::native_construction(
                        fsl_eval::simulation::ExpansionStop::allocation(requested),
                    ))
                }
                Some(MatchReading::RuntimeInvariant(cause)) => {
                    return Err(runtime_invariant(cause));
                }
                Some(MatchReading::Fault(_)) => return Err(fault("the-match-evaluates")),
                Some(MatchReading::Refused { .. }) | None => return Ok(no_value()),
            }
            match matched_existentially(replay, counterexample, joint) {
                Some(MatchReading::Holds) => {}
                Some(MatchReading::Undefined { conjunct, cause }) => {
                    found = Some(Found {
                        position: joint,
                        locus: HyperLocus::ExistentialMatch { conjunct },
                        components: (0..executed.len()).collect(),
                        transition: None,
                        cause,
                    });
                    break 'positions;
                }
                // The path is one member's: a step `μ_E` rejects is not one
                // it took.
                Some(MatchReading::Fails) => {
                    return Ok(ModelTraceObservation::Inconclusive(disagreement(
                        Category::Success,
                    )));
                }
                Some(MatchReading::Refused {
                    outcome:
                        fsl_eval::simulation::model::ClauseOutcome::Allocation { requested, .. },
                    ..
                }) => {
                    return Err(crate::model_check::replay::native_construction(
                        fsl_eval::simulation::ExpansionStop::allocation(requested),
                    ))
                }
                Some(MatchReading::RuntimeInvariant(cause)) => {
                    return Err(runtime_invariant(cause));
                }
                Some(MatchReading::Fault(_)) => return Err(fault("the-match-evaluates")),
                Some(MatchReading::Refused { .. }) | None => return Ok(no_value()),
            }
        }
        let at = states(executed, joint)?;
        for atom in automaton.atoms() {
            let mut meter = Meter::new(replay.meter);
            match replay.letters.atom(*atom, replay.instance, &at, &mut meter) {
                Ok(AtomReading::Undefined(cause)) => {
                    found = Some(Found {
                        position: joint,
                        locus: HyperLocus::Atom(
                            filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                atom.index(),
                            ),
                        ),
                        components: (0..executed.len()).collect(),
                        transition: None,
                        cause,
                    });
                    break 'positions;
                }
                Ok(AtomReading::True | AtomReading::False) => {}
                Err(_) => return Ok(no_value()),
            }
        }
        for (component, system) in replay.systems.iter().enumerate() {
            let Ok(expansion) = expand(*system, &executed[component][joint].state)? else {
                return Ok(no_value());
            };
            if let Some(undefined) = expansion
                .findings
                .iter()
                .find_map(fsl_eval::simulation::model::ModelFinding::undefined_contract)
            {
                found = Some(Found {
                    position: joint,
                    locus: HyperLocus::Contract(undefined.clause),
                    components: vec![component],
                    transition: undefined.guard_of,
                    cause: undefined.cause,
                });
                break 'positions;
            }
        }
    }
    let Some(found) = found else {
        return Ok(ModelTraceObservation::Inconclusive(disagreement(
            Category::Success,
        )));
    };
    let evaluated = evaluated(replay, executed, &found)?;
    Ok(if evaluated == *claimed {
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::HyperUndefined(evaluated),
            trace_position: Some(claimed.position),
        }
    } else {
        ModelTraceObservation::Inconclusive(disagreement(Category::Violation))
    })
}

/// FR-183 "Undefined evaluation" over a tuple of closed finite executions of
/// an event-position clause (ADR-023 HV-8): the executions, of any lengths,
/// are re-executed and read for the first expression with no value by the
/// replay's own reading ([`first_closed_undefined`]), and its evaluation must
/// be the claimed one.
#[implements("FR-173-AC-7")]
fn closed_undefined(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
    claimed: &HyperUndefined,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let clause = replay.clause;
    about_clause(replay, counterexample, clause.quantifiers().len())?;
    let aligned = !clause.align_skip().is_empty();
    if counterexample
        .traces
        .iter()
        .any(|trace| trace.marks.is_empty() == aligned && !trace.steps.is_empty())
    {
        return Err(shape_error(
            "marks its steps other than as the clause's `align skip` list does: every step of an aligned clause and none of any other",
        ));
    }
    let visible = if aligned {
        visible_steps(replay, counterexample)?
    } else {
        Vec::new()
    };
    let Some(executed) = execute(replay, counterexample)? else {
        return Ok(no_value());
    };
    let mut executions = Vec::with_capacity(executed.len());
    for (component, (trace, positions)) in counterexample.traces.iter().zip(&executed).enumerate() {
        let mut steps = Vec::with_capacity(trace.steps.len());
        for (index, step) in trace.steps.iter().enumerate() {
            match step {
                HyperStep::Model(step) => steps.push(ClosedStep {
                    transition: step.transition.clone(),
                    post_state: step.post_state.clone(),
                    skipped: aligned
                        && visible
                            .get(component)
                            .is_some_and(|taken| !taken.contains(&index)),
                }),
                HyperStep::TerminalStutter => {
                    return Err(shape_error(
                        "holds a stutter step in a closed finite trace, which a terminal state does not extend",
                    ));
                }
            }
        }
        executions.push(ClosedExecution {
            initial: usize::try_from(trace.initial).unwrap_or(usize::MAX),
            states: positions
                .iter()
                .map(|position| position.state.clone())
                .collect(),
            steps,
        });
    }
    let inputs = ClosedInputs {
        clause: &replay.evaluator_clause,
        instance: replay.instance,
        letters: replay.letters,
        matcher: replay.matcher,
        meter: replay.meter,
        cancel: replay.cancel,
    };
    let tuple: Vec<&ClosedExecution> = executions.iter().collect();
    let Some(found) = first_closed_undefined(&inputs, &replay.systems, &tuple)? else {
        return Ok(ModelTraceObservation::Inconclusive(disagreement(
            Category::Success,
        )));
    };
    let found = match found {
        ClosedFirst::Undefined(found) => *found,
        ClosedFirst::Unmatched => {
            return Err(refused(ModelTraceRefusal::HyperUnmatched {
                joint: counterexample.trace_position,
            }));
        }
        ClosedFirst::NoValue => return Ok(no_value()),
        ClosedFirst::Meter(limit, cancelled) => {
            return closed_meter_stop(inputs.meter, limit, cancelled);
        }
        ClosedFirst::FamilyIncomplete(cause) => {
            return Ok(ModelTraceObservation::FamilyIncomplete(*cause));
        }
        ClosedFirst::FamilyIncompleteShared(cause) => {
            return Ok(ModelTraceObservation::FamilyIncompleteShared(cause));
        }
    };
    let quantifiers = clause.quantifiers();
    let mut state_keys = Vec::with_capacity(found.components.len());
    let mut variables = Vec::with_capacity(found.components.len());
    for component in &found.components {
        let (Some(execution), Some(system), Some(quantifier)) = (
            executions.get(*component),
            replay.systems.get(*component),
            quantifiers.get(*component),
        ) else {
            return Err(fault("an-undefined-component-is-traced"));
        };
        let Some(key) = closed_found_key(system, replay.identity, aligned, execution, &found)?
        else {
            return Err(fault("an-undefined-position-is-a-state"));
        };
        state_keys.push(key);
        variables.push((
            quantifier.variable().to_owned(),
            quantifier.model_alias().to_owned(),
        ));
    }
    let evaluated = HyperUndefined {
        state_keys,
        variables,
        ..found.undefined
    };
    Ok(if evaluated == *claimed {
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::HyperUndefined(evaluated),
            trace_position: Some(claimed.position),
        }
    } else {
        ModelTraceObservation::Inconclusive(disagreement(Category::Violation))
    })
}

/// The first expression with no value the replay reads over a tuple of
/// closed executions (ADR-023 HV-8), with the state it was read at.
struct ClosedFound {
    /// The evaluation as the payload spells it, its state keys and variables
    /// not yet read.
    undefined: HyperUndefined,
    /// The components whose states it reads.
    components: Vec<usize>,
    /// The index among all of an execution's states, skipped steps included,
    /// of the state a contract conjunction was read at; `None` for a `match`
    /// or an atom, which read the visible positions.
    state: Option<usize>,
}

/// What the replay's own closed reading settles when it finds something.
enum ClosedFirst {
    /// The first expression with no value.
    Undefined(Box<ClosedFound>),
    /// `μ` is false at a joint step: the tuple is outside the clause's scope.
    Unmatched,
    /// The reading stopped before it found a value.
    NoValue,
    /// The caller's evaluation meter stopped the reading.
    Meter(LimitKind, Option<CancelCause>),
    /// A semantic family incomplete result.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// A semantic family incomplete result retained in its original Arc.
    FamilyIncompleteShared(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
}

/// FR-183 "Undefined evaluation" over closed executions, re-derived by the
/// replay (FR-1051: the producer reads the first finding with its own code):
/// at each joint position in increasing order the `match` over the step
/// entering it, then the body's atoms, then the contract conjunctions of the
/// states it holds, by component and then by state (ADR-018 UE-4, UE-6;
/// FR-177). The `match` and atoms are read by the S-5 closed tuple judgement;
/// a contract conjunction at a position before the one that judgement names is
/// read first. An `align skip` clause reads its contract conjunctions on the
/// unprojected states, each at the visible position it follows. `None` when
/// every expression the tuple reads has a value.
///
/// # Errors
///
/// [`ReplayRefusal`] when the evaluation faults or a state's expansion fails
/// internally.
#[implements("FR-173-AC-7")]
#[implements("FR-262-AC-14")]
fn first_closed_undefined(
    inputs: &ClosedInputs<'_>,
    systems: &[&ModelSystem<'_>],
    executions: &[&ClosedExecution],
) -> Result<Option<ClosedFirst>, ReplayRefusal> {
    let judged = match judge_closed_tuple(inputs, executions) {
        ClosedVerdict::NativeConstruction(original) => {
            return Err(ReplayRefusal::ObservedTemporalRefusal(
                fsl_eval::temporal::TemporalRefusal::NativeConstruction(original),
            ));
        }
        ClosedVerdict::Undefined(found) => Some(ClosedFound {
            // The state keys and variables are read once the components'
            // states are known.
            undefined: HyperUndefined {
                position: found.position,
                state_keys: Vec::new(),
                variables: Vec::new(),
                locus: found.locus.into(),
                transition: found.transition,
                cause: found.cause,
            },
            components: found.components,
            state: found.state,
        }),
        ClosedVerdict::UniversalUnmatched | ClosedVerdict::ExistentialUnmatched => {
            return Ok(Some(ClosedFirst::Unmatched));
        }
        ClosedVerdict::Fault(_) => return Err(fault("the-closed-tuple-evaluates")),
        ClosedVerdict::RuntimeInvariant(cause) => return Err(runtime_invariant(cause)),
        ClosedVerdict::MatchUndetermined { .. } => {
            return Ok(Some(ClosedFirst::NoValue));
        }
        ClosedVerdict::Incomplete {
            limit, cancelled, ..
        } => {
            return Ok(Some(ClosedFirst::Meter(limit, cancelled)));
        }
        ClosedVerdict::FamilyIncomplete(cause) => {
            return Ok(Some(ClosedFirst::FamilyIncomplete(cause)));
        }
        ClosedVerdict::FamilyIncompleteShared(cause) => {
            return Ok(Some(ClosedFirst::FamilyIncompleteShared(cause)));
        }
        ClosedVerdict::Holds | ClosedVerdict::Violated { .. } => None,
    };
    let evaluator_clause = inputs.clause;
    let Some(depth) = closed_horizon(evaluator_clause.formula()) else {
        return Err(fault("the-closed-tuple-evaluates"));
    };
    let limit = judged
        .as_ref()
        .map_or(depth, |found| found.undefined.position.min(depth));
    let visible: Vec<Vec<u64>> = executions
        .iter()
        .map(|execution| {
            let mut at = 0_u64;
            let mut positions = vec![at];
            for step in &execution.steps {
                at += u64::from(!step.skipped);
                positions.push(at);
            }
            positions
        })
        .collect();
    for position in 0..limit {
        let mut any = false;
        for (component, execution) in executions.iter().enumerate() {
            for (index, state) in execution.states.iter().enumerate() {
                match visible[component].get(index) {
                    Some(at) if *at == position => {}
                    Some(at) if *at > position => break,
                    _ => continue,
                }
                any = true;
                let Some(system) = systems.get(component) else {
                    return Err(fault("the-closed-tuple-evaluates"));
                };
                let Ok(expansion) = expand(*system, state)? else {
                    return Ok(Some(ClosedFirst::NoValue));
                };
                if let Some(contract) = expansion
                    .findings
                    .iter()
                    .find_map(fsl_eval::simulation::model::ModelFinding::undefined_contract)
                {
                    return Ok(Some(ClosedFirst::Undefined(Box::new(ClosedFound {
                        undefined: HyperUndefined {
                            position,
                            state_keys: Vec::new(),
                            variables: Vec::new(),
                            locus: HyperLocus::Contract(contract.clause),
                            transition: contract.guard_of,
                            cause: contract.cause,
                        },
                        components: vec![component],
                        state: Some(index),
                    }))));
                }
            }
        }
        if !any {
            break;
        }
    }
    Ok(judged.map(|found| ClosedFirst::Undefined(Box::new(found))))
}

/// The state key of the state `found` names in `execution`, re-derived by the
/// replay (FR-1051): a contract conjunction's own unprojected state, otherwise
/// the state at the joint position, read over the visible positions of an
/// `align skip` clause (ADR-023 PA-2): position 0 is the initial state and
/// each visible step enters the next. `None` when the execution has no such
/// state.
///
/// # Errors
///
/// [`ReplayRefusal`] when the state has no canonical key.
#[implements("FR-173-AC-7")]
#[implements("FR-255-AC-1")]
fn closed_found_key(
    system: &ModelSystem<'_>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    aligned: bool,
    execution: &ClosedExecution,
    found: &ClosedFound,
) -> Result<Option<fsl_eval::simulation::StateKey>, ReplayRefusal> {
    let index = match found.state {
        Some(index) => Some(index),
        None => {
            let Ok(position) = usize::try_from(found.undefined.position) else {
                return Ok(None);
            };
            if aligned {
                std::iter::once(0)
                    .chain(
                        execution
                            .steps
                            .iter()
                            .enumerate()
                            .filter(|(_, step)| !step.skipped)
                            .map(|(at, _)| at + 1),
                    )
                    .nth(position)
            } else {
                Some(position)
            }
        }
    };
    let Some(state) = index.and_then(|index| execution.states.get(index)) else {
        return Ok(None);
    };
    system
        .state_key(state, identity)
        .map(|(_, key)| Some(key))
        .map_err(|error| refused(ModelTraceRefusal::Identity(error)))
}

/// `found` as the payload spells it: the joint position, the state keys of the
/// named components' states there and their variables with aliases.
fn evaluated(
    replay: &HyperReplay<'_, '_>,
    executed: &[Vec<Position>],
    found: &Found,
) -> Result<HyperUndefined, ReplayRefusal> {
    let quantifiers = replay.clause.quantifiers();
    let mut state_keys: Vec<fsl_eval::simulation::StateKey> = Vec::new();
    let mut variables = Vec::new();
    for component in &found.components {
        state_keys.push(executed[*component][found.position].state_key.clone());
        let quantifier = &quantifiers[*component];
        variables.push((
            quantifier.variable().to_owned(),
            quantifier.model_alias().to_owned(),
        ));
    }
    Ok(HyperUndefined {
        position: u64::try_from(found.position).map_err(|_| fault("a-position-fits-u64"))?,
        state_keys,
        variables,
        locus: found.locus.clone(),
        transition: found.transition.clone(),
        cause: found.cause.clone(),
    })
}

/// HP-6 (FR-183 "Projected"): the marks agree with the `align skip` list, the
/// visible counts are equal and `μ_U` holds at every joint visible step; the
/// body is then read three-valued over the joint projected prefix, and a bad
/// prefix reproduces.
fn projected(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    if replay.clause.form() != Some(HyperForm::ProjectionAligned) {
        return Err(shape_error(
            "is of a clause that is not a projection-aligned hyperproperty",
        ));
    }
    if replay.clause.profile()
        == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
    {
        return Err(shape_error(
            "is a projected counterexample, which stutter-extends a terminal state, of an event-position clause, whose counterexamples are closed",
        ));
    }
    about_clause(replay, counterexample, replay.clause.quantifiers().len())?;
    let visible = visible_steps(replay, counterexample)?;
    let projected = visible.first().map_or(0, Vec::len);
    if visible.iter().any(|steps| steps.len() != projected) {
        return Err(shape_error(UNEQUAL_VISIBLE));
    }
    if counterexample.trace_position != u64::try_from(projected).unwrap_or(u64::MAX) {
        return Err(shape_error(POSITION_NOT_VISIBLE));
    }
    let Some(executed) = execute(replay, counterexample)? else {
        return Ok(no_value());
    };
    for joint in 1..=projected {
        let labels: Vec<StepLabel<'_>> =
            (0..fsl_semantics::source::hyper_universals(replay.clause))
                .map(|component| {
                    match &counterexample.traces[component].steps[visible[component][joint - 1]] {
                        HyperStep::Model(step) => StepLabel::Operation(&step.transition),
                        HyperStep::TerminalStutter => StepLabel::Stutter,
                    }
                })
                .collect();
        let reading = if !fsl_semantics::source::has_universal_match(replay.clause) {
            Some(MatchReading::Holds)
        } else {
            universal_reading(replay, &labels)
        };
        match reading {
            Some(MatchReading::Holds) => {}
            Some(MatchReading::Refused {
                outcome: fsl_eval::simulation::model::ClauseOutcome::Allocation { requested, .. },
                ..
            }) => {
                return Err(crate::model_check::replay::native_construction(
                    fsl_eval::simulation::ExpansionStop::allocation(requested),
                ))
            }
            Some(MatchReading::RuntimeInvariant(cause)) => {
                return Err(runtime_invariant(cause));
            }
            Some(MatchReading::Fault(_)) => return Err(fault("the-match-evaluates")),
            Some(_) => {
                return Err(refused(ModelTraceRefusal::HyperUnmatched {
                    joint: u64::try_from(joint).unwrap_or(u64::MAX),
                }));
            }
            None => return Ok(no_value()),
        }
    }
    // Projected position 0 is a trace's initial state; position `j` is the
    // state its `j`-th visible step enters.
    let entered: Vec<Vec<usize>> = visible
        .iter()
        .map(|steps| {
            std::iter::once(0)
                .chain(steps.iter().map(|step| step + 1))
                .collect()
        })
        .collect();
    let evaluate = |len: usize| -> Result<TemporalOutcome, ReplayRefusal> {
        let mut letters = ProjectedLetters {
            letters: replay.letters,
            instance: replay.instance,
            executed: &executed,
            entered: &entered,
        };
        let mut meter = Meter::new(replay.meter).with_cancel(replay.cancel.clone());
        evaluate_projected_prefix(
            &replay.evaluator_clause,
            u64::try_from(len).unwrap_or(u64::MAX),
            &mut letters,
            &mut meter,
        )
        .map_err(|refusal| match refusal {
            refusal @ fsl_eval::temporal::TemporalRefusal::NativeConstruction(_) => {
                ReplayRefusal::ObservedTemporalRefusal(refusal)
            }
            _ => fault("the-evaluator-reads-the-projected-prefix"),
        })
    };
    let longest = projected + 1;
    // FR-183 and ADR-023 PA-7 differ on the kind of an inconclusive projected
    // replay (`Verdicts` or `ReplayParity`); this follows FR-183 (QSL-1044).
    match evaluate(longest)? {
        TemporalOutcome::Violated { .. } => {}
        TemporalOutcome::Incomplete(_) | TemporalOutcome::WindowLimitReached(_) => {
            return Ok(no_value());
        }
        other => {
            return Ok(ModelTraceObservation::Inconclusive(disagreement(
                other.category(),
            )));
        }
    }
    // A bad prefix stays bad as it grows, so the shortest one is found by
    // bisection: `low` is not known to be bad, `high` is. The replay reports
    // the position that fixes the `false`, as the lockstep replay does, not the
    // position the payload names.
    let (mut low, mut high) = (0, longest);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        match evaluate(middle)? {
            TemporalOutcome::Violated { .. } => high = middle,
            TemporalOutcome::Incomplete(_) | TemporalOutcome::WindowLimitReached(_) => {
                return Ok(no_value());
            }
            _ => low = middle,
        }
    }
    Ok(ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Truth(false),
        trace_position: Some(u64::try_from(high - 1).unwrap_or(u64::MAX)),
    })
}

/// The indices of each trace's visible steps, after checking that each
/// skipped mark names an operation of the clause's `align skip` list in its
/// trace's subject and each visible mark one that is not. A projected path
/// holds no stutter step (FR-178).
fn visible_steps(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
) -> Result<Vec<Vec<usize>>, ReplayRefusal> {
    let mut visible = Vec::with_capacity(counterexample.traces.len());
    for (trace, system) in counterexample.traces.iter().zip(&replay.systems) {
        let listed: BTreeSet<&str> = replay
            .clause
            .align_skip()
            .iter()
            .filter_map(|key| {
                system.operation_text_of(&filament_checked::model::operation::OperationKey {
                    declaring: key.declaring.clone(),
                    operation: key.operation.clone(),
                })
            })
            .collect();
        let mut steps = Vec::new();
        for (index, (step, mark)) in trace.steps.iter().zip(&trace.marks).enumerate() {
            let HyperStep::Model(step) = step else {
                return Err(shape_error(
                    "holds a terminal stutter step in a projected path",
                ));
            };
            let skipped = listed.contains(step.transition.operation());
            match (mark, skipped) {
                (StepMark::Skipped, true) => {}
                (StepMark::Visible, false) => steps.push(index),
                (StepMark::Skipped, false) => return Err(shape_error(SKIPPED_NOT_LISTED)),
                (StepMark::Visible, true) => return Err(shape_error(VISIBLE_LISTED)),
            }
        }
        visible.push(steps);
    }
    Ok(visible)
}

/// The body's atoms on the joint projected prefix: component `c` at projected
/// position `p` reads the state its `p`-th visible step entered, which is
/// `entered[c][p]` of its re-executed positions (FR-178 "Projection").
struct ProjectedLetters<'a> {
    letters: HyperAtoms<'a>,
    instance: &'a [ParameterBinding],
    executed: &'a [Vec<Position>],
    entered: &'a [Vec<usize>],
}

impl TupleLetters for ProjectedLetters<'_> {
    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        _joint: TemporalPosition,
        components: &[ComponentPosition],
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let mut states: Vec<&ModelSimState> = Vec::with_capacity(components.len());
        for (component, read) in components.iter().enumerate() {
            let projected = usize::try_from(read.position.index())
                .map_err(|_| LetterStop::Fault(fault_of("a-position-fits-usize")))?;
            let position = self
                .entered
                .get(component)
                .and_then(|entered| entered.get(projected))
                .and_then(|index| self.executed.get(component)?.get(*index))
                .ok_or_else(|| LetterStop::Fault(fault_of("a-projected-position-is-a-state")))?;
            states.push(&position.state);
        }
        self.letters
            .atom(atom, self.instance, &states, meter)
            .map_err(LetterStop::from)
    }
}

/// Event-position HP-2 and HP-3 (FR-173 "Event-position form"): each trace is
/// re-executed and found closed, a terminal state ending it or its steps
/// covering the body's horizon, and the verdict is recomputed by the code the
/// engine runs. HP-2 reproduces when the body is false on the matched tuple;
/// HP-3 when no closed execution tuple of the existential variables is
/// matched with the body holding.
#[implements("FR-262-AC-14")]
fn closed(
    replay: &HyperReplay<'_, '_>,
    counterexample: &HyperCounterexample,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let clause = replay.clause;
    let exists = match clause.form() {
        Some(HyperForm::Universal | HyperForm::ProjectionAligned) => false,
        Some(HyperForm::ForallExistsSafety) => true,
        _ => {
            return Err(shape_error(
                "is of a clause that is not an event-position universal, projection-aligned or forall-exists safety hyperproperty",
            ));
        }
    };
    if clause.profile()
        != filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
    {
        return Err(shape_error(
            "is of a clause that is not read under the event-position profile",
        ));
    }
    let traced = if exists {
        fsl_semantics::source::hyper_universals(clause)
    } else {
        clause.quantifiers().len()
    };
    about_clause(replay, counterexample, traced)?;
    let Some(horizon) = closed_horizon(replay.evaluator_clause.formula()) else {
        return Err(fault("a-body-has-a-horizon"));
    };
    let aligned = !clause.align_skip().is_empty();
    if counterexample
        .traces
        .iter()
        .any(|trace| trace.marks.is_empty() == aligned && !trace.steps.is_empty())
    {
        return Err(shape_error(
            "marks its steps other than as the clause's `align skip` list does: every step of an aligned clause and none of any other",
        ));
    }
    let visible = if aligned {
        visible_steps(replay, counterexample)?
    } else {
        Vec::new()
    };
    let Some(executed) = execute(replay, counterexample)? else {
        return Ok(no_value());
    };
    let mut executions = Vec::with_capacity(executed.len());
    for (component, ((trace, positions), system)) in counterexample
        .traces
        .iter()
        .zip(&executed)
        .zip(&replay.systems)
        .enumerate()
    {
        let mut steps = Vec::with_capacity(trace.steps.len());
        for (index, step) in trace.steps.iter().enumerate() {
            match step {
                HyperStep::Model(step) => steps.push(ClosedStep {
                    transition: step.transition.clone(),
                    post_state: step.post_state.clone(),
                    skipped: aligned
                        && visible
                            .get(component)
                            .is_some_and(|taken| !taken.contains(&index)),
                }),
                HyperStep::TerminalStutter => {
                    return Err(shape_error(
                        "holds a stutter step in a closed finite trace, which a terminal state does not extend",
                    ));
                }
            }
        }
        let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let taken =
            u64::try_from(steps.iter().filter(|step| !step.skipped).count()).unwrap_or(u64::MAX);
        // A trace that covers the horizon ends at its last visible step; steps
        // after it are not read (FR-173 "Event-position form").
        let covers = taken == horizon && steps.last().is_none_or(|step| !step.skipped);
        if taken > horizon || (taken == horizon && !covers) {
            return Err(shape_error(
                "holds a trace past the body's horizon, which a closed finite trace does not read",
            ));
        }
        if !covers {
            let Ok(expansion) = expand(*system, &last.state)? else {
                return Ok(no_value());
            };
            if !expansion.successors.is_empty() {
                return Err(shape_error(
                    "holds a trace that neither ends at a terminal state nor covers the body's horizon",
                ));
            }
        }
        executions.push(ClosedExecution {
            initial: usize::try_from(trace.initial).unwrap_or(usize::MAX),
            states: positions
                .iter()
                .map(|position| position.state.clone())
                .collect(),
            steps,
        });
    }
    let inputs = ClosedInputs {
        clause: &replay.evaluator_clause,
        instance: replay.instance,
        letters: replay.letters,
        matcher: replay.matcher,
        meter: replay.meter,
        cancel: replay.cancel,
    };
    let reproduced = |position: u64| {
        if position == counterexample.trace_position {
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                trace_position: Some(position),
            }
        } else {
            ModelTraceObservation::Inconclusive(disagreement(Category::Violation))
        }
    };
    if !exists {
        let tuple: Vec<&ClosedExecution> = executions.iter().collect();
        return Ok(match judge_closed_tuple(&inputs, &tuple) {
            ClosedVerdict::NativeConstruction(original) => {
                return Err(ReplayRefusal::ObservedTemporalRefusal(
                    fsl_eval::temporal::TemporalRefusal::NativeConstruction(original),
                ));
            }
            ClosedVerdict::Violated { at } => reproduced(at),
            ClosedVerdict::Holds => {
                ModelTraceObservation::Inconclusive(disagreement(Category::Success))
            }
            ClosedVerdict::UniversalUnmatched | ClosedVerdict::ExistentialUnmatched => {
                return Err(refused(ModelTraceRefusal::HyperUnmatched {
                    joint: counterexample.trace_position,
                }));
            }
            ClosedVerdict::Fault(_) => return Err(fault("the-closed-tuple-evaluates")),
            ClosedVerdict::RuntimeInvariant(cause) => return Err(runtime_invariant(cause)),
            ClosedVerdict::MatchUndetermined { .. } | ClosedVerdict::Undefined(_) => no_value(),
            ClosedVerdict::Incomplete {
                limit, cancelled, ..
            } => {
                return closed_meter_stop(inputs.meter, limit, cancelled);
            }
            ClosedVerdict::FamilyIncomplete(cause) => {
                ModelTraceObservation::FamilyIncomplete(*cause)
            }
            ClosedVerdict::FamilyIncompleteShared(cause) => {
                ModelTraceObservation::FamilyIncompleteShared(cause)
            }
        });
    }
    let mut lists = Vec::new();
    for (component, system) in replay.systems.iter().enumerate().skip(traced) {
        let limit = usize::try_from(replay.max_states).unwrap_or(usize::MAX);
        match closed_executions(system, horizon, limit, &BTreeSet::new(), replay.cancel) {
            Ok(list) => lists.push(list),
            Err(ClosedStop::Executions { .. }) => {
                return Ok(ModelTraceObservation::Stopped {
                    reached: ReachedLimit {
                        limit: ModelCheckLimit::MaxStates,
                        value: replay.max_states,
                    },
                    count: None,
                });
            }
            Err(ClosedStop::Expansion(stop)) if stop.is_internal_failure() => {
                return Err(fault("model-expansion"));
            }
            Err(_) => return Ok(no_value()),
        }
        let _ = component;
    }
    let universal: Vec<&ClosedExecution> = executions.iter().collect();
    let existentials: Vec<&[ClosedExecution]> = lists.iter().map(Vec::as_slice).collect();
    Ok(
        match search_partner(&inputs, &universal, &existentials, replay.max_witness_set) {
            PartnerSearch::Exhausted { position } => reproduced(position),
            PartnerSearch::Witnessed => {
                ModelTraceObservation::Inconclusive(disagreement(Category::Success))
            }
            PartnerSearch::UniversalUnmatched => {
                return Err(refused(ModelTraceRefusal::HyperUnmatched {
                    joint: counterexample.trace_position,
                }));
            }
            PartnerSearch::TooMany { limit } => ModelTraceObservation::Stopped {
                reached: ReachedLimit {
                    limit: ModelCheckLimit::MaxWitnessSet,
                    value: limit,
                },
                count: None,
            },
            PartnerSearch::Stopped(ClosedVerdict::Fault(_)) => {
                return Err(fault("the-closed-tuple-evaluates"));
            }
            PartnerSearch::Stopped(ClosedVerdict::Incomplete {
                limit, cancelled, ..
            }) => {
                return closed_meter_stop(inputs.meter, limit, cancelled);
            }
            PartnerSearch::Stopped(_) | PartnerSearch::Undefined { .. } => no_value(),
            PartnerSearch::Cancelled => no_value(),
        },
    )
}

/// Return the stop observed by the closed body's meter. A later poll must
/// not replace an already observed limit with cancellation.
#[implements("FR-255-AC-1", "FR-183-AC-1")]
fn closed_meter_stop(
    meter: ScalarLimits,
    counter: LimitKind,
    cancelled: Option<CancelCause>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    if let Some(cause) = cancelled {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    Ok(ModelTraceObservation::Stopped {
        reached: ReachedLimit {
            limit: ModelCheckLimit::EvaluationMeter { counter },
            value: fsl_replay_base::model_check::limits::meter_bound(&meter, counter),
        },
        count: None,
    })
}

#[cfg(test)]
mod identity_halt_tests {
    use super::*;
    use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
    use fsl_foundation::{Code, Setting};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-255-AC-1", "FR-259-AC-7")]
    fn a_witness_encoding_halt_reaches_the_typed_replay_projection() {
        let limit = LimitExceeded::new(Setting::IdentityInputBytes, 7, 9);
        let Err(ReplayRefusal::ModelTrace(refusal)) = witness_halt_result(
            Some(HyperProductHalt::Encoding(EncodingRefusal::Limit(
                limit.clone(),
            ))),
            1,
        ) else {
            panic!("the witness halt must refuse with the typed identity limit");
        };
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
        assert_eq!(refusal.cause(), "input-bytes-exceeded");
        let ModelTraceRefusal::Identity(EncodingRefusal::Limit(carried)) = refusal.as_ref() else {
            panic!("the witness halt must retain its original limit");
        };
        assert_eq!(carried, &limit);
        let replay = ReplayRefusal::ModelTrace(refusal);
        let crate::InconclusiveCause::ReplayRefusedAtLimit { limit: carried, .. } =
            crate::InconclusiveCause::from(&replay)
        else {
            panic!("the witness limit must reach the shared reporting projection");
        };
        assert_eq!(*carried, limit);
    }
}
