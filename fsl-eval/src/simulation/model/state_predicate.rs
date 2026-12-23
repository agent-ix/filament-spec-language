// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-167 (ADR-022 GM-3): how one state-graph predicate reads at one model
//! state, with the claim's `over` parameter bound.
//!
//! The predicate is evaluated through the one clause evaluator (FR-107) over
//! the state's synthesized observation. The bound parameter reads as the
//! state's own reference to the bound object, matched by universe and key,
//! never by comparing the whole reference (FR-125 Instancing); where the
//! state holds no such object the predicate is `absent-key` undefined, as
//! ADR-018 QS-5 states for temporal atoms.

use std::collections::BTreeMap;

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::PredicateRole;
use filament_checked::model::state_graph::StatePredicate;
use filament_exact::ObjectReference;
use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_semantics::model::object_environment::PlacePresences;
use ix_trace_rs::implements;

use super::contracts::{verdict, ClauseEvaluationVerdict};
use super::timed::TimedStop;
use super::walk::{stop, stopped, walk_of};
use super::{ClauseOutcome, ModelSimState, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::temporal::UndefinedCause;
use crate::value::evaluate_state_predicate_with_reference_bindings;

/// How a state-graph predicate read at one state.
#[derive(Clone, Debug)]
pub enum PredicateReading {
    /// The predicate holds.
    True,
    /// The predicate does not hold.
    False,
    /// The predicate has no value at the state (ADR-018 UE-1).
    Undefined {
        /// Why it has no value.
        cause: UndefinedCause,
        /// The expression with no value, when the evaluator located it;
        /// `None` for an absent bound object.
        location: Option<Location>,
    },
    /// The evaluation was refused, with none undefined: the predicate's
    /// truth at the state is not known.
    Refused(std::sync::Arc<ClauseOutcome>),
}

impl ModelSystem<'_> {
    /// Each of `predicates` at `state`, in order, each with its `over`
    /// parameter bound to its binding (`None` for a claim with no `over`)
    /// and under the route's context. The state is observed once for all of
    /// them.
    ///
    /// # Errors
    ///
    /// The kernel stop of an evaluation that reaches a value limit or is
    /// cancelled, with its observed cause;
    /// `runtime_invariant`/`established-invariant-broken` when the state
    /// cannot be observed or the evaluator faults.
    #[implements("FR-226-AC-13")]
    pub fn state_predicates<P: StatePredicate>(
        &self,
        state: &ModelSimState,
        predicates: &[(&P, Option<&ObjectReference>)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PredicateReading>, ExpansionFailure> {
        let bound: Vec<_> = predicates
            .iter()
            .map(|(predicate, over)| (*predicate, *over, Vec::new()))
            .collect();
        self.state_predicates_bound(state, &bound, ctx)
    }

    /// [`Self::state_predicates`] for predicates whose slots after `over` are
    /// bound to further values, in order: the `on each` instance of an
    /// activated claim (FR-875).
    ///
    /// # Errors
    /// The same observation/evaluation stops as [`Self::state_predicates`].
    pub fn state_predicates_bound<P: StatePredicate>(
        &self,
        state: &ModelSimState,
        predicates: &[(&P, Option<&ObjectReference>, Vec<filament_exact::Value>)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PredicateReading>, ExpansionFailure> {
        self.state_predicates_with_impl(
            state,
            predicates,
            PlacePresences::default(),
            None,
            ctx,
            |evaluation, _| reading_of(evaluation),
        )
    }

    /// FR-940 "Package form of a state-graph claim": each of `predicates`,
    /// a claim's predicate of one role with the claim's `over` binding, at
    /// `state`, in order, as [`Self::state_predicates`] reads them. The
    /// predicate is evaluated through the evaluator port keyed by the
    /// claim's occurrence and role
    /// ([`super::ModelEvaluator::evaluate_state_graph_predicate`]), so a
    /// package-route claim, which holds no checked body, reads as the source
    /// route's does. The source route keeps the subject's FR-1000 reference
    /// bindings, which the port does not carry.
    ///
    /// # Errors
    ///
    /// As [`Self::state_predicates`]; a claim with no occurrence, or no
    /// written predicate of the role, is `runtime_invariant`.
    #[implements("FR-940-AC-11")]
    pub fn state_graph_predicates(
        &self,
        state: &ModelSimState,
        predicates: &[(
            &CheckedStateGraphClaim,
            PredicateRole,
            Option<&ObjectReference>,
        )],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PredicateReading>, ExpansionFailure> {
        let mut walk = walk_of(self, state, None, ctx)?;
        walk.observation
            .to_mut()
            .environment
            .set_place_presence(PlacePresences::default());
        let mut readings = Vec::with_capacity(predicates.len());
        for (claim, role, over) in predicates {
            let bound = match over {
                None => None,
                Some(binding) => {
                    let Some(row) = walk.rows.iter().find(|row| {
                        row.reference.universe() == binding.universe()
                            && row.reference.object() == binding.object()
                    }) else {
                        readings.push(PredicateReading::Undefined {
                            cause: UndefinedCause::Family(UndefinedRecord {
                                reason: UndefinedReason::AbsentKey,
                                fields: BTreeMap::new(),
                            }),
                            location: None,
                        });
                        continue;
                    };
                    Some(row.reference.clone())
                }
            };
            let evaluation = match (self.source_package(), claim.occurrence()) {
                (Some(package), _) => {
                    let (from, target) = claim.form().node_predicates();
                    let predicate = match role {
                        PredicateRole::From => from,
                        PredicateRole::Target => Some(target),
                    };
                    let Some(body) = predicate.and_then(|predicate| predicate.written()) else {
                        return Err(stop(BROKEN));
                    };
                    evaluate_state_predicate_with_reference_bindings(
                        package,
                        body,
                        &walk.observation.environment,
                        bound,
                        Vec::new(),
                        Some(&self.reference_bindings),
                        &mut walk.ctx(),
                    )
                    .map_err(filament_eval::CallFailure::Fault)
                }
                (None, Some(occurrence)) => self.evaluator().evaluate_state_graph_predicate(
                    occurrence,
                    *role,
                    self.input().types,
                    &walk.observation.environment,
                    bound,
                    Vec::new(),
                    &mut walk.ctx(),
                ),
                (None, None) => return Err(stop(BROKEN)),
            }
            .map_err(|failure| match failure {
                filament_eval::CallFailure::Stopped(record) => {
                    crate::simulation::ExpansionFailure::Stopped(*record)
                }
                _ => stop(BROKEN),
            })?;
            readings.push(reading_of(evaluation)?);
        }
        Ok(readings)
    }

    /// [`Self::state_predicates`] with each predicate's slots after `over`
    /// bound to its further values, in order, and `presence` the presence of
    /// each guarded clock place a timed predicate reads.
    /// The caller's existing scope funds local buffers when supplied.
    /// Observation and rows construction retain their separate owner boundary.
    #[implements("FR-204-AC-45", "FR-940-AC-39")]
    pub(super) fn state_predicates_with_in<P: StatePredicate>(
        &self,
        state: &ModelSimState,
        predicates: &[(&P, Option<&ObjectReference>, Vec<filament_exact::Value>)],
        presence: PlacePresences,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PredicateReading>, TimedStop> {
        self.state_predicates_with_impl(
            state,
            predicates,
            presence,
            policy,
            ctx,
            |evaluation, _| Ok(reading_of(evaluation)?),
        )
    }

    #[implements("FR-1012-AC-19", "FR-262-AC-14")]
    pub(super) fn plan_predicates_with_in<P: StatePredicate>(
        &self,
        state: &ModelSimState,
        predicates: &[(&P, Option<&ObjectReference>, Vec<filament_exact::Value>)],
        presence: PlacePresences,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
        inspect: impl Fn(
            PredicateReading,
            Option<&ObjectReference>,
        ) -> Result<PredicateReading, TimedStop>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PredicateReading>, TimedStop> {
        self.state_predicates_with_impl(
            state,
            predicates,
            presence,
            policy,
            ctx,
            |evaluation, over| {
                let reading = timed_reading_of(evaluation)?;
                inspect(reading, over)
            },
        )
    }

    #[implements("FR-940-AC-39", "FR-204-AC-45")]
    #[implements("FR-226-AC-13")]
    fn state_predicates_with_impl<P: StatePredicate, E: From<ExpansionFailure>>(
        &self,
        state: &ModelSimState,
        predicates: &[(&P, Option<&ObjectReference>, Vec<filament_exact::Value>)],
        presence: PlacePresences,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
        read: impl Fn(
            filament_eval::Evaluation,
            Option<&ObjectReference>,
        ) -> Result<PredicateReading, E>,
    ) -> Result<Vec<PredicateReading>, E> {
        if let Some(policy) = policy {
            policy.poll()?;
        }
        let mut readings = Vec::new();
        super::key_budget::reserve(policy, &mut readings, predicates.len())?;
        // Observation and row construction have their own admission owner;
        // local predicate-buffer admission does not account that interval.
        let mut walk = walk_of(self, state, None, ctx)?;
        walk.observation
            .to_mut()
            .environment
            .set_place_presence(presence);
        walk.key_policy = policy;
        for (predicate, over, further) in predicates {
            if let Some(policy) = policy {
                policy.poll()?;
            }
            let bound = match over {
                None => None,
                Some(binding) => {
                    let mut matched = None;
                    for row in &walk.rows {
                        if let Some(policy) = policy {
                            policy.poll()?;
                        }
                        if row.reference.universe() == binding.universe()
                            && row.reference.object() == binding.object()
                        {
                            matched = Some(row);
                            break;
                        }
                    }
                    let Some(row) = matched else {
                        readings.push(PredicateReading::Undefined {
                            cause: UndefinedCause::Family(UndefinedRecord {
                                reason: UndefinedReason::AbsentKey,
                                fields: BTreeMap::new(),
                            }),
                            location: None,
                        });
                        continue;
                    };
                    Some(row.reference.clone())
                }
            };
            let further = {
                let ctx = walk.ctx();
                clone_further(further, ctx.bounds(), ctx.builder())?
            };
            let evaluation = if let Some(package) =
                self.source_package().filter(|_| predicate.body().is_some())
            {
                evaluate_state_predicate_with_reference_bindings(
                    package,
                    *predicate,
                    &walk.observation.environment,
                    bound,
                    further,
                    Some(&self.reference_bindings),
                    &mut walk.ctx(),
                )
                .map_err(|_| stop(BROKEN))?
            } else if let Some(claim) = predicate.package_claim() {
                let node = predicate
                    .package_predicate_node()
                    .ok_or_else(|| stop(BROKEN))?;
                self.evaluator()
                    .evaluate_probability_predicate(super::ProbabilityPredicateInput {
                        claim,
                        predicate: node,
                        types: self.input().types,
                        objects: &walk.observation.environment,
                        over: bound,
                        further,
                        ctx: &mut walk.ctx(),
                    })
                    .map_err(|_| stop(BROKEN))?
            } else {
                self.evaluator()
                    .evaluate_state_predicate(
                        *predicate,
                        self.input().types,
                        &walk.observation.environment,
                        bound,
                        further,
                        &mut walk.ctx(),
                    )
                    .map_err(|failure| match failure {
                        fsl_semantics::model::observation::AdmissionFailure::Stopped(original) => {
                            stopped(original)
                        }
                        _ => stop(BROKEN),
                    })?
            };
            readings.push(read(evaluation, *over)?);
        }
        Ok(readings)
    }
}

/// How `evaluation` reads as a predicate: its truth, its undefinedness, or
/// the refusal that leaves its truth unknown.
///
/// # Errors
///
/// The kernel stop, with its observed cause, when the evaluation was stopped.
fn reading_of(evaluation: filament_eval::Evaluation) -> Result<PredicateReading, ExpansionFailure> {
    predicate_verdict(evaluation, |outcome| {
        if let Some(stop) = outcome.allocation_stop() {
            return Err(stop);
        }
        match outcome {
            ClauseOutcome::KernelStopped(record) => Err(ExpansionFailure::Stopped(record)),
            original => Ok(PredicateReading::Refused(std::sync::Arc::new(original))),
        }
    })
}

#[implements("FR-1012-AC-19", "FR-262-AC-14")]
fn timed_reading_of(evaluation: filament_eval::Evaluation) -> Result<PredicateReading, TimedStop> {
    predicate_verdict(evaluation, |original| {
        Err(match original {
            ClauseOutcome::KernelStopped(record) => {
                TimedStop::Expansion(ExpansionFailure::Stopped(record))
            }
            ClauseOutcome::Allocation {
                requested,
                location,
            } => TimedStop::PredicateAllocation {
                requested,
                location,
            },
            semantic => TimedStop::PredicateReadingRefused(std::sync::Arc::new(semantic)),
        })
    })
}

fn predicate_verdict<E>(
    evaluation: filament_eval::Evaluation,
    refused: impl FnOnce(ClauseOutcome) -> Result<PredicateReading, E>,
) -> Result<PredicateReading, E> {
    match verdict(evaluation.outcome, evaluation.location.as_ref()) {
        ClauseEvaluationVerdict::True => Ok(PredicateReading::True),
        ClauseEvaluationVerdict::False => Ok(PredicateReading::False),
        ClauseEvaluationVerdict::Undecided(outcome) => match outcome.undefined_cause() {
            Some(cause) => Ok(PredicateReading::Undefined {
                cause,
                location: evaluation.location,
            }),
            None => refused(outcome),
        },
    }
}

/// Copy only evaluator-owned argument payloads, using the existing copy owner.
#[implements("FR-204-AC-45")]
fn clone_further(
    further: &[filament_exact::Value],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<filament_exact::Value>, ExpansionFailure> {
    let mut result = Vec::new();
    result.try_reserve_exact(further.len()).map_err(|_| {
        ExpansionFailure::from_stop(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: further
                    .len()
                    .saturating_mul(std::mem::size_of::<filament_exact::Value>()),
            },
        ))
    })?;
    for value in further {
        result.push(
            value
                .checked_copy(bounds, storage)
                .map_err(ExpansionFailure::from_stop)?,
        );
    }
    Ok(result)
}
