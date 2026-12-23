// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original on-each context at actual source observations only.

use super::{unavailable, Budget, Error, Frame};
use crate::{ActivationPhase, ClaimPredicate, UndefinedLocus};
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::{ObjectReference, Value, ValueType};
use fsl_eval::simulation::model::{ModelSystem, PredicateReading, TimedState, TimedSystem};
use ix_trace_rs::implements;

type ActivationReading = (
    Option<(ObjectReference, ActivationPhase)>,
    Option<PredicateReading>,
);
#[cfg(test)]
type ObservationReading = (
    Option<(ObjectReference, ActivationPhase)>,
    Option<(UndefinedLocus, PredicateReading)>,
);

/// Resolve through the original ModelSystem instance owner. The original
/// NoInitial/NoInstance outcome is retained instead of inventing a binding.
#[implements("FR-125-AC-9", "FR-875-AC-9", "FR-921-AC-33")]
pub(super) fn references(
    system: &ModelSystem<'_>,
    value_type: &ValueType,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<ObjectReference>, Error> {
    let ValueType::Reference(object) = value_type else {
        return Err(
            crate::probability_certificate::ExactProbabilityGraphError::UnsupportedBinding.into(),
        );
    };
    budget.work(1)?;
    let instances = system
        .claim_instances(value_type, budget.meter.bounds(), budget.meter.storage())
        .map_err(|error| match error {
            fsl_eval::simulation::model::NoClaimInstances::NotSimulated(error) => {
                crate::probability_certificate::instance_graph_error(error)
            }
            fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
                crate::probability_certificate::ExactProbabilityGraphError::NoInitialState
            }
            fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
                crate::probability_certificate::ExactProbabilityGraphError::NoInstance
            }
        })?;
    // Native identity staging must additionally use the shared admitted
    // source-metadata owner; this does not claim the unresolved primitive
    // metadata allocation is made bounded by an output-size reservation.
    budget.retain(
        instances
            .as_slice()
            .len()
            .saturating_mul(std::mem::size_of::<ObjectReference>()),
    )?;
    let mut references = Vec::with_capacity(instances.as_slice().len());
    for instance in instances.as_slice() {
        budget.work(1)?;
        references.push(
            system
                .written_reference(
                    object.clone(),
                    instance,
                    budget.meter.bounds(),
                    budget.meter.storage(),
                )
                .map_err(|stop| budget.meter.stop_record_error(stop))?
                .map_err(|_| {
                    crate::probability_certificate::ExactProbabilityGraphError::ExpansionRefused
                })?,
        );
    }
    Ok(references)
}

/// Waiting is the sole inactive key sentinel. The first original actual
/// position whose guard holds switches permanently to Active and reads P at
/// that same physical position. Calling this on wait/draw/dispatch is forbidden
/// by the stage graph: those transitions copy the context unchanged.
#[implements("FR-875-AC-9", "FR-875-AC-10", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn observation(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    over: Option<&ObjectReference>,
    current: Option<&(ObjectReference, ActivationPhase)>,
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<(Option<(ObjectReference, ActivationPhase)>, bool), Error> {
    let (next, failed) = activation_at_state(&frame.state, timed, claim, over, current, budget)?;
    let reading = match failed {
        Some(reading) => Some((UndefinedLocus::Activation, reading)),
        None if next
            .as_ref()
            .is_some_and(|(_, phase)| *phase == ActivationPhase::Waiting) =>
        {
            None
        }
        None => {
            let point = frame.physical(timed, scale, budget)?;
            Some((
                UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
                target_at_point(&point, timed, claim, over, next.as_ref(), budget)?,
            ))
        }
    };
    let held = match reading {
        None | Some((_, PredicateReading::False)) => false,
        Some((_, PredicateReading::True)) => true,
        Some((_, PredicateReading::Undefined { cause, .. })) => {
            return Err(Error::UndefinedPredicate(cause))
        }
        Some((_, PredicateReading::Refused(cause))) => {
            return Err(Error::Build(Box::new(
                crate::ExactProbBuildIssue::PredicateShared(cause),
            )))
        }
    };
    Ok((next, held))
}

/// Read at one actual observation, retaining the pre-read phase and failure
/// locus. Waiting/false returns no target reading; a true guard activates
/// before the target is attempted at this same point.
#[implements("FR-875-AC-9", "FR-875-AC-10", "FR-196-AC-13", "FR-921-AC-33")]
fn activation_at_state(
    state: &fsl_eval::simulation::model::ModelSimState,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    over: Option<&ObjectReference>,
    current: Option<&(ObjectReference, ActivationPhase)>,
    budget: &mut Budget<'_, '_>,
) -> Result<ActivationReading, Error> {
    let ProbForm::LongRunFraction {
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form()
    else {
        return Err(Error::ObjectiveMismatch);
    };
    let next = match (claim.activation().is_each(), current) {
        (false, None) => None,
        (true, Some((instance, phase))) => {
            let active = match phase {
                ActivationPhase::Active => true,
                ActivationPhase::Waiting => {
                    match claim.activation().guard() {
                        None => true,
                        Some(guard) => {
                            budget.work(1)?;
                            budget.retain(std::mem::size_of::<Value>())?;
                            let reading = timed.system().state_predicates_bound(
                                state,
                                &[(guard, over, vec![Value::Reference(instance.clone())])],
                                &mut budget.meter.ctx_mut(),
                            );
                            // Prefer the original typed cancellation outcome
                            // when the native evaluation stopped for this cancel.
                            budget.work(0)?;
                            let mut reading = reading.map_err(|stop| {
                                Error::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
                            })?;
                            match reading.pop().ok_or_else(unavailable)? {
                                PredicateReading::True => true,
                                PredicateReading::False => false,
                                failed @ (PredicateReading::Undefined { .. }
                                | PredicateReading::Refused(_)) => {
                                    return Ok((
                                        Some((instance.clone(), ActivationPhase::Waiting)),
                                        Some(failed),
                                    ))
                                }
                            }
                        }
                    }
                }
            };
            Some((
                instance.clone(),
                if active {
                    ActivationPhase::Active
                } else {
                    ActivationPhase::Waiting
                },
            ))
        }
        _ => return Err(unavailable()),
    };
    Ok((next, None))
}

#[implements("FR-875-AC-9", "FR-875-AC-10", "FR-196-AC-13", "FR-921-AC-33")]
fn target_at_point(
    point: &TimedState,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    over: Option<&ObjectReference>,
    current: Option<&(ObjectReference, ActivationPhase)>,
    budget: &mut Budget<'_, '_>,
) -> Result<PredicateReading, Error> {
    let ProbForm::LongRunFraction {
        predicate,
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form()
    else {
        return Err(Error::ObjectiveMismatch);
    };
    let arguments = current
        .map(|(instance, _)| vec![Value::Reference(instance.clone())])
        .unwrap_or_default();
    budget.work(1)?;
    budget.retain(arguments.len().saturating_mul(std::mem::size_of::<Value>()))?;
    let reading = timed.claim_readings_bound(
        point,
        &[(predicate, over, arguments)],
        &mut budget.meter.ctx_mut(),
    );
    budget.work(0)?;
    let mut reading = reading
        .map_err(|stop| Error::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop))))?;
    reading
        .pop()
        .ok_or_else(unavailable)?
        .at(point.clocks(), &budget.meter.ctx())
        .map_err(|stop| budget.meter.stop_error(stop))
}

/// Evaluate only a genuine actual observation. Failure retains its original
/// reading and the phase at the guard or target boundary.
#[implements("FR-875-AC-9", "FR-875-AC-10", "FR-196-AC-13", "FR-921-AC-33")]
#[cfg(test)]
pub(super) fn observation_at_point(
    point: &TimedState,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    over: Option<&ObjectReference>,
    current: Option<&(ObjectReference, ActivationPhase)>,
    budget: &mut Budget<'_, '_>,
) -> Result<ObservationReading, Error> {
    let (next, failed) =
        activation_at_state(point.discrete(), timed, claim, over, current, budget)?;
    if let Some(failed) = failed {
        return Ok((next, Some((UndefinedLocus::Activation, failed))));
    }
    if next
        .as_ref()
        .is_some_and(|(_, phase)| *phase == ActivationPhase::Waiting)
    {
        return Ok((next, None));
    }
    let reading = target_at_point(point, timed, claim, over, next.as_ref(), budget)?;
    Ok((
        next,
        Some((
            UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
            reading,
        )),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
    use filament_exact::Rational;
    use fsl_replay_base::test_support::prelude::fixture_rational;
    use ix_trace_rs::trace;

    fn fraction(n: u64, d: u64) -> Rational {
        fixture_rational(i64::try_from(n).unwrap(), i64::try_from(d).unwrap())
    }

    #[trace("FR-875-AC-9", "FR-875-AC-10", "FR-196-AC-13")]
    #[test]
    fn actual_activation_keeps_unread_target_then_exact_failure_phase_and_locus() {
        let document = crate::timed_world::document(&["x"], &[("raise", &["late"])]);
        let body=format!("{}\
            function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
            pre Raise using v on M::Call::raise {{ self.x > 0 ms }}\n\
            post Raised using v on M::Call::raise {{ self.late = true }}\n\
            probabilistic Later using inf on M under every scheduler on each (q: M::Call) when (q.late) {{\
            long_run_fraction holds(quotient(q.phase) > 0) weighted by delay <= rational(1,2) }}\n\
            probabilistic Immediate using inf on M under every scheduler on each (q: M::Call) when (true) {{\
            long_run_fraction holds(quotient(q.phase) > 0) weighted by delay <= rational(1,2) }}\n\
            probabilistic GuardUndefined using inf on M under every scheduler on each (q: M::Call) when (quotient(q.phase) > 0) {{\
            long_run_fraction holds(false) weighted by delay <= rational(1,2) }}\n",crate::timed_world::DENSE);
        let profiles = format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::timed_hand_models::PROFILES
        );
        let world = crate::timed_world::world_with_mode(
            &document,
            &profiles,
            &body,
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = world.system();
        let claims = world.package.checked().probabilistic_model().claims();
        let later = claims.iter().find(|claim| claim.name() == "Later").unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let timed = TimedSystem::for_subject(&system, later.subject(), &own_check.ctx()).unwrap();
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let Some(value_type) = later.activation().value_type() else {
            panic!("Each fixture");
        };
        let instance = references(&system, value_type, &mut budget)
            .unwrap()
            .remove(0);
        let waiting = Some((instance.clone(), ActivationPhase::Waiting));
        let (phase, read) =
            observation_at_point(&initial, &timed, later, None, waiting.as_ref(), &mut budget)
                .unwrap();
        assert_eq!(phase, waiting);
        assert!(
            read.is_none(),
            "undefined P remains unread while the activation guard is false"
        );
        let delayed = timed
            .delay(&initial, &fraction(1, 4), &mut meter.ctx_mut())
            .unwrap()
            .unwrap();
        let (phase, read) =
            observation_at_point(&delayed, &timed, later, None, waiting.as_ref(), &mut budget)
                .unwrap();
        assert_eq!(phase, waiting);
        assert!(
            read.is_none(),
            "clock advancement alone does not make a false data guard active"
        );
        let reached = timed
            .steps(&delayed, &mut meter.ctx_mut())
            .unwrap()
            .into_iter()
            .find(|(step, _)| step.operation().contains("Call/raise"))
            .unwrap()
            .1;
        let (phase, read) =
            observation_at_point(&reached, &timed, later, None, waiting.as_ref(), &mut budget)
                .unwrap();
        assert_eq!(
            phase,
            Some((instance.clone(), ActivationPhase::Active)),
            "true guard activates before the same-position target attempt"
        );
        let Some((locus, PredicateReading::Undefined { cause, location })) = read else {
            panic!("undefined target");
        };
        assert_eq!(
            locus,
            UndefinedLocus::ClaimPredicate(ClaimPredicate::Target)
        );
        assert_eq!(
            cause,
            fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
        );
        assert!(
            location.is_some(),
            "the original failing expression location survives"
        );
        assert_eq!(
            reached.clocks(),
            delayed.clocks(),
            "the failure is at the exact actual post, with no extra delay"
        );
        let immediate = claims
            .iter()
            .find(|claim| claim.name() == "Immediate")
            .unwrap();
        let (phase, read) = observation_at_point(
            &initial,
            &timed,
            immediate,
            None,
            waiting.as_ref(),
            &mut budget,
        )
        .unwrap();
        assert_eq!(phase, Some((instance.clone(), ActivationPhase::Active)));
        assert!(matches!(
            read,
            Some((
                UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
                PredicateReading::Undefined { .. }
            ))
        ));
        let guard = claims
            .iter()
            .find(|claim| claim.name() == "GuardUndefined")
            .unwrap();
        let (phase, read) =
            observation_at_point(&initial, &timed, guard, None, waiting.as_ref(), &mut budget)
                .unwrap();
        assert_eq!(
            phase, waiting,
            "undefined guard retains Waiting at the pre-read boundary"
        );
        assert!(matches!(
            read,
            Some((
                UndefinedLocus::Activation,
                PredicateReading::Undefined {
                    cause: fsl_eval::temporal::UndefinedCause::Kernel(
                        filament_exact::Undefined::DivisionByZero
                    ),
                    ..
                }
            ))
        ));
    }

    #[trace("FR-875-AC-9", "FR-875-AC-10", "FR-196-AC-13", "FR-202-AC-24")]
    #[test]
    fn actual_observation_preserves_distinct_over_each_bindings_and_noop_clock_read() {
        let document = crate::timed_world::scoped_document(
            &["x"],
            &[("raise", &["late"]), ("noop", &[]), ("lower", &["late"])],
        );
        let body=format!("{}\
            pre Raise using v on M::Call::raise {{ not self.late and self.x > 0 ms }}\n\
            post Raised using v on M::Call::raise {{ self.late = true }}\n\
            pre Lower using v on M::Call::lower {{ self.late }}\n\
            post Lowered using v on M::Call::lower {{ self.late = false }}\n\
            pre Noop using v on M::Call::noop {{ true }}\n\
            post Same using v on M::Call::noop {{ true }}\n\
            probabilistic Bound using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when (q.late) {{\
            long_run_fraction holds(q.late and not c.late and c.x > 0 ms) weighted by delay <= rational(1,2) }}\n\
            probabilistic Clock using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x > 0 ms) weighted by delay <= rational(1,2) }}\n",crate::timed_world::DENSE);
        let world = crate::timed_world::world_over(
            &document,
            crate::timed_hand_models::PROFILES,
            &body,
            &["c", "d"],
        );
        let system = world.system();
        let claims = world.package.checked().probabilistic_model().claims();
        let claim = claims.iter().find(|claim| claim.name() == "Bound").unwrap();
        let clock = claims.iter().find(|claim| claim.name() == "Clock").unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let timed = TimedSystem::for_subject(&system, claim.subject(), &own_check.ctx()).unwrap();
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let Some(value_type) = claim.activation().value_type() else {
            panic!("Each fixture");
        };
        let instances = references(&system, value_type, &mut budget).unwrap();
        assert_eq!(instances.len(), 2);
        let over = &instances[0];
        let each = &instances[1];
        let waiting = Some((each.clone(), ActivationPhase::Waiting));
        let delayed = timed
            .delay(&initial, &fraction(1, 4), &mut meter.ctx_mut())
            .unwrap()
            .unwrap();
        let raised = timed
            .steps(&delayed, &mut meter.ctx_mut())
            .unwrap()
            .into_iter()
            .find(|(step, _)| step.operation().contains("Call/raise") && step.receiver() == each)
            .unwrap()
            .1;
        let (active, read) = observation_at_point(
            &raised,
            &timed,
            claim,
            Some(over),
            waiting.as_ref(),
            &mut budget,
        )
        .unwrap();
        assert_eq!(active, Some((each.clone(), ActivationPhase::Active)));
        assert!(
            matches!(read, Some((_, PredicateReading::True))),
            "q selects the raised object while c remains the distinct unchanged over binding"
        );
        let (_, swapped) = observation_at_point(
            &raised,
            &timed,
            claim,
            Some(each),
            active.as_ref(),
            &mut budget,
        )
        .unwrap();
        assert!(
            matches!(swapped, Some((_, PredicateReading::False))),
            "swapping over changes P without changing the Each instance"
        );
        let lowered = timed
            .steps(&raised, &mut meter.ctx_mut())
            .unwrap()
            .into_iter()
            .find(|(step, _)| step.operation().contains("Call/lower") && step.receiver() == each)
            .unwrap()
            .1;
        let (still_active, read) = observation_at_point(
            &lowered,
            &timed,
            claim,
            Some(over),
            active.as_ref(),
            &mut budget,
        )
        .unwrap();
        assert_eq!(
            still_active, active,
            "Active remains permanent after its guard becomes false"
        );
        assert!(matches!(read, Some((_, PredicateReading::False))));
        let (_, origin) =
            observation_at_point(&initial, &timed, clock, Some(over), None, &mut budget).unwrap();
        assert!(matches!(origin, Some((_, PredicateReading::False))));
        let noop = timed
            .steps(&delayed, &mut meter.ctx_mut())
            .unwrap()
            .into_iter()
            .find(|(step, _)| step.operation().contains("Call/noop"))
            .unwrap()
            .1;
        let (_, read) =
            observation_at_point(&noop, &timed, clock, Some(over), None, &mut budget).unwrap();
        assert!(
            matches!(read, Some((_, PredicateReading::True))),
            "a genuine no-op post still reads P at its exact nonintegral clock point"
        );
        let (_, idle_read) =
            observation_at_point(&delayed, &timed, clock, Some(over), None, &mut budget).unwrap();
        assert!(
            matches!(idle_read, Some((_, PredicateReading::True))),
            "the actual observation owner can also read a caller-qualified IdleObserve point"
        );
    }
}
