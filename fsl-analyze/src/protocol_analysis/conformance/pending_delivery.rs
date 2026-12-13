// SPDX-License-Identifier: AGPL-3.0-or-later
//! The pending-delivery-at-finish search of an every-behaviour global
//! conformance claim (FR-896), its join with the model check's outcome and
//! the replay of its counterexample.

use filament_exact::Cancel;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    live_instance_bound, ProtocolRefusal, ProtocolSystem, ProtocolTransition, Ra, Sc, StepKind,
    SubjectMemory, Tso,
};
use fsl_eval::simulation::{ ExpansionStop, SubjectSystem, TransitionSystem};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_replay::{CounterexampleKind, TemporalCounterexample};
use ix_trace_rs::implements;

use super::conformance_system;

/// What the pending-delivery search found.
#[derive(Debug)]
pub(super) enum PendingFinish {
    /// A state offering `finish` with a delivery pending.
    Found(Box<TemporalCounterexample<ProtocolTransition>>),
    /// No such state in the protocol system.
    Absent,
    /// A limit or a cancellation ended the search before it covered the
    /// protocol system.
    Cut {
        cause: fsl_replay::IncompleteCause,
        limit: Option<fsl_replay::ReachedLimit>,
    },
}

/// Why the pending-delivery search could not go on.
#[derive(Debug)]
pub(super) enum PendingFinishError {
    Expansion(ExpansionStop),
    Initial(Box<ProtocolRefusal>),
    Key(EncodingRefusal),
}

impl PendingFinishError {
    /// The item's refusal, with the codes the model check gives the same
    /// failure.
    #[implements("FR-896-AC-13")]
    fn into_refusal(self) -> crate::analyze::Refusal {
        use crate::model_check::refusal::ModelCheckRefusal;
        match self {
            Self::Expansion(stop) => crate::analyze::items::native_construction(stop),
            Self::Initial(refusal) => {
                crate::analyze::items::model_refusal(ModelCheckRefusal::Protocol(*refusal))
            }
            Self::Key(refusal) => {
                crate::analyze::items::model_refusal(ModelCheckRefusal::Encoding(refusal))
            }
        }
    }
}

pub(super) fn pending_finish_counterexample(
    subject: &ProtocolSubject<'_>,
    limits: fsl_replay::ModelCheckLimits,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    cancel: &Cancel,
) -> Result<PendingFinish, PendingFinishError> {
    let live = live_instance_bound(max_live_instances);
    let Ok(model) = ModelSystem::new(subject.model.simulation.clone()) else {
        return Ok(PendingFinish::Absent);
    };
    let message_bound =
        max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND);
    match SubjectMemory::of(&subject.memory, None, None) {
        SubjectMemory::Sc => {
            let Ok(system) = conformance_system(model, subject, Sc) else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(message_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Sc>(&system, limits, cancel)
        }
        SubjectMemory::Tso(memory) => {
            let Ok(system) = conformance_system(model, subject, memory) else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(message_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Tso>(&system, limits, cancel)
        }
        SubjectMemory::Ra(memory) => {
            let channel_bound = memory.max_messages();
            let Ok(system) = conformance_system(model, subject, memory) else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(channel_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Ra>(&system, limits, cancel)
        }
    }
}

/// The first state, breadth first, that offers `finish` while an
/// exactly-once-premise delivery is pending, as a deadlock counterexample.
///
/// Each protocol state is covered once: what it offers does not depend on
/// the initial state that reached it, and breadth first keeps the first
/// one to do so.
///
/// # Errors
///
/// [`PendingFinishError`] for the first initial state it cannot construct,
/// or state it cannot key or expand.
#[implements("FR-896-AC-13", "FR-896-AC-14", "FR-896-AC-15")]
fn pending_finish_in<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    limits: fsl_replay::ModelCheckLimits,
    cancel: &Cancel,
) -> Result<PendingFinish, PendingFinishError> {
    use std::collections::{BTreeSet, VecDeque};

    struct Pending<M: fsl_eval::simulation::protocol::MemoryModel> {
        initial_state: usize,
        state: fsl_eval::simulation::protocol::ProtocolState<M>,
        prefix: Vec<fsl_replay::ModelStep<ProtocolTransition>>,
    }

    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    for (initial_state, state) in system.initial_iter().enumerate() {
        let state = state.map_err(|refusal| PendingFinishError::Initial(Box::new(refusal)))?;
        let (bytes, _) = system.state_key(&state).map_err(PendingFinishError::Key)?;
        if seen.insert(bytes) {
            queue.push_back(Pending {
                initial_state,
                state,
                prefix: Vec::new(),
            });
        }
    }
    let max_states = u64::try_from(limits.limits.max_states).unwrap_or(u64::MAX);
    let max_transitions = u64::try_from(limits.limits.max_transitions).unwrap_or(u64::MAX);
    let reached = |limit, value| PendingFinish::Cut {
        cause: fsl_replay::IncompleteCause::ResourceExhausted,
        limit: Some(fsl_replay::ReachedLimit { limit, value }),
    };
    let mut expanded = 0_u64;
    let mut transitions = 0_u64;
    while let Some(Pending {
        initial_state,
        state,
        prefix,
    }) = queue.pop_front()
    {
        if let Some(source) = cancel.cause() {
            return Ok(PendingFinish::Cut {
                cause: fsl_replay::IncompleteCause::Cancelled { source },
                limit: None,
            });
        }
        if expanded >= max_states {
            return Ok(reached(fsl_replay::ModelCheckLimit::MaxStates, max_states));
        }
        expanded += 1;
        let result = system.successors_bounded(&state);
        #[cfg(test)]
        let result = crate::model_check::scripted::apply_for_test(
            system.atom_state(&state).as_ref(),
            result,
        );
        let (expansion, _) = result.map_err(PendingFinishError::Expansion)?;
        if system.has_pending_exactly_once_delivery(&state)
            && expansion
                .successors
                .iter()
                .any(|(transition, _)| transition.kind() == StepKind::Finish)
        {
            return Ok(PendingFinish::Found(Box::new(TemporalCounterexample {
                initial_state,
                prefix,
                over_binding: None,
                fairness: Vec::new(),
                kind: CounterexampleKind::Deadlock,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            })));
        }
        for (transition, next) in expansion.successors {
            if transitions >= max_transitions {
                return Ok(reached(
                    fsl_replay::ModelCheckLimit::MaxTransitions,
                    max_transitions,
                ));
            }
            transitions += 1;
            let (bytes, key) = system.state_key(&next).map_err(PendingFinishError::Key)?;
            if seen.insert(bytes) {
                let mut next_prefix = prefix.clone();
                next_prefix.push(fsl_replay::ModelStep {
                    transition,
                    post_state: key,
                    delay: None,
                });
                queue.push_back(Pending {
                    initial_state,
                    state: next,
                    prefix: next_prefix,
                });
            }
        }
    }
    Ok(PendingFinish::Absent)
}

/// The model check's outcome joined with the pending-delivery search's.
///
/// # Errors
///
/// The refusal of the search's [`PendingFinishError`], when the check found
/// no violation and would report the item as holding.
#[implements("FR-896-AC-13", "FR-896-AC-14")]
pub(super) fn with_pending_finish(
    outcome: fsl_replay::ModelCheckOutcome<ProtocolTransition>,
    search: Result<PendingFinish, PendingFinishError>,
) -> Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, Box<crate::analyze::Refusal>> {
    use fsl_replay::ModelCheckOutcome as Outcome;
    let stats = outcome.stats();
    let holding = match &outcome {
        Outcome::Holds { .. }
        | Outcome::HoldsReduced { .. }
        | Outcome::FingerprintComplete { .. }
        | Outcome::BoundReached { .. } => true,
        Outcome::Reduction { .. }
        | Outcome::Memory { .. }
        | Outcome::RecoveryView { .. }
        | Outcome::Violated { .. }
        | Outcome::RefutedIgnoringConstraints { .. }
        | Outcome::Undecided { .. }
        | Outcome::Stopped { .. }
        | Outcome::StoppedShared { .. } => false,
    };
    match search {
        Ok(PendingFinish::Found(counterexample)) => Ok(Outcome::Violated {
            counterexample,
            stats,
        }),
        Ok(PendingFinish::Cut { cause, limit }) if holding => Ok(Outcome::Stopped {
            cause,
            limit,
            stats,
        }),
        Err(error) if holding => Err(Box::new(error.into_refusal())),
        Ok(PendingFinish::Cut { .. } | PendingFinish::Absent) | Err(_) => Ok(outcome),
    }
}

pub(super) fn replay_pending_finish<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    counterexample: &TemporalCounterexample<ProtocolTransition>,
) -> bool {
    if !matches!(counterexample.kind, CounterexampleKind::Deadlock) {
        return false;
    }
    let Ok(initial) = system.try_initial() else {
        return false;
    };
    let Some(mut state) = initial.into_iter().nth(counterexample.initial_state) else {
        return false;
    };
    for step in &counterexample.prefix {
        let Ok(expansion) = system.successors(&state) else {
            return false;
        };
        let Some((_, next)) = expansion.successors.into_iter().find(|(transition, next)| {
            if transition != &step.transition {
                return false;
            }
            system
                .state_key(next)
                .is_ok_and(|(_, key)| key == step.post_state)
        }) else {
            return false;
        };
        state = next;
    }
    let Ok(expansion) = system.successors(&state) else {
        return false;
    };
    system.has_pending_exactly_once_delivery(&state)
        && expansion
            .successors
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Finish)
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::super::clone_protocol_subject;
    use super::*;
    use crate::counter::CounterStarts as _;

    /// FR-896-AC-13: a stopped expansion is the search's error with its
    /// cause; a holding check is refused with it, and a check that already
    /// reports a violation or a stop keeps its outcome.
    #[trace("TC-2532", "FR-896-AC-13", "FR-896-AC-14")]
    #[test]
    fn a_stopped_pending_delivery_search_reports_its_cause() {
        use crate::model_check::scripted::{Script, Scripted};

        let document = crate::counter::symmetric_document();
        let package = crate::counter::package_with_profiles(
            &document,
            "profile p = \"filament.protocol.finite-global/v1\";\n",
            "protocol Flow using p over (input: M::Counter) on origin {\n\
                 role R on M::Counter;\n\
                 run sequence Main { event Started by R as (started: Boolean) { true }; }\n\
                 finish End as (outcome: Boolean) { true };\n\
             }\n",
        );
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("pending-search", &[("a", 0)])];
        let model = crate::counter::subject(
            &package,
            &documents,
            initial,
            &["a"],
            crate::counter::UNLIMITED,
        );
        let subject = crate::protocol_analysis::protocol_subject_from_input(
            model,
            "Flow".to_owned(),
            fsl_eval::model_subject::ModelInstance {
                population: crate::counter::key("counters"),
                key: "a".to_owned(),
            },
            vec![fsl_eval::model_subject::RoleBinding {
                role: "R".to_owned(),
                model: crate::counter::PACKAGE.to_owned(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .expect("the protocol subject builds");
        let search = || {
            pending_finish_counterexample(
                &subject,
                fsl_replay::ModelCheckLimits::default(),
                None,
                None,
                &Cancel::new(),
            )
        };
        assert!(matches!(search(), Ok(PendingFinish::Absent)));
        let check = || {
            crate::model_check::check_protocol(
                crate::model_check::ProtocolCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    workers: 1,
                    subject: clone_protocol_subject(&subject),
                    temporal_clock_selections: &[],
                    item: fsl_replay::ModelCheckItem::DeadlockFreedom,
                    constraint: None,
                    max_depth: None,
                    max_store_buffer: None,
                    max_messages: None,
                    ignore_memory_constraints: false,
                    max_live_instances: None,
                    limits: fsl_replay::ModelCheckLimits::default(),
                },
                &Cancel::new(),
            )
            .expect("the protocol checks")
        };
        let holds = check();
        assert!(matches!(holds, fsl_replay::ModelCheckOutcome::Holds { .. }));
        let stats = holds.stats();

        let stop = ExpansionStop::allocation(64);
        let _scripted = Scripted::install(move |_| Some(Script::Stop(stop)));
        assert!(matches!(
            search(),
            Err(PendingFinishError::Expansion(found)) if found == stop
        ));
        let refused = |outcome, search| {
            let refusal = with_pending_finish(outcome, search).expect_err("no holding verdict");
            assert!(matches!(
                *refusal,
                crate::analyze::Refusal::Allocation { requested: 64, .. }
            ));
        };
        refused(holds, search());
        let bounded = || fsl_replay::ModelCheckOutcome::BoundReached { depth: 1, stats };
        refused(bounded(), search());

        let violated = fsl_replay::ModelCheckOutcome::Violated {
            counterexample: Box::new(TemporalCounterexample {
                initial_state: 0,
                prefix: Vec::new(),
                over_binding: None,
                fairness: Vec::new(),
                kind: CounterexampleKind::Deadlock,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            }),
            stats,
        };
        assert!(matches!(
            with_pending_finish(violated, search()),
            Ok(fsl_replay::ModelCheckOutcome::Violated { .. })
        ));
        let stopped = fsl_replay::ModelCheckOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::ResourceExhausted,
            limit: None,
            stats,
        };
        assert!(matches!(
            with_pending_finish(stopped, search()),
            Ok(fsl_replay::ModelCheckOutcome::Stopped { .. })
        ));

        drop(_scripted);
        // A limit below what the search must cover leaves no holding
        // verdict, and names itself.
        let mut one_state = fsl_replay::ModelCheckLimits::default();
        one_state.limits.max_states = 1;
        let mut no_transition = fsl_replay::ModelCheckLimits::default();
        no_transition.limits.max_transitions = 0;
        for (limits, named, value) in [
            (one_state, fsl_replay::ModelCheckLimit::MaxStates, 1),
            (
                no_transition,
                fsl_replay::ModelCheckLimit::MaxTransitions,
                0,
            ),
        ] {
            let cut = pending_finish_counterexample(&subject, limits, None, None, &Cancel::new());
            assert!(matches!(
                with_pending_finish(check(), cut),
                Ok(fsl_replay::ModelCheckOutcome::Stopped {
                    limit: Some(reached),
                    ..
                }) if reached == fsl_replay::ReachedLimit { limit: named, value }
            ));
        }

        // A cancellation that ends the search leaves no holding verdict.
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let cut = pending_finish_counterexample(
            &subject,
            fsl_replay::ModelCheckLimits::default(),
            None,
            None,
            &cancel,
        );
        assert!(matches!(
            with_pending_finish(bounded(), cut),
            Ok(fsl_replay::ModelCheckOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::Cancelled { .. },
                limit: None,
                ..
            })
        ));
    }
}
