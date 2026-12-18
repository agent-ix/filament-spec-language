// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-931 "Cross-evaluation": every finite behaviour of a model subject of 1
//! to `max_steps` steps, each read as its own closed trace.
//!
//! A behaviour of `j` steps is a path of `j` transitions from an initial
//! state, its `j + 1` states its positions. The behaviours are listed by
//! length, then by initial state in FR-101's admission order, then in FR-101's
//! successor order at each state, so a shorter behaviour is its own entry and
//! never a prefix read of a longer one. A state with no successor ends every
//! path through it. The walk holds one path at a time: memory grows with
//! `max_steps` and the branching at each state on the path, never with the
//! number of behaviours.

use std::ops::ControlFlow;

use filament_exact::{Charge, ChargePoint, Incomplete, Meter};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use super::{check_model_bounds, identity_limits, ModelFinding, ModelSimState, ModelSystem};
use crate::simulation::expansion::{Expansion, ExpansionStop};
use crate::simulation::key::StateKey;
use crate::simulation::not_simulated::NotSimulated;
use crate::simulation::order::{order_expansion, sorted_initial, Expanded, OrderedSuccessor};
use crate::simulation::TransitionSystem;

/// One position of a behaviour: the state and its full canonical key.
#[derive(Clone, Debug)]
pub struct BehaviourState {
    /// The state.
    pub state: ModelSimState,
    /// Its FR-101 state key.
    pub key: StateKey,
}

/// Why [`model_behaviours`] stopped.
#[derive(Clone, Debug)]
pub enum BehavioursEnd<B> {
    /// Every behaviour of 1 to `max_steps` steps was visited.
    Exhausted,
    /// The meter refused an expansion: the request's work budget ran out.
    Meter(Incomplete),
    /// The system stopped an expansion.
    Stopped(ExpansionStop),
    /// The visitor stopped the walk.
    Broken(B),
}

/// One expanded state's ordered successors, consumed in order.
type Frame = std::vec::IntoIter<OrderedSuccessor<ModelTransition, ModelSimState>>;

/// Visit every behaviour of `system` of 1 to `max_steps` steps, in the order
/// this module states, with its states and transitions, lending the visitor
/// `meter`. Each expansion charges `graph.expand`.
///
/// # Errors
///
/// [`NotSimulated`] when a root of the system is unbounded (the requires-bound
/// pre-check, before any state is expanded), or when a state or transition
/// identity has no canonical encoding.
pub fn model_behaviours<B>(
    system: &ModelSystem<'_>,
    max_steps: usize,
    meter: &mut Meter,
    mut visit: impl FnMut(&[BehaviourState], &[ModelTransition], &mut Meter) -> ControlFlow<B>,
) -> Result<BehavioursEnd<B>, NotSimulated> {
    check_model_bounds(system, crate::simulation::BOUND_POSITIONS)?;
    let initial = sorted_initial(system, identity_limits())?;
    for steps in 1..=max_steps {
        for root in &initial {
            let mut path = vec![BehaviourState {
                state: root.state.clone(),
                key: root.key.clone(),
            }];
            let mut transitions: Vec<ModelTransition> = Vec::new();
            let mut frames: Vec<Frame> =
                match successors(system, meter, || system.successors(&root.state))? {
                    Ok(frame) => vec![frame],
                    Err(end) => return Ok(end),
                };
            while let Some(frame) = frames.last_mut() {
                let Some(next) = frame.next() else {
                    frames.pop();
                    path.pop();
                    transitions.pop();
                    continue;
                };
                path.push(BehaviourState {
                    state: next.state,
                    key: next.key,
                });
                transitions.push(next.transition);
                if transitions.len() == steps {
                    if let ControlFlow::Break(broken) = visit(&path, &transitions, meter) {
                        return Ok(BehavioursEnd::Broken(broken));
                    }
                    path.pop();
                    transitions.pop();
                    continue;
                }
                let frame = match path.last() {
                    Some(last) => successors(system, meter, || system.successors(&last.state))?,
                    None => continue,
                };
                match frame {
                    Ok(frame) => frames.push(frame),
                    Err(end) => return Ok(end),
                }
            }
        }
    }
    Ok(BehavioursEnd::Exhausted)
}

/// The ordered successors of `state`, charging `graph.expand`, or why the
/// walk ends there.
#[implements("FR-101-AC-1", "FR-931-AC-6")]
fn successors<B>(
    system: &ModelSystem<'_>,
    meter: &mut Meter,
    expand: impl FnOnce() -> Result<
        Expansion<ModelTransition, ModelSimState, ModelFinding>,
        ExpansionStop,
    >,
) -> Result<Result<Frame, BehavioursEnd<B>>, NotSimulated> {
    if let Err(incomplete) = meter.charge(Charge::new(ChargePoint::GraphExpand)) {
        return Ok(Err(BehavioursEnd::Meter(incomplete)));
    }
    Ok(
        match order_expansion(system, expand(), identity_limits())? {
            Expanded::Successors { successors, .. } => Ok(successors.into_iter()),
            Expanded::Stopped(stop) => Err(BehavioursEnd::Stopped(stop)),
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::model::ModelStateProvenance;
    use crate::simulation::sampled::world::{self, initial, World};
    use ix_trace_rs::trace;

    struct ModelEdges<'s, 'a> {
        system: &'s ModelSystem<'a>,
        initial: ModelSimState,
        successors: Vec<(ModelTransition, ModelSimState)>,
    }

    impl TransitionSystem for ModelEdges<'_, '_> {
        type State = ModelSimState;
        type TransitionId = ModelTransition;
        type Key = super::super::ModelKey;
        type Finding = ModelFinding;
        type InitialError = std::convert::Infallible;

        fn initial_iter(
            &self,
        ) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
            std::iter::once(Ok(self.initial.clone()))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            self.system.key(state)
        }

        fn same_successor_payload(&self, left: &Self::State, right: &Self::State) -> bool {
            self.system.same_successor_payload(left, right)
        }

        fn successors(
            &self,
            state: &Self::State,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop>
        {
            Ok(Expansion {
                successors: if state.reached_by().is_none() {
                    self.successors.clone()
                } else {
                    Vec::new()
                },
                findings: Vec::new(),
            })
        }
    }

    #[trace("FR-634-AC-1", "FR-634-AC-5", "FSpec-FR-181-AC-16")]
    #[test]
    fn discovery_and_sampled_coverage_check_model_successor_provenance() {
        use crate::simulation::{
            enumerate_request, sampled_coverage, Coverage, EnumerationBounds, EnumerationEnd,
            EnumerationRequest, SimulationTraceStep, Trace,
        };
        use filament_exact::{NodeKey, ValueType};
        use filament_semantic_value::declaration::TypeEnvironment;

        let world = World::new(&world::link());
        let system = world.system();
        let start = initial(&system);
        let expansion = system.successors(&start).expect("the link expands");
        let (transition, next) = expansion.successors.first().expect("an enabled step");
        assert!(next.reached_by().is_some());
        let conflicting = next
            .clone()
            .with_provenance(ModelStateProvenance::RestoredFromKey {
                effect: next.reached_by().cloned(),
            });
        assert_ne!(conflicting.provenance(), next.provenance());
        let identity = identity_limits();
        let domains: [(NodeKey, &ValueType); 0] = [];
        let types = TypeEnvironment::new([], []).expect("empty type environment");
        for (same, second) in [(true, next.clone()), (false, conflicting)] {
            let subject = ModelEdges {
                system: &system,
                initial: start.clone(),
                successors: vec![
                    (transition.clone(), next.clone()),
                    (transition.clone(), second),
                ],
            };
            let trace = Trace::<ModelTransition, ModelFinding> {
                initial: subject
                    .encoded_state_key(&start, identity)
                    .expect("initial key"),
                steps: vec![SimulationTraceStep {
                    transition: transition.clone(),
                    ordinal: 0,
                    key: subject
                        .encoded_state_key(next, identity)
                        .expect("post-state key"),
                }],
                findings: Vec::new(),
                provenance: None,
            };
            let mut meter = Meter::new(system.meter_limits());
            let enumeration = enumerate_request(
                &subject,
                EnumerationRequest {
                    domains: &domains,
                    types: &types,
                    position_limit: 1000,
                    bounds: EnumerationBounds {
                        max_states: 4,
                        max_steps: 2,
                        max_state_key_bytes: 1 << 20,
                    },
                    identity,
                },
                &mut meter,
                || false,
            )
            .expect("the identities encode");
            let sampled = sampled_coverage(&subject, &[trace], identity);
            if same {
                let expected = Coverage {
                    states: 2,
                    transitions: 1,
                    choices: 0,
                };
                assert_eq!(enumeration.end, EnumerationEnd::Exhausted);
                assert_eq!(enumeration.coverage, expected);
                assert_eq!(sampled.expect("identical payloads coalesce"), expected);
            } else {
                let cause = filament_semantic_value::catalog::CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                );
                assert_eq!(enumeration.end, EnumerationEnd::Stopped(cause, None));
                assert_eq!(
                    enumeration.coverage,
                    Coverage {
                        states: 1,
                        transitions: 0,
                        choices: 0
                    }
                );
                assert_eq!(enumeration.frontier, vec![0]);
                assert_eq!(
                    sampled
                        .expect_err("conflict must refuse coverage")
                        .catalog_code(),
                    Some(cause)
                );
            }
        }
    }

    #[trace("FR-101-AC-1", "FR-931-AC-6")]
    #[test]
    fn behaviour_successors_coalesce_equal_provenance_and_stop_on_conflict() {
        let world = World::new(&world::link());
        let system = world.system();
        let start = initial(&system);
        let expansion = system.successors(&start).expect("the link expands");
        let (transition, state) = expansion.successors.first().expect("an enabled step");
        let changed = state
            .clone()
            .with_provenance(ModelStateProvenance::RestoredFromKey {
                effect: state.reached_by().cloned(),
            });
        assert_ne!(state.provenance(), changed.provenance());
        let mut meter = Meter::new(system.meter_limits());
        let identical = successors::<()>(&system, &mut meter, || {
            Ok(Expansion {
                successors: vec![
                    (transition.clone(), state.clone()),
                    (transition.clone(), state.clone()),
                ],
                findings: Vec::new(),
            })
        })
        .expect("the identities encode")
        .expect("matching payloads coalesce");
        assert_eq!(identical.len(), 1);

        let conflict = successors::<()>(&system, &mut meter, || {
            Ok(Expansion {
                successors: vec![
                    (transition.clone(), state.clone()),
                    (transition.clone(), changed),
                ],
                findings: Vec::new(),
            })
        })
        .expect("the identities encode");
        assert!(
            matches!(conflict, Err(BehavioursEnd::Stopped(stop)) if stop.is_internal_failure())
        );
    }
}
