// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-166 (ADR-022 GE-2): phase 0, seeded witness walks for `possible`
//! items before exploration.
//!
//! Walk `r` from initial state `i` is FR-101's sampled trace with the run's
//! seed and trace index `i × witness_samples + r`, over the view of the
//! subject whose only initial state is `i`, taking at most the lesser of
//! `max_walk_steps` and the horizon. A walk is a function of the subject,
//! the seed and its trace index alone, so one walk serves every instance
//! that still has no witness from `i`: the target of each is read at every
//! state the walk visits, position 0 included, and the walk ends at the
//! first state by which every one of them has found its target, or an
//! undefined or refused reading of it. Each instance keeps the witness of
//! the lowest walk index that found one and reads no later walk.

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_checked::model::state_graph::PredicateRole;
use filament_exact::{ObjectReference, Stop, StorageBudget};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    sample_model_walk_observed_keyed, ModelSimState, ModelSystem, ModelWalkSettings,
    PredicateReading, WalkMemo,
};
use fsl_eval::simulation::{
    NotSimulated, ObservedSample, ObserverDecision, SampleExpansion, SampleObservation,
    SampleProvenance, StateKey, StopReason,
};
use fsl_foundation::cache::BoundedCache;
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::model_check::state_graph::{GraphWitness, ModelPath, WitnessSource};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use super::{
    budget_is_ceiling, cancelled, expansion_stop, fault, kernel_halt, sampler, step_ceiling,
    stopped, trace_index, trace_indices_fit, Budgets, Halt, InstanceView,
};
use crate::model_check::check::BOUND_POSITIONS;
use crate::model_check::exec;
use crate::model_check::refusal::ModelCheckRefusal;

/// An instance's identity within the request: item and instance index.
type InstanceKey = (usize, usize);

/// One instance's target as a walk reads it.
type Target<'a> = (
    &'a CheckedStateGraphClaim,
    PredicateRole,
    Option<&'a ObjectReference>,
);

/// Stable truth readings only. Target indices identify the fixed claim,
/// role and binding in this phase; positions and witness paths are never
/// retained. Entries use the request's shared cache owner; entries which do
/// not fit are skipped and read again from the evaluator.
struct TruthMemo {
    values: BoundedCache<(StateKey, usize), bool>,
}

impl TruthMemo {
    fn new(owner: StorageBudget) -> Self {
        Self {
            values: BoundedCache::new(owner),
        }
    }

    /// The cached truth of `target` at `key`; a hit still observes the
    /// route's cancellation.
    fn get(
        &self,
        key: &StateKey,
        target: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<bool>, Stop> {
        let lookup = (key.clone(), target);
        let truth = self
            .values
            .get(&lookup, None)
            .expect("cache lookup without cancellation")
            .copied();
        if truth.is_some() {
            exec::poll(ctx)?;
        }
        Ok(truth)
    }

    fn retain(&mut self, key: &StateKey, target: usize, reading: &PredicateReading) {
        let truth = match reading {
            PredicateReading::True => true,
            PredicateReading::False => false,
            PredicateReading::Undefined { .. } | PredicateReading::Refused(_) => return,
        };
        let payload = key
            .as_bytes()
            .len()
            .saturating_mul(2)
            .saturating_add(std::mem::size_of::<bool>());
        self.values.insert(
            (key.clone(), target),
            truth,
            u64::try_from(payload).unwrap_or(u64::MAX),
        );
    }
}

/// What phase 0 found: per `possible` instance, each initial state's sampled
/// witness, and the count of its walks `max_walk_steps` stopped.
#[derive(Default)]
pub(super) struct Sampled {
    witnesses: BTreeMap<InstanceKey, Vec<Option<GraphWitness>>>,
    stopped: BTreeMap<InstanceKey, u64>,
}

impl Sampled {
    /// `view`'s sampled witness per initial state; empty for an instance
    /// phase 0 drew no walk for.
    pub(super) fn witnesses(&self, view: &InstanceView<'_>) -> &[Option<GraphWitness>] {
        self.witnesses
            .get(&(view.item, view.instance))
            .map_or(&[], Vec::as_slice)
    }

    /// The count of `view`'s walks `max_walk_steps` stopped.
    pub(super) fn stopped(&self, view: &InstanceView<'_>) -> u64 {
        self.stopped
            .get(&(view.item, view.instance))
            .copied()
            .unwrap_or(0)
    }
}

/// What one walk found for one instance: the position of the first target
/// state, or a position where the target had no truth value.
#[derive(Clone, Copy)]
enum Found {
    Target(usize),
    Unreadable,
}

/// One walk: what it found for each instance it read, its steps, whether
/// `max_walk_steps` ended it, and its provenance.
struct Walk {
    found: Vec<Option<Found>>,
    steps: Vec<ModelStep>,
    budget_stopped: bool,
    provenance: Option<SampleProvenance>,
}

/// One outgoing edge of a visited state and whether the walk has taken it.
struct ObservedEdge<T> {
    transition: T,
    destination: StateKey,
    taken: bool,
}

/// Incrementally proves that a sampled walk's observed subgraph is closed.
/// Edge identity is the source key, transition identity and destination key.
///
/// An edge is taken by the step that visits its destination, so the subgraph
/// is closed when no visited state lacks its successors and no edge is
/// untaken. Both are counted, so a step costs the degree of its source and
/// not the size of the subgraph.
struct ObservedClosure<T> {
    /// The index in `outgoing` of each visited state.
    visited: BTreeMap<StateKey, usize>,
    /// Each visited state's outgoing edges; `None` without a complete
    /// expansion.
    outgoing: Vec<Option<Vec<ObservedEdge<T>>>>,
    unexpanded: usize,
    untaken: usize,
    previous: Option<usize>,
}

impl<T> Default for ObservedClosure<T> {
    fn default() -> Self {
        Self {
            visited: BTreeMap::new(),
            outgoing: Vec::new(),
            unexpanded: 0,
            untaken: 0,
            previous: None,
        }
    }
}

impl<T: Clone + Eq> ObservedClosure<T> {
    #[implements("FR-166-AC-8")]
    fn observe<S, F>(&mut self, observation: &SampleObservation<'_, S, T, F>) -> bool {
        if let (Some(source), Some(incoming)) = (self.previous, observation.incoming) {
            for edge in self.outgoing[source].iter_mut().flatten() {
                if !edge.taken
                    && edge.destination == incoming.key
                    && edge.transition == incoming.transition
                {
                    edge.taken = true;
                    self.untaken -= 1;
                }
            }
        }
        let (at, repeated) = match self.visited.get(observation.key) {
            Some(at) => (*at, true),
            None => {
                let at = self.outgoing.len();
                self.visited.insert(observation.key.clone(), at);
                self.outgoing.push(None);
                self.unexpanded += 1;
                (at, false)
            }
        };
        self.previous = Some(at);
        let SampleExpansion::Complete { successors, .. } = &observation.expansion else {
            return false;
        };
        if self.outgoing[at].is_none() {
            let edges: Vec<_> = successors
                .iter()
                .map(|successor| ObservedEdge {
                    transition: successor.transition.clone(),
                    destination: successor.key.clone(),
                    taken: false,
                })
                .collect();
            self.unexpanded -= 1;
            self.untaken += edges.len();
            self.outgoing[at] = Some(edges);
        }
        repeated && self.unexpanded == 0 && self.untaken == 0
    }
}

/// Phase 0 of one run.
pub(super) struct Phase<'r, 'a> {
    pub(super) system: &'r ModelSystem<'a>,
    pub(super) limits: &'r ModelCheckLimits,
    pub(super) horizon: Option<usize>,
    pub(super) seed: u64,
    pub(super) budgets: Budgets,
    /// The expansions phase 0's walks share: each state is expanded once.
    pub(super) walks: WalkMemo,
}

impl Phase<'_, '_> {
    /// Run phase 0 for `instances`, the `possible` item instances of the
    /// request, retaining its accumulated walk evidence when a cancellation, a value limit or an
    /// overflowing trace index stopped it, before the first walk in the last
    /// case.
    #[implements("FR-621-AC-37")]
    pub(super) fn run(
        &self,
        instances: &[&InstanceView<'_>],
        starts: &[ModelSimState],
        started: &mut bool,
        mut accounting: Option<
            &mut Result<
                fsl_replay_base::outcome::accounting::ItemAccounting,
                fsl_replay_base::outcome::accounting::AccountingError,
            >,
        >,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(Sampled, Option<Halt>), ModelCheckRefusal> {
        let samples = self.limits.witness_samples;
        let mut sampled = Sampled::default();
        if samples == 0 || instances.is_empty() {
            return Ok((sampled, None));
        }
        let count = starts.len();
        // The greatest trace index, with checked arithmetic, before any walk.
        if !trace_indices_fit(count, samples) {
            return Ok((
                sampled,
                Some(stopped(ModelCheckLimit::WitnessSamples, samples)),
            ));
        }
        let sampler = sampler()?;
        let mut truths = TruthMemo::new(self.system.input().cache_owner().clone());
        let mut targets: Vec<Target<'_>> = Vec::with_capacity(instances.len());
        for view in instances {
            let Some((_, Some(target))) = view
                .predicates
                .iter()
                .find(|(role, _)| *role == PredicateRole::Target)
            else {
                return Err(fault("possible-has-a-target"));
            };
            targets.push((*target, PredicateRole::Target, view.over.as_ref()));
            sampled.witnesses.insert(
                (view.item, view.instance),
                (0..count).map(|_| None).collect(),
            );
            sampled.stopped.insert((view.item, view.instance), 0);
        }
        for (initial, start) in starts.iter().enumerate() {
            let mut pending: Vec<usize> = (0..instances.len()).collect();
            let mut walk_index = 0;
            while walk_index < samples && !pending.is_empty() {
                if let Some(halt) = cancelled(ctx) {
                    return Ok((sampled, Some(halt)));
                }
                let asked: Vec<Target<'_>> = pending.iter().map(|index| targets[*index]).collect();
                let trace = trace_index(initial, samples, walk_index)?;
                *started = true;
                super::capture_accounting(accounting.as_deref_mut(), |record| {
                    record.set_sampling(self.seed, Some(samples))?;
                    record.set_limit(
                        ModelCheckLimit::MaxWalkSteps.as_str(),
                        self.limits.max_walk_steps,
                    )
                });
                let walk =
                    match self.walk(&sampler, start, trace, &asked, &pending, &mut truths, ctx)? {
                        Ok(walk) => walk,
                        Err(halt) => return Ok((sampled, Some(halt))),
                    };
                let mut still = Vec::with_capacity(pending.len());
                for (index, found) in pending.into_iter().zip(&walk.found) {
                    let view = instances[index];
                    let key = (view.item, view.instance);
                    match found {
                        Some(Found::Target(position)) => {
                            let steps = match walk
                                .steps
                                .iter()
                                .take(*position)
                                .map(|step| step.copy_within(ctx.bounds(), ctx.builder()))
                                .collect::<Result<Vec<_>, _>>()
                            {
                                Ok(steps) => steps,
                                Err(stop) => return Ok((sampled, Some(kernel_halt(stop, ctx)?))),
                            };
                            let path = ModelPath {
                                initial: u32::try_from(initial)
                                    .map_err(|_| fault("initial-index-fits-u32"))?,
                                steps,
                            };
                            if let Some(slot) = sampled
                                .witnesses
                                .get_mut(&key)
                                .and_then(|slots| slots.get_mut(initial))
                            {
                                // The walk this instance would draw alone
                                // ends at its target: `Reached`, whatever
                                // ended the shared walk.
                                *slot = Some(GraphWitness {
                                    path,
                                    source: WitnessSource::Sampled(SampleProvenance {
                                        stopped: StopReason::Reached,
                                        ..walk
                                            .provenance
                                            .clone()
                                            .ok_or_else(|| fault("target-walk-has-provenance"))?
                                    }),
                                });
                            }
                        }
                        Some(Found::Unreadable) => still.push(index),
                        None => {
                            if walk.budget_stopped {
                                if let Some(count) = sampled.stopped.get_mut(&key) {
                                    *count = count.saturating_add(1);
                                    super::capture_accounting(
                                        accounting.as_deref_mut(),
                                        |record| {
                                            record.mark_reached(
                                                ModelCheckLimit::MaxWalkSteps.as_str(),
                                            )
                                        },
                                    );
                                }
                            }
                            still.push(index);
                        }
                    }
                }
                pending = still;
                walk_index += 1;
            }
        }
        Ok((sampled, None))
    }

    /// Walk `trace` from `initial`, reading each of `targets` at every state
    /// it visits until each has found its target or an unreadable value.
    #[allow(
        clippy::too_many_arguments,
        reason = "one walk reads its draw, its targets, the shared truth cache and the route context"
    )]
    fn walk(
        &self,
        sampler: &DefinitionRef,
        initial: &ModelSimState,
        trace: u64,
        targets: &[Target<'_>],
        target_indices: &[usize],
        truths: &mut TruthMemo,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Walk, Halt>, ModelCheckRefusal> {
        let mut found: Vec<Option<Found>> = vec![None; targets.len()];
        let mut halt: Option<Result<Halt, ModelCheckRefusal>> = None;
        let mut position = 0;
        let mut closure = ObservedClosure::<ModelTransition>::default();
        let walked = sample_model_walk_observed_keyed(
            self.system,
            initial,
            ModelWalkSettings {
                position_limit: BOUND_POSITIONS,
                sampler,
                seed: self.seed,
                trace,
                max_steps: step_ceiling(self.limits, self.horizon),
            },
            &self.walks,
            |observation, ctx| {
                let state = observation.state;
                let key = observation.key;
                let here = position;
                position += 1;
                if let Some(cancel) = cancelled(ctx) {
                    halt = Some(Ok(cancel));
                    return ObserverDecision::Stop;
                }
                let open: Vec<usize> = (0..targets.len())
                    .filter(|index| found[*index].is_none())
                    .collect();
                let mut known = Vec::with_capacity(open.len());
                let mut missing = Vec::new();
                for index in &open {
                    let reading = match truths.get(key, target_indices[*index], ctx) {
                        Ok(reading) => reading,
                        Err(stop) => {
                            halt = Some(kernel_halt(stop, ctx));
                            return ObserverDecision::Stop;
                        }
                    };
                    if reading.is_none() {
                        missing.push(*index);
                    }
                    known.push(reading);
                }
                let asked: Vec<Target<'_>> = missing.iter().map(|index| targets[*index]).collect();
                let evaluated = if asked.is_empty() {
                    Ok(Vec::new())
                } else {
                    self.system.state_graph_predicates(state, &asked, ctx)
                };
                let mut readings = match evaluated {
                    Ok(readings) => readings,
                    Err(stop) => {
                        halt = Some(expansion_stop(stop, self.budgets, ctx));
                        return ObserverDecision::Stop;
                    }
                }
                .into_iter();
                for (index, truth) in open.into_iter().zip(known) {
                    let reading = if let Some(truth) = truth {
                        if truth {
                            PredicateReading::True
                        } else {
                            PredicateReading::False
                        }
                    } else {
                        let Some(reading) = readings.next() else {
                            halt = Some(Err(fault("one-reading-per-target")));
                            return ObserverDecision::Stop;
                        };
                        truths.retain(key, target_indices[index], &reading);
                        reading
                    };
                    found[index] = match reading {
                        PredicateReading::True => Some(Found::Target(here)),
                        PredicateReading::False => None,
                        PredicateReading::Undefined { .. } | PredicateReading::Refused(_) => {
                            Some(Found::Unreadable)
                        }
                    };
                }
                if found.iter().all(Option::is_some) {
                    return ObserverDecision::Stop;
                }
                if closure.observe(observation) {
                    return ObserverDecision::Stop;
                }
                ObserverDecision::Continue
            },
            ctx,
        );
        if let Some(halt) = halt {
            return halt.map(Err);
        }
        let (trace_steps, provenance) = match walked {
            Ok(ObservedSample::Completed(trace)) => {
                let provenance = trace
                    .provenance
                    .ok_or_else(|| fault("sampled-trace-has-provenance"))?;
                (trace.steps, Some(provenance))
            }
            Ok(ObservedSample::ObserverStopped(prefix)) => {
                let provenance = found
                    .iter()
                    .any(|found| matches!(found, Some(Found::Target(_))))
                    .then(|| SampleProvenance {
                        seed: self.seed,
                        trace,
                        sampler: sampler.clone(),
                        stopped: StopReason::Reached,
                    });
                (prefix.steps, provenance)
            }
            Err(NotSimulated::KeyEncoding(refusal)) => {
                return Err(ModelCheckRefusal::Encoding(refusal));
            }
            // A stop of the walk stops phase 0; it is no fault.
            Err(NotSimulated::Stopped(stop)) => return Ok(Err(Halt::Stopped(stop))),
            Err(NotSimulated::KernelFailure(stop)) => {
                return expansion_stop(stop, self.budgets, ctx).map(Err)
            }
            Err(_) => return Err(fault("phase-zero-walk-samples")),
        };
        let budget_stopped = provenance.as_ref().is_some_and(|provenance| {
            budget_is_ceiling(self.limits, self.horizon)
                && provenance.stopped == StopReason::StepLimit
        });
        let steps: Vec<ModelStep> = trace_steps
            .into_iter()
            .map(|step| ModelStep {
                transition: step.transition,
                post_state: step.key,
                delay: None,
            })
            .collect();
        Ok(Ok(Walk {
            found,
            steps,
            budget_stopped,
            provenance,
        }))
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::CancelCause;
    use filament_exact::{NodeKey, ValueType};
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::declaration::TypeEnvironment;
    use fsl_eval::simulation::model::ClauseOutcome;
    use fsl_eval::simulation::test_route::with_ctx;
    use fsl_eval::simulation::{
        sample_request, sample_request_observed, Expansion, ExpansionFailure, InitialStream, Plain,
        SampleRequest, TransitionSystem,
    };
    use fsl_replay_base::limits::model_check_limits::DEFAULT_WITNESS_SAMPLES;
    use fsl_replay_base::model_check::limits::DEFAULT_WITNESS_SEED;
    use ix_trace_rs::trace;
    use serde::Serialize;

    use super::*;

    #[derive(Serialize)]
    struct Graph(Vec<Vec<(usize, usize)>>);

    impl TransitionSystem for Graph {
        type State = usize;
        type TransitionId = usize;
        type Key = usize;
        type Finding = ();

        type InitialError = std::convert::Infallible;

        fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
            Plain(std::iter::once(Ok(0)))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn successors(
            &self,
            state: &Self::State,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure>
        {
            Ok(Expansion {
                successors: self.0[*state].to_vec(),
                findings: Vec::new(),
            })
        }
    }

    struct StopsAtOne;

    impl TransitionSystem for StopsAtOne {
        type State = usize;
        type TransitionId = usize;
        type Key = usize;
        type Finding = &'static str;

        type InitialError = std::convert::Infallible;

        fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
            Plain(std::iter::once(Ok(0)))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn successors(
            &self,
            state: &Self::State,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure>
        {
            if *state == 1 {
                return Err(ExpansionFailure::fault(CatalogCode::new(
                    "resource_exhausted",
                    "insufficient-next-charge",
                )));
            }
            Ok(Expansion {
                successors: vec![(17, 1)],
                findings: vec!["expanded-zero"],
            })
        }

        fn state_findings(
            &self,
            state: &Self::State,
            _ctx: &mut EvalContext<'_>,
        ) -> Option<Result<Vec<Self::Finding>, ExpansionFailure>> {
            Some(Ok(if *state == 1 {
                vec!["stopped-one"]
            } else {
                vec!["state-zero"]
            }))
        }
    }

    fn closed_walk_steps(graph: &Graph, trace: u64, ceiling: usize) -> usize {
        let sampler =
            DefinitionRef::new("filament", "filament.simulation.sampler/v1").expect("sampler");
        let domains: &[(NodeKey, &ValueType)] = &[];
        let types = TypeEnvironment::default();
        let mut closure = ObservedClosure::<usize>::default();
        let result = with_ctx(|ctx| {
            sample_request_observed(
                graph,
                SampleRequest {
                    domains,
                    types: &types,
                    position_limit: BOUND_POSITIONS,
                    sampler: &sampler,
                    seed: DEFAULT_WITNESS_SEED,
                    trace,
                    max_steps: ceiling,
                    identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
                },
                |observation, _ctx| {
                    if closure.observe(observation) {
                        ObserverDecision::Stop
                    } else {
                        ObserverDecision::Continue
                    }
                },
                ctx,
            )
        })
        .expect("sample request is bounded");
        let ObservedSample::ObserverStopped(prefix) = result else {
            panic!("walk did not prove closure before its ceiling");
        };
        prefix.steps.len()
    }

    /// FR-101-AC-23: an observer that continues preserves the ordinary trace,
    /// including its findings and sampler provenance.
    #[trace("FR-101-AC-23")]
    #[test]
    fn an_observer_that_continues_preserves_the_sampled_trace() {
        let graph = Graph(vec![
            vec![(1, 1), (2, 2)],
            vec![(0, 0), (2, 2), (3, 3)],
            vec![(0, 0), (1, 1), (3, 3)],
            vec![(0, 0), (2, 2)],
        ]);
        let sampler =
            DefinitionRef::new("filament", "filament.simulation.sampler/v1").expect("sampler");
        let domains: &[(NodeKey, &ValueType)] = &[];
        let types = TypeEnvironment::default();
        let request = || SampleRequest {
            domains,
            types: &types,
            position_limit: BOUND_POSITIONS,
            sampler: &sampler,
            seed: DEFAULT_WITNESS_SEED,
            trace: 19,
            max_steps: 32,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
        };
        let ordinary = with_ctx(|ctx| {
            sample_request(
                &graph,
                domains,
                &types,
                BOUND_POSITIONS,
                &sampler,
                DEFAULT_WITNESS_SEED,
                19,
                32,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                ctx,
            )
        })
        .expect("ordinary trace");
        let observed = with_ctx(|ctx| {
            sample_request_observed(&graph, request(), |_, _| ObserverDecision::Continue, ctx)
        })
        .expect("observed trace");
        let ObservedSample::Completed(observed) = observed else {
            panic!("always-continue observer must complete");
        };
        assert_eq!(observed.initial, ordinary.initial);
        assert_eq!(observed.steps, ordinary.steps);
        assert_eq!(observed.provenance, ordinary.provenance);
        assert_eq!(observed.findings.len(), ordinary.findings.len());
        for (actual, expected) in observed.findings.iter().zip(&ordinary.findings) {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.depth, expected.depth);
            assert_eq!(actual.findings, expected.findings);
        }
    }

    /// FR-101-AC-23: observers receive a stopped state's cause and can stop
    /// with a prefix that does not become a completed trace.
    #[trace("FR-101-AC-23")]
    #[test]
    fn observer_sees_stopped_expansions_before_the_sample_ends() {
        let sampler =
            DefinitionRef::new("filament", "filament.simulation.sampler/v1").expect("sampler");
        let domains: &[(NodeKey, &ValueType)] = &[];
        let types = TypeEnvironment::default();
        let mut saw_stop = false;
        let mut observations = 0;
        let observed = with_ctx(|ctx| {
            sample_request_observed(
                &StopsAtOne,
                SampleRequest {
                    domains,
                    types: &types,
                    position_limit: BOUND_POSITIONS,
                    sampler: &sampler,
                    seed: DEFAULT_WITNESS_SEED,
                    trace: 0,
                    max_steps: 4,
                    identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
                },
                |observation, _ctx| {
                    observations += 1;
                    match &observation.expansion {
                        SampleExpansion::Stopped(stop) => {
                            saw_stop = true;
                            assert_eq!(observation.step, 1);
                            assert_eq!(*observation.state, 1);
                            let incoming =
                                observation.incoming.expect("one edge reaches state one");
                            assert_eq!(incoming.transition, 17);
                            assert_eq!(incoming.ordinal, 0);
                            assert_eq!(incoming.key.as_bytes(), b"1");
                            assert_eq!(
                                stop.catalog_code(),
                                CatalogCode::new("resource_exhausted", "insufficient-next-charge")
                            );
                            ObserverDecision::Stop
                        }
                        SampleExpansion::Complete { .. } => ObserverDecision::Continue,
                    }
                },
                ctx,
            )
        })
        .expect("sample request is bounded");
        let ObservedSample::ObserverStopped(prefix) = observed else {
            panic!("observer stop must return a prefix");
        };
        assert!(saw_stop);
        let initial = StateKey::from_canonical_bytes(b"0".to_vec());
        let stopped = StateKey::from_canonical_bytes(b"1".to_vec());
        assert_eq!(observations, 2, "the observer stopped before another draw");
        assert_eq!(prefix.initial, initial);
        assert_eq!(
            prefix.steps,
            vec![fsl_eval::simulation::SimulationTraceStep {
                transition: 17,
                ordinal: 0,
                key: stopped.clone(),
            }]
        );
        let expected_findings = vec![
            fsl_eval::simulation::StateFindings {
                state: initial,
                depth: 0,
                findings: fsl_foundation::NonEmptyVec::new("expanded-zero", []),
            },
            fsl_eval::simulation::StateFindings {
                state: stopped,
                depth: 1,
                findings: fsl_foundation::NonEmptyVec::new("stopped-one", []),
            },
        ];
        assert_eq!(prefix.findings.len(), expected_findings.len());
        for (actual, expected) in prefix.findings.iter().zip(&expected_findings) {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.depth, expected.depth);
            assert_eq!(actual.findings, expected.findings);
        }
    }

    /// FR-166-AC-2: each seeded walk closes the complete 9-state/18-edge
    /// worked graph within 512 transitions; record and bound the total work.
    #[trace("FR-166-AC-2", "FR-166-AC-7")]
    #[test]
    fn observed_closure_bounds_the_nine_state_worked_graph() {
        let mut edges = vec![Vec::new(); 9];
        for version_a in 0..3 {
            for version_b in 0..3 {
                let state = version_a * 3 + version_b;
                edges[state] = vec![
                    (0, ((version_a + 1) % 3) * 3 + version_b),
                    (1, version_a * 3 + (version_b + 1) % 3),
                ];
            }
        }
        let graph = Graph(edges);
        assert_eq!(graph.0.len(), 9);
        assert_eq!(graph.0.iter().map(Vec::len).sum::<usize>(), 18);
        let steps: Vec<usize> = (0..DEFAULT_WITNESS_SAMPLES)
            .map(|trace| closed_walk_steps(&graph, trace, 512))
            .collect();
        assert_eq!(steps.len(), DEFAULT_WITNESS_SAMPLES as usize);
        assert!(steps.iter().all(|steps| *steps <= 512), "{steps:?}");
        let total: usize = steps.iter().sum();
        assert!(total <= 64 * 512, "total sampled steps: {total}");
        assert_eq!(total, 3450, "total sampled steps: {steps:?}");
    }

    /// FR-166-AC-8: a seeded walk closes only after all outgoing edges of the
    /// visited subgraph have been taken, within the published 256-step cap.
    #[trace("FR-166-AC-8")]
    #[test]
    fn observed_closure_bounds_the_four_state_ten_edge_graph() {
        let graph = Graph(vec![
            vec![(1, 1), (2, 2)],
            vec![(0, 0), (2, 2), (3, 3)],
            vec![(0, 0), (1, 1), (3, 3)],
            vec![(0, 0), (2, 2)],
        ]);
        assert_eq!(graph.0.len(), 4);
        assert_eq!(graph.0.iter().map(Vec::len).sum::<usize>(), 10);
        let steps: Vec<usize> = (0..DEFAULT_WITNESS_SAMPLES)
            .map(|trace| closed_walk_steps(&graph, trace, 256))
            .collect();
        assert_eq!(steps.len(), DEFAULT_WITNESS_SAMPLES as usize);
        assert!(steps.iter().all(|steps| *steps <= 256), "{steps:?}");
        let total: usize = steps.iter().sum();
        assert!(total <= 64 * 256, "total sampled steps: {total}");
        assert_eq!(total, 1892, "total sampled steps: {steps:?}");
    }

    /// FR-166-AC-8: at every step the closure stop agrees with its definition
    /// read afresh from the whole trace: a repeated state, and every outgoing
    /// edge of every visited state taken. The graphs hold self loops,
    /// parallel edges and a state with no way out.
    #[trace("FR-166-AC-8")]
    #[test]
    fn observed_closure_agrees_with_its_definition_at_every_step() {
        type Edge = (usize, usize, usize);
        let graphs = [
            vec![vec![(0, 0)]],
            vec![vec![(0, 1), (0, 1), (1, 0)], vec![(0, 0), (1, 1)]],
            vec![vec![(0, 1), (1, 2)], vec![(0, 0)], vec![(0, 2)]],
            vec![
                vec![(0, 1), (1, 3)],
                vec![(0, 2), (1, 0)],
                vec![(0, 0), (1, 2)],
                vec![(0, 1), (1, 1), (2, 3)],
            ],
        ];
        let sampler =
            DefinitionRef::new("filament", "filament.simulation.sampler/v1").expect("sampler");
        let types = TypeEnvironment::default();
        for (number, graph) in graphs.into_iter().map(Graph).enumerate() {
            for trace in 0..16 {
                let mut closure = ObservedClosure::<usize>::default();
                let mut visited = std::collections::BTreeSet::<usize>::new();
                let mut taken = std::collections::BTreeSet::<Edge>::new();
                let mut previous = None;
                let mut closed = 0;
                with_ctx(|ctx| {
                    sample_request_observed(
                        &graph,
                        SampleRequest {
                            domains: &[],
                            types: &types,
                            position_limit: BOUND_POSITIONS,
                            sampler: &sampler,
                            seed: DEFAULT_WITNESS_SEED,
                            trace,
                            max_steps: 64,
                            identity:
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                        },
                        |observation, _ctx| {
                            let state = *observation.state;
                            if let (Some(source), Some(step)) = (previous, observation.incoming) {
                                taken.insert((source, step.transition, state));
                            }
                            previous = Some(state);
                            let repeated = !visited.insert(state);
                            let expected = repeated
                                && visited.iter().all(|source| {
                                    graph.0[*source]
                                        .iter()
                                        .all(|(edge, to)| taken.contains(&(*source, *edge, *to)))
                                });
                            assert_eq!(
                                closure.observe(observation),
                                expected,
                                "graph {number}, trace {trace}, step {}",
                                observation.step
                            );
                            closed += usize::from(expected);
                            ObserverDecision::Continue
                        },
                        ctx,
                    )
                })
                .expect("sample request is bounded");
                if number != 2 {
                    assert!(closed > 0, "graph {number}, trace {trace} never closes");
                }
            }
        }
    }

    /// A cached truth belongs only to its state and target instance.
    #[trace("FR-166-AC-1")]
    #[test]
    fn truth_memo_separates_states_and_target_instances() {
        let mut memo = TruthMemo::new(fsl_foundation::cache::cache_owner(64 * 1024 * 1024));
        let zero = StateKey::from_canonical_bytes(b"0".to_vec());
        let one = StateKey::from_canonical_bytes(b"1".to_vec());
        memo.retain(&zero, 0, &PredicateReading::False);
        memo.retain(&zero, 1, &PredicateReading::True);
        memo.retain(&one, 0, &PredicateReading::True);
        let retained_bytes = memo.values.owner().live();
        assert!(
            retained_bytes > 0,
            "truth cache retains admitted owner bytes"
        );
        eprintln!(
            "QSL4938 storage-measure route=fsl-engine-explicit owner=TruthMemo retained_bytes={retained_bytes} retained_entries=3 location=fsl-engine-explicit/src/model_check/state_graph/sample.rs::truth_memo_separates_states_and_target_instances"
        );
        with_ctx(|ctx| {
            assert_eq!(memo.get(&zero, 0, ctx), Ok(Some(false)));
            assert_eq!(memo.get(&zero, 1, ctx), Ok(Some(true)));
            assert_eq!(memo.get(&one, 0, ctx), Ok(Some(true)));
            assert_eq!(memo.get(&one, 1, ctx), Ok(None));
        });
    }

    /// An unreadable result is evaluated again, never reused as truth.
    #[trace("FR-166-AC-1", "FR-166-AC-5")]
    #[test]
    fn truth_memo_does_not_retain_unreadable_results() {
        let mut memo = TruthMemo::new(fsl_foundation::cache::cache_owner(64 * 1024 * 1024));
        let key = StateKey::from_canonical_bytes(b"0".to_vec());
        memo.retain(
            &key,
            0,
            &PredicateReading::Refused(std::sync::Arc::new(ClauseOutcome::NotBoolean)),
        );
        memo.retain(
            &key,
            1,
            &PredicateReading::Undefined {
                cause: fsl_eval::temporal::UndefinedCause::Family(
                    filament_semantic_value::catalog::UndefinedRecord {
                        reason: filament_semantic_value::catalog::UndefinedReason::AbsentKey,
                        fields: BTreeMap::new(),
                    },
                ),
                location: None,
            },
        );
        with_ctx(|ctx| {
            assert_eq!(memo.get(&key, 0, ctx), Ok(None));
            assert_eq!(memo.get(&key, 1, ctx), Ok(None));
        });
        assert!(memo.values.is_empty());
        assert_eq!(memo.values.owner().live(), 0);
    }

    /// Retention denial leaves no allocated cache entry and permits fallback.
    #[trace("FR-166-AC-1", "FR-166-AC-4")]
    #[test]
    fn truth_memo_admits_storage_before_retaining_keys() {
        let mut memo = TruthMemo::new(fsl_foundation::cache::cache_owner(0));
        let key = StateKey::from_canonical_bytes(b"0".to_vec());
        memo.retain(&key, 0, &PredicateReading::False);
        with_ctx(|ctx| assert_eq!(memo.get(&key, 0, ctx), Ok(None)));
        assert!(memo.values.is_empty());
        assert_eq!(memo.values.owner().live(), 0);
    }

    /// Cache hits continue to observe cancellation.
    #[trace("FR-166-AC-4")]
    #[test]
    fn truth_memo_hits_observe_cancellation() {
        let mut memo = TruthMemo::new(fsl_foundation::cache::cache_owner(64 * 1024 * 1024));
        let key = StateKey::from_canonical_bytes(b"0".to_vec());
        memo.retain(&key, 0, &PredicateReading::False);
        with_ctx(|ctx| {
            assert_eq!(memo.get(&key, 0, ctx), Ok(Some(false)));
            ctx.bounds().cancel().cancel(CancelCause::Requested);
            assert_eq!(
                memo.get(&key, 0, ctx),
                Err(Stop::Cancelled {
                    cause: CancelCause::Requested
                })
            );
        });
    }
}
