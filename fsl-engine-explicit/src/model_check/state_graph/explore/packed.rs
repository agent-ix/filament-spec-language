// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact bounded Possible discovery over compiled scalar rows.

use std::borrow::Borrow;
use std::hash::{Hash, Hasher};
use std::time::{Duration, Instant};

use fsl_engine_kernel::model_check::runtime_contract::{
    Insertion, StateStore, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::ExactStateStore;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::native_ir::{NativeParentOrdinal, NativeRank};
use fsl_eval::simulation::model::{BoundNativeScalarRelation, ModelSimState};
use fsl_eval::simulation::runtime_contract::ActionOccurrence;
use fsl_eval::simulation::{StateKey, SubjectSystem};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use ix_trace_rs::implements;

use super::{
    cancelled, empty, expansion_stop, fault, key_refusal, stopped, widen, Exploration, Explored,
    ExploredStateGraph, GraphEdge, GraphNode, Halt, Initial, ModelCheckLimit, ModelCheckRefusal,
    OpenCause, ParentLink, RunEnd, StateGraphNodeIndex,
};
use crate::model_check::check::{native_preparation_refusal, native_scalar_plan_refusal};
use crate::model_check::native_prepare::{
    prepare_profile, NativePreparationLimits, NativePreparationRoute, PreparationMeter,
};
use crate::model_check::state_graph::{capture_stop, IncompleteCause, StateGraphPhase};

impl Exploration<'_, '_, '_> {
    #[implements("FR-1070-AC-1", "FR-167-AC-2")]
    pub(in crate::model_check::state_graph) fn try_packed(
        &self,
        initial: &Initial,
        observe: Option<&dyn Fn(StateGraphPhase, Duration)>,
        accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Explored>, ModelCheckRefusal> {
        let (Some(horizon), [(0, root)], [_]) = (
            self.horizon,
            initial.nodes.as_slice(),
            initial.declarations.as_slice(),
        ) else {
            return Ok(None);
        };
        let input = self.system.input();
        if input.native_kernel_compiler().is_none()
            || !input.permits_untimed_native_invariant()
            || input.independent_evidence_requested()
            || !self.system.native_fixed_population_preflight()
        {
            return Ok(None);
        }
        let Some(word) = self
            .system
            .native_scalar_word(root, ctx)
            .map_err(ModelCheckRefusal::StateUnobservable)?
        else {
            return Ok(None);
        };
        let compiled = |elapsed| {
            if let Some(observe) = observe {
                observe(StateGraphPhase::Compilation, elapsed);
            }
        };
        let mut meter = PreparationMeter::new(NativePreparationLimits::default(), ctx.bounds());
        let preparation = prepare_profile(
            self.system,
            &mut meter,
            ctx,
            |ir| {
                ir.layout.objects.len() == 1
                    && ir.layout.bit_len <= 64
                    && ir.homogeneous_scalar_receivers()
                    && self.system.native_scalar_actions_match(ir)
            },
            observe.map(|_| &compiled as &dyn Fn(Duration)),
        )
        .map_err(native_preparation_refusal)?;
        if preparation != NativePreparationRoute::Native {
            return Ok(None);
        }
        let lowering = observe.map(|_| Instant::now());
        let relation = self.system.native_scalar_relation(word, ctx);
        if let Some(lowering) = lowering {
            compiled(lowering.elapsed());
        }
        let Some(relation) = relation.map_err(native_scalar_plan_refusal)? else {
            return Ok(None);
        };
        let start = observe.map(|_| Instant::now());
        let result = self.run_packed(root, word, horizon, &relation, accounting, ctx);
        if let Some((start, observe)) = start.zip(observe) {
            observe(StateGraphPhase::PackedExploration, start.elapsed());
        }
        result.map(Some)
    }

    #[implements("FR-101-AC-1", "FR-167-AC-2", "FR-1097-AC-8")]
    fn run_packed(
        &self,
        initial: &ModelSimState,
        word: u64,
        horizon: usize,
        relation: &BoundNativeScalarRelation,
        mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Explored, ModelCheckRefusal> {
        let key = self
            .system
            .canonical_state_key(initial, ctx)
            .map_err(key_refusal)?;
        let mut walk = PackedWalk {
            graph: empty(RunEnd::Completed),
            store: ExactStateStore::new(self.limits.limits.max_states),
            transitions: Vec::new(),
            discovery: Vec::new(),
        };
        walk.graph.packed_discovery = true;
        let position = StateGraphNodeIndex(0);
        match walk
            .store
            .discover_root(&word, || Ok(PackedKey { word, position }))
        {
            Ok(Insertion::New(root)) => {
                push_node(&mut walk.graph, key, 0, None);
                walk.graph.initial.push(position);
                walk.discovery.push(root);
            }
            Err(error) if error.code == StoreErrorCode::Allocation => {
                let halt = Halt::Incomplete(IncompleteCause::ResourceExhausted);
                capture_stop(accounting.as_deref_mut(), &halt);
                walk.graph.end = halt.into_end(ctx)?;
            }
            _ => return Err(fault("packed-state-graph-root-admitted-once")),
        }
        let mut at = 0;
        while let Some(&id) = walk.discovery.get(at) {
            let root = (at == 0).then_some(initial);
            if let Err(halt) = self.visit_packed(&mut walk, id, root, horizon, relation, ctx)? {
                capture_stop(accounting.as_deref_mut(), &halt);
                for index in at..walk.graph.nodes.len() {
                    walk.graph
                        .open
                        .insert(StateGraphNodeIndex(index), OpenCause::NotExpanded);
                }
                walk.graph.end = halt.into_end(ctx)?;
                break;
            }
            at += 1;
        }
        walk.graph.stats = self.stats(&walk.graph, walk.graph.edges.len());
        Ok(Explored {
            graph: walk.graph,
            deadlock: None,
            reduced: false,
            partial_order_reduced: false,
            fingerprint_key_inputs: 0,
            replay: None,
        })
    }

    fn visit_packed(
        &self,
        walk: &mut PackedWalk,
        id: StoreProductStateId,
        root: Option<&ModelSimState>,
        horizon: usize,
        relation: &BoundNativeScalarRelation,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), Halt>, ModelCheckRefusal> {
        if let Some(halt) = cancelled(ctx) {
            return Ok(Err(halt));
        }
        let PackedKey { word, position } = walk
            .store
            .with_key(id, |key| *key)
            .map_err(|_| fault("packed-state-graph-parent-published"))?;
        let at = position.index();
        let parent = NativeParentOrdinal(at as u128);
        let restored;
        let state = if let Some(root) = root {
            root
        } else {
            restored = match self.system.native_scalar_state(word, ctx) {
                Ok(Some(state)) => state,
                Ok(None) => return Err(fault("packed-state-graph-row-decodes")),
                Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
            };
            &restored
        };
        if let Err(halt) = self.label_node(&mut walk.graph, at, state, ctx)? {
            return Ok(Err(halt));
        }
        let depth = walk.graph.nodes[at].depth;
        if depth >= widen(horizon) {
            relation.expand(parent, word, &mut |_, _| {
                walk.graph
                    .open
                    .insert(StateGraphNodeIndex(at), OpenCause::MaxDepth);
                false
            });
            return Ok(Ok(()));
        }
        let mut stopped = None;
        relation.expand(parent, word, &mut |action, successor| {
            let outcome = self.admit_packed(
                walk,
                (id, position),
                (action, successor),
                depth + 1,
                relation,
                ctx,
            );
            let keep_going = matches!(outcome, Ok(Ok(())));
            if !keep_going {
                stopped = Some(outcome);
            }
            keep_going
        });
        stopped.unwrap_or(Ok(Ok(())))
    }

    #[implements("FR-1097-AC-8")]
    fn admit_packed(
        &self,
        walk: &mut PackedWalk,
        (parent, source): (StoreProductStateId, StateGraphNodeIndex),
        (occurrence, successor): (ActionOccurrence, u64),
        depth: u64,
        relation: &BoundNativeScalarRelation,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<(), Halt>, ModelCheckRefusal> {
        let edge = walk.graph.edges.len();
        if edge >= self.limits.limits.max_transitions {
            return Ok(Err(stopped(
                ModelCheckLimit::MaxTransitions,
                widen(self.limits.limits.max_transitions),
            )));
        }
        let existing = walk
            .store
            .lookup(&successor)
            .map_err(|_| fault("packed-state-graph-lookup"))?;
        let target = if let Some(existing) = existing {
            walk.store
                .with_key(existing, |key| key.position)
                .map_err(|_| fault("packed-state-graph-target-published"))?
        } else {
            if walk.store.len() >= walk.store.max_states() {
                return Ok(Err(stopped(
                    ModelCheckLimit::MaxStates,
                    widen(walk.store.max_states()),
                )));
            }
            let key = self
                .system
                .native_scalar_state_key(successor, ctx)
                .map_err(native_scalar_plan_refusal)?
                .ok_or_else(|| fault("packed-state-graph-successor-decodes"))?;
            if let Some(halt) = self.retain_successor(key.as_bytes().len(), ctx)? {
                return Ok(Err(halt));
            }
            let predecessor = walk
                .store
                .step_predecessor(parent, occurrence, NativeRank::Absent, None, None)
                .map_err(|_| fault("packed-state-graph-parent-in-same-store"))?;
            let position = StateGraphNodeIndex(walk.graph.nodes.len());
            let packed = PackedKey {
                word: successor,
                position,
            };
            match walk.store.insert(packed, predecessor) {
                Ok(Insertion::New(new)) => {
                    push_node(&mut walk.graph, key, depth, Some(ParentLink::Edge(edge)));
                    walk.discovery.push(new);
                    position
                }
                Err(error) if error.code == StoreErrorCode::Allocation => {
                    return Ok(Err(Halt::Incomplete(IncompleteCause::ResourceExhausted)));
                }
                _ => return Err(fault("packed-state-graph-publishes-new-row-once")),
            }
        };
        let action_index = usize::try_from(occurrence.ordinal().0)
            .map_err(|_| fault("packed-state-graph-action-index-fits-usize"))?;
        if walk.transitions.len() <= action_index {
            walk.transitions.resize(action_index + 1, None);
        }
        let label = &mut walk.transitions[action_index];
        let transition = if let Some(index) = *label {
            index
        } else {
            let transition = relation
                .action(NativeParentOrdinal(source.index() as u128), occurrence)
                .ok_or_else(|| fault("packed-state-graph-action-in-relation"))?;
            let index = walk.graph.transitions.len();
            walk.graph.transitions.push(transition.transition.clone());
            *label = Some(index);
            index
        };
        walk.graph.edges.push(GraphEdge {
            source,
            transition,
            target,
            permutation: None,
        });
        walk.graph.outgoing[source.index()].push(edge);
        Ok(Ok(()))
    }
}

struct PackedWalk {
    graph: ExploredStateGraph,
    store: ExactStateStore<PackedKey>,
    transitions: Vec<Option<usize>>,
    discovery: Vec<StoreProductStateId>,
}

/// The row word is the full exact identity. The graph position is payload.
#[derive(Clone, Copy)]
struct PackedKey {
    word: u64,
    position: StateGraphNodeIndex,
}

impl Borrow<u64> for PackedKey {
    fn borrow(&self) -> &u64 {
        &self.word
    }
}

impl PartialEq for PackedKey {
    fn eq(&self, other: &Self) -> bool {
        self.word == other.word
    }
}

impl Eq for PackedKey {}

impl Hash for PackedKey {
    fn hash<H: Hasher>(&self, hasher: &mut H) {
        self.word.hash(hasher);
    }
}

fn push_node(
    graph: &mut ExploredStateGraph,
    key: StateKey,
    depth: u64,
    parent: Option<ParentLink>,
) {
    graph.nodes.push(GraphNode {
        key: Some(key),
        identity: None,
        depth,
        labels: Vec::new(),
    });
    graph.outgoing.push(Vec::new());
    graph.parent.push(parent);
    graph.root.push(0);
}
