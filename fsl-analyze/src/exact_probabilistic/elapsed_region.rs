// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned elapsed region continuation, quotient and signed values.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use filament_exact::{Cancel, Rational};
use fsl_eval::simulation::model::{DelayClass, ModelSystem, TimedSystem};
use fsl_semantics::check::CheckedProbabilisticClaim;
use ix_trace_rs::implements;
use serde_json::{json, Value as JsonValue};

use super::{
    configured, fault, lattice_undefined, one, zero, Builder, DState, ExactProbLimits, Form, Halt,
    MonitorVerdict, Planned, ProbBuild, ProbKey, ProbProduct, ProductAction, ProductRefusal,
    TraceStep,
};

type SourceKey = Vec<u8>;

#[path = "elapsed_region/long_run.rs"]
pub(crate) mod long_run;

#[path = "elapsed_region/solve.rs"]
mod solve;
pub(crate) use solve::{solve, solve_at, Solution};

#[derive(Clone)]
struct Choice {
    action: ProductAction,
    edges: Vec<(usize, Rational)>,
}

/// Continuation facts derived from the complete source, without a measure.
pub(super) struct SourceGraph {
    lattice: bool,
    product_states: usize,
    keys: Vec<SourceKey>,
    fresh: Vec<bool>,
    choices: Vec<Vec<Choice>>,
    ticks: BTreeSet<(usize, usize)>,
    divergent: BTreeSet<SourceKey>,
}

/// Producer-private continuation metadata for an elapsed product.
pub(crate) struct Analysis {
    source: Rc<SourceGraph>,
    region: bool,
    mixed: bool,
}

/// Build the symbolic elapsed product and its complete source continuation.
#[implements("FR-877-AC-7", "FR-877-AC-8", "FR-877-AC-14")]
pub(crate) fn build<'s, 'a>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: &CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &'s Cancel,
    region: bool,
) -> Result<(ProbBuild, Option<Analysis>), ProductRefusal> {
    match configured(system, timed, claim, limits, cancel, Some(region))?.run_symbolic() {
        Err(shape @ ProductRefusal::TimedFormShape { .. }) => {
            match lattice_undefined(system, claim, limits, cancel, Some(region))? {
                Some(undefined) => Ok((undefined, None)),
                None => Err(shape),
            }
        }
        other => other,
    }
}

#[implements("FR-877-AC-9", "FR-877-AC-12", "FR-877-AC-17")]
fn project(key: &ProbKey) -> Result<SourceKey, ProductRefusal> {
    let key = key
        .certificate_state
        .as_ref()
        .ok_or_else(|| fault("elapsed-key-exists"))?;
    let root: JsonValue =
        serde_json::from_slice(key.as_bytes()).map_err(|_| fault("elapsed-key-json"))?;
    let model = root
        .get(4)
        .and_then(|node| node.get(1))
        .ok_or_else(|| fault("elapsed-model-key"))?;
    let mut clocks = model
        .get(4)
        .and_then(JsonValue::as_array)
        .cloned()
        .ok_or_else(|| fault("elapsed-model-clocks"))?;
    let mut fractions = BTreeSet::new();
    for clock in &clocks {
        if let Some(fraction) = clock
            .get(3)
            .and_then(JsonValue::as_str)
            .and_then(|value| value.parse::<u64>().ok())
        {
            if fraction > 0 {
                fractions.insert(fraction);
            }
        }
    }
    for clock in &mut clocks {
        if let Some(entries) = clock.as_array_mut() {
            if entries.len() == 3 {
                entries.push(json!("0"));
            }
            let fraction = entries
                .get(3)
                .and_then(JsonValue::as_str)
                .and_then(|value| value.parse::<u64>().ok())
                .ok_or_else(|| fault("elapsed-fraction"))?;
            if fraction > 0 {
                entries[3] = json!(fractions.range(..=fraction).count().to_string());
            }
        }
    }
    serde_json::to_vec(&json!([
        model.get(1),
        model.get(2),
        model.get(3),
        clocks,
        root.get(7)
    ]))
    .map_err(|_| fault("elapsed-source-projection"))
}

#[implements("FR-877-AC-14", "FR-877-AC-18")]
fn choices(product: &ProbProduct) -> Vec<Vec<Choice>> {
    product
        .ids()
        .map(|state| {
            let mut groups: Vec<Choice> = Vec::new();
            for edge in product.outgoing(state) {
                if edge.probability.is_zero() {
                    continue;
                }
                if let Some(group) = groups
                    .iter_mut()
                    .find(|choice| super::same_action(&choice.action, &edge.choice))
                {
                    group
                        .edges
                        .push((edge.to.index(), edge.probability.clone()));
                } else {
                    groups.push(Choice {
                        action: edge.choice.clone(),
                        edges: vec![(edge.to.index(), edge.probability.clone())],
                    });
                }
            }
            groups
        })
        .collect()
}

#[implements("FR-877-AC-14", "FR-877-AC-16")]
fn components(
    adjacency: &[Vec<usize>],
    allowed: &BTreeSet<usize>,
    poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
) -> Result<Vec<Vec<usize>>, ProductRefusal> {
    let mut seen = vec![false; adjacency.len()];
    let mut order = Vec::new();
    for root in allowed {
        poll()?;
        if seen[*root] {
            continue;
        }
        seen[*root] = true;
        let mut stack = vec![(*root, 0)];
        while let Some((state, cursor)) = stack.last_mut() {
            poll()?;
            if let Some(next) = adjacency[*state].get(*cursor).copied() {
                *cursor += 1;
                if allowed.contains(&next) && !seen[next] {
                    seen[next] = true;
                    stack.push((next, 0));
                }
            } else {
                let (state, _) = stack.pop().expect("a frame exists");
                order.push(state);
            }
        }
    }
    let mut reverse = vec![Vec::new(); adjacency.len()];
    for state in allowed {
        poll()?;
        for next in &adjacency[*state] {
            if allowed.contains(next) {
                reverse[*next].push(*state);
            }
        }
    }
    seen.fill(false);
    let mut result = Vec::new();
    for root in order.into_iter().rev() {
        poll()?;
        if seen[root] {
            continue;
        }
        let mut component = Vec::new();
        let mut stack = vec![root];
        seen[root] = true;
        while let Some(state) = stack.pop() {
            poll()?;
            component.push(state);
            for next in &reverse[state] {
                if !seen[*next] {
                    seen[*next] = true;
                    stack.push(*next);
                }
            }
        }
        component.sort_unstable();
        result.push(component);
    }
    Ok(result)
}

#[implements("FR-877-AC-14", "FR-877-AC-15")]
fn mecs(
    graph: &[Vec<Choice>],
    allowed: BTreeSet<usize>,
    poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
) -> Result<Vec<Vec<usize>>, ProductRefusal> {
    let mut pending = vec![allowed];
    let mut result = Vec::new();
    while let Some(mut domain) = pending.pop() {
        poll()?;
        loop {
            poll()?;
            let remove: Vec<_> = domain
                .iter()
                .copied()
                .filter(|state| {
                    !graph[*state].iter().any(|choice| {
                        !choice.edges.is_empty()
                            && choice.edges.iter().all(|(to, _)| domain.contains(to))
                    })
                })
                .collect();
            if remove.is_empty() {
                break;
            }
            for state in remove {
                domain.remove(&state);
            }
        }
        if domain.is_empty() {
            continue;
        }
        let mut adjacency = vec![Vec::new(); graph.len()];
        for state in &domain {
            poll()?;
            for choice in &graph[*state] {
                if choice.edges.iter().all(|(to, _)| domain.contains(to)) {
                    adjacency[*state].extend(choice.edges.iter().map(|(to, _)| *to));
                }
            }
        }
        let parts = components(&adjacency, &domain, poll)?;
        if parts.len() == 1 {
            result.push(parts.into_iter().next().unwrap_or_default());
        } else {
            pending.extend(parts.into_iter().map(|part| part.into_iter().collect()));
        }
    }
    result.sort_by_key(|component| component.first().copied());
    Ok(result)
}

#[implements("FR-877-AC-12", "FR-877-AC-16")]
fn backwards(
    adjacency: &[Vec<usize>],
    targets: &BTreeSet<usize>,
    poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
) -> Result<BTreeSet<usize>, ProductRefusal> {
    let mut reverse = vec![Vec::new(); adjacency.len()];
    for (state, edges) in adjacency.iter().enumerate() {
        poll()?;
        for next in edges {
            reverse[*next].push(state);
        }
    }
    let mut reached = targets.clone();
    let mut queue: VecDeque<_> = targets.iter().copied().collect();
    while let Some(state) = queue.pop_front() {
        poll()?;
        for next in &reverse[state] {
            if reached.insert(*next) {
                queue.push_back(*next);
            }
        }
    }
    Ok(reached)
}

impl SourceGraph {
    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    pub(super) fn is_locked(&self, key: &ProbKey) -> Result<bool, ProductRefusal> {
        Ok(!self.divergent.contains(&project(key)?))
    }

    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-877-AC-21")]
    fn build(builder: &Builder<'_, '_, '_>) -> super::Step<Self> {
        let timed = TimedSystem::for_subject(builder.system, &builder.claim.subject)
            .map_err(|_| Halt::from(fault("elapsed-source-timed-system")))?;
        // Continuation is genuinely dense even for a digitally admitted
        // objective. Its private progress clock needs the joint rank cells,
        // not the objective's integer representative lattice.
        let (base_scale, subdivisions) =
            super::scale_of(builder.system, &timed, &builder.form, true)?;
        let scale = base_scale
            .checked_mul(subdivisions)
            .ok_or_else(|| fault("elapsed-source-scale-fits"))?;
        let form = Form::Labels(Vec::new());
        let caps = super::caps_of(&timed, &form, &scale)?;
        let mut source = Builder {
            claim: builder.claim,
            system: builder.system,
            timed,
            workload: builder.workload,
            form,
            scale,
            base_scale,
            subdivisions,
            caps,
            bindings: vec![super::ProductBinding {
                instance: None,
                reference: None,
                each: None,
                activation_binding: None,
            }],
            plain_tail: false,
            maximise: false,
            max_states: builder.max_states,
            max_transitions: builder.max_transitions,
            cancel: builder.cancel,
            locals: BTreeMap::new(),
            nodes: Vec::new(),
            index: BTreeMap::new(),
            pending_keys: BTreeSet::new(),
            readings: BTreeMap::new(),
            edges: Vec::new(),
            zero_delay: Vec::new(),
            queue: VecDeque::new(),
            decisions: false,
            time_locked: Vec::new(),
            window_reward: None,
            step_weights: None,
            race_residual: None,
            window_formula: None,
            max_clocks: builder.max_clocks,
            partial: false,
            omitted: Vec::new(),
            observed_goals: Vec::new(),
            start_states: None,
            activation_frontier: false,
            symbolic_elapsed: true,
            lattice_elapsed: builder.lattice_elapsed,
            lattice_probe: false,
            source_mode: true,
            source_graph: None,
            working_bytes: builder.working_bytes.clone(),
            max_working_bytes: builder.max_working_bytes,
            largest_key_bytes: 0,
        };
        source.explore()?;
        let keys = source
            .nodes
            .iter()
            .map(|node| project(&node.key))
            .collect::<Result<Vec<_>, _>>()?;
        let fresh: Vec<_> = source
            .nodes
            .iter()
            .map(|node| builder.lattice_elapsed || node.state.deadline == Some(0))
            .collect();
        let ticks: BTreeSet<_> = source
            .edges
            .iter()
            .filter(|edge| {
                if builder.lattice_elapsed {
                    !edge.elapsed.is_zero()
                } else {
                    matches!(edge.choice, ProductAction::TerminalStutter)
                        && source.nodes[edge.from.index()]
                            .state
                            .deadline
                            .is_some_and(|clock| clock >= source.subdivisions)
                        && source.nodes[edge.to.index()].state.deadline == Some(0)
                }
            })
            .map(|edge| (edge.from.index(), edge.to.index()))
            .collect();
        let product = ProbProduct {
            states: source.nodes.iter().map(|node| node.key.clone()).collect(),
            kind: super::ProductKind::Mdp,
            edges: source.edges,
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let evaluation = crate::exact_probabilistic::rows::Evaluation::of(&product)
            .map_err(|_| fault("elapsed-source-row-kernels"))?;
        let keys = evaluation
            .extend(&keys)
            .ok_or_else(|| fault("elapsed-source-row-projection"))?;
        let fresh = evaluation
            .extend(&fresh)
            .ok_or_else(|| fault("elapsed-source-row-progress"))?;
        let choices = choices(&evaluation.product);
        let adjacency: Vec<Vec<usize>> = choices
            .iter()
            .map(|actions| {
                actions
                    .iter()
                    .flat_map(|choice| choice.edges.iter().map(|(to, _)| *to))
                    .collect()
            })
            .collect();
        let domain = (0..keys.len()).collect();
        let mut accepting = BTreeSet::new();
        let mut poll = || {
            builder.poll().map_err(|halt| match halt {
                Halt::Refusal(refusal) => refusal,
                Halt::Undefined(_) => fault("elapsed-poll-does-not-read-predicates"),
            })
        };
        for component in components(&adjacency, &domain, &mut poll)? {
            let members: BTreeSet<_> = component.iter().copied().collect();
            if ticks
                .iter()
                .any(|(from, to)| members.contains(from) && members.contains(to))
            {
                accepting.extend(component);
            }
        }
        let divergent = backwards(&adjacency, &accepting, &mut poll)?
            .into_iter()
            .map(|state| keys[state].clone())
            .collect();
        Ok(Self {
            lattice: builder.lattice_elapsed,
            product_states: product.states.len(),
            keys,
            fresh,
            choices,
            ticks,
            divergent,
        })
    }

    #[implements("FR-877-AC-16", "FR-877-AC-17")]
    fn can_stay(
        &self,
        domain_keys: &BTreeSet<SourceKey>,
        poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
    ) -> Result<bool, ProductRefusal> {
        let domain: BTreeSet<_> = self
            .keys
            .iter()
            .enumerate()
            .filter_map(|(state, key)| domain_keys.contains(key).then_some(state))
            .collect();
        let mut graph = self.choices.clone();
        for (state, choices) in graph.iter_mut().enumerate() {
            poll()?;
            if !domain.contains(&state) {
                choices.clear();
                continue;
            }
            choices.retain(|choice| choice.edges.iter().all(|(to, _)| domain.contains(to)));
        }
        let mut accepting = BTreeSet::new();
        for component in mecs(&graph, domain.clone(), poll)? {
            let members: BTreeSet<_> = component.iter().copied().collect();
            if self.ticks.iter().any(|(from, to)| {
                members.contains(from)
                    && members.contains(to)
                    && graph[*from].iter().any(|choice| {
                        choice.edges.iter().all(|(to, _)| members.contains(to))
                            && choice.edges.iter().any(|(target, _)| target == to)
                    })
            }) {
                accepting.extend(component);
            }
        }
        let mut winning = domain;
        loop {
            poll()?;
            let adjacency: Vec<Vec<usize>> = graph
                .iter()
                .enumerate()
                .map(|(state, choices)| {
                    if !winning.contains(&state) {
                        return Vec::new();
                    }
                    choices
                        .iter()
                        .filter(|choice| choice.edges.iter().all(|(to, _)| winning.contains(to)))
                        .flat_map(|choice| choice.edges.iter().map(|(to, _)| *to))
                        .collect()
                })
                .collect();
            let targets = accepting.intersection(&winning).copied().collect();
            let next = backwards(&adjacency, &targets, poll)?
                .intersection(&winning)
                .copied()
                .collect();
            if next == winning {
                break;
            }
            winning = next;
        }
        let fresh_winning: BTreeSet<_> = winning
            .into_iter()
            .filter(|state| *state < self.product_states && self.fresh[*state])
            .map(|state| self.keys[state].clone())
            .collect();
        Ok(domain_keys.is_subset(&fresh_winning))
    }
}

impl<'r, 'a, 'c> Builder<'r, 'a, 'c> {
    #[implements("FR-877-AC-7", "FR-877-AC-8", "FR-877-AC-10", "FR-877-AC-20")]
    pub(super) fn run_symbolic(mut self) -> Result<(ProbBuild, Option<Analysis>), ProductRefusal> {
        let source = match SourceGraph::build(&self) {
            Ok(source) => Rc::new(source),
            Err(Halt::Refusal(refusal)) => return Err(refusal),
            Err(Halt::Undefined(path)) => return Ok((ProbBuild::Undefined(*path), None)),
        };
        self.source_graph = Some(source.clone());
        let initial = match self.explore() {
            Ok(initial) => initial,
            Err(Halt::Refusal(refusal)) => return Err(refusal),
            Err(Halt::Undefined(path)) => return Ok((ProbBuild::Undefined(*path), None)),
        };
        let region = self.subdivisions > 1;
        let mixed = matches!(
            crate::exact_probabilistic::route::delay_class(self.system, self.claim),
            Some(DelayClass::Mixed)
        );
        let mut product = self.finish(initial)?;
        for (index, key) in product.states.iter().enumerate() {
            if is_entry(key)
                && !product
                    .decided
                    .iter()
                    .any(|(state, _)| state.index() == index)
            {
                product
                    .decided
                    .push((super::ProbStateId(index), MonitorVerdict::Reject));
            }
        }
        product.decided.sort_by_key(|(state, _)| state.index());
        Ok((
            ProbBuild::Built(product),
            Some(Analysis {
                source,
                region,
                mixed,
            }),
        ))
    }

    #[implements("FR-877-AC-16", "FR-877-AC-17", "FR-877-AC-21")]
    pub(super) fn source_tick(&mut self, at: usize, state: &DState) -> super::Step<Vec<Planned>> {
        Ok(vec![self.reset_source_clock(at, state, &[])?])
    }

    #[implements("FR-877-AC-21")]
    fn reset_source_clock(
        &mut self,
        at: usize,
        state: &DState,
        planned: &[Planned],
    ) -> super::Step<Planned> {
        let packed = self.packed_representative(state)?;
        let state = &packed;
        let region = self.region_of(state)?.reset(self.caps.len(), 0);
        let target = self.state_in(&region, state);
        let taken = TraceStep {
            action: None,
            draw: None,
            probability: one(),
            elapsed_ticks: 0,
            chain: Vec::new(),
        };
        let target = self.arrive(at, target, 0, &[], Some(&taken), planned, |_| false)?;
        crate::exact_probabilistic::observe_edge_construction();
        Ok(Planned {
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            target,
            probability: one(),
            rewards: self.system.zero_rewards(),
            elapsed_ticks: 0,
            step: Some(taken),
            zero_delay: true,
        })
    }

    #[implements("FR-877-AC-16", "FR-877-AC-17", "FR-877-AC-21")]
    pub(super) fn source_restart(
        &mut self,
        at: usize,
        state: &DState,
        planned: &mut Vec<Planned>,
    ) -> super::Step<()> {
        if state.deadline.is_none_or(|value| value == 0) {
            return Ok(());
        }
        let mut moved = self.reset_source_clock(at, state, planned)?;
        moved.choice = ProductAction::PostState(Box::new(moved.target.key.clone()));
        planned.push(moved);
        Ok(())
    }
}

#[implements("FR-877-AC-10", "FR-877-AC-12")]
fn is_entry(key: &ProbKey) -> bool {
    key.certificate_state
        .as_ref()
        .and_then(|key| serde_json::from_slice::<JsonValue>(key.as_bytes()).ok())
        .is_some_and(|root| {
            root.get(4)
                .and_then(|node| node.get(1))
                .and_then(|model| model.get(6))
                .and_then(JsonValue::as_str)
                == Some("idle-entry")
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-877-AC-21", "FR-877-AC-22")]
    #[test]
    fn one_winning_given_row_does_not_establish_an_inactive_source_stay() {
        let choice = |edges| Choice {
            action: ProductAction::TerminalStutter,
            edges,
        };
        let half = one().div(&Rational::from_integer(2_i64.into())).unwrap();
        let source = SourceGraph {
            lattice: false,
            product_states: 3,
            keys: vec![vec![0], vec![1], vec![2], vec![0], vec![0]],
            fresh: vec![true; 5],
            choices: vec![
                vec![choice(vec![(3, half.clone()), (4, half)])],
                vec![choice(vec![(1, one())])],
                vec![choice(vec![(2, one())])],
                vec![choice(vec![(1, one())])],
                vec![choice(vec![(2, one())])],
            ],
            ticks: BTreeSet::from([(1, 1)]),
            divergent: BTreeSet::new(),
        };
        assert!(source
            .can_stay(&BTreeSet::from([vec![1]]), &mut || Ok(()))
            .unwrap());
        assert!(!source
            .can_stay(&BTreeSet::from([vec![0], vec![1]]), &mut || Ok(()))
            .unwrap());
    }
}
