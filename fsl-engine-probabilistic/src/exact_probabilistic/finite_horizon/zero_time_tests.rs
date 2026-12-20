// SPDX-License-Identifier: AGPL-3.0-or-later
//! The zero-time solver's explicit-stack evaluation against the recursive
//! evaluation it replaced, on random products with components, terminal
//! values and malformed choices.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use filament_exact::{Cancel, Integer};
use ix_trace_rs::trace;

use super::super::item::fixture;
use super::super::item::{ItemExec, Q, Rewards};
use super::super::{ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction, ProductKind};
use super::{action_groups, expand_zero_time_component_policy, is_one, rational_fits};
use super::{FhError, FhObjective, ZeroTimeSolver};

/// The recursive evaluation [`ZeroTimeSolver::value`] replaced, kept as its
/// oracle.
impl ZeroTimeSolver<'_, '_, '_> {
    fn oracle_value(&mut self, state: usize) -> Result<Q, FhError> {
        if let Some(value) = self.values.get(state).and_then(Clone::clone) {
            return Ok(value);
        }
        if self.visiting.get(state).copied().unwrap_or(true) {
            return Err(FhError::Cycle);
        }
        let Some(component) = self.component_of.get(state).copied().flatten() else {
            return self.oracle_ordinary_value(state);
        };
        self.oracle_component_value(component)?;
        self.values
            .get(state)
            .and_then(Clone::clone)
            .ok_or(FhError::InvalidState)
    }

    fn oracle_ordinary_value(&mut self, state: usize) -> Result<Q, FhError> {
        if let Some(value) = self.values.get(state).and_then(Clone::clone) {
            return Ok(value);
        }
        if self.visiting.get(state).copied().unwrap_or(true) {
            return Err(FhError::Cycle);
        }
        if let Some(slot) = self.visiting.get_mut(state) {
            *slot = true;
        }
        let value = if let Some(value) = self.terminal.get(state).cloned().flatten() {
            value
        } else {
            let state_id = ProbStateId(state);
            let groups = action_groups(self.product, state_id, self.item)?;
            if groups.is_empty() {
                return Err(FhError::MissingAction);
            }
            let mut candidates = Vec::with_capacity(groups.len());
            for (choice_index, edges) in groups.iter().enumerate() {
                let value = self.oracle_expectation(edges)?;
                candidates.push((choice_index, value));
            }
            let (choice, value) = self.extreme(candidates)?.ok_or(FhError::InvalidState)?;
            if let Some(slot) = self.policy.get_mut(state) {
                *slot = Some(choice);
            }
            value
        };
        if !rational_fits(&value, self.max_rational_bits) {
            return Err(FhError::InvalidProbability);
        }
        if let Some(slot) = self.values.get_mut(state) {
            *slot = Some(value.clone());
        }
        if let Some(slot) = self.visiting.get_mut(state) {
            *slot = false;
        }
        Ok(value)
    }

    fn oracle_component_value(&mut self, component: usize) -> Result<(), FhError> {
        if self
            .solved_components
            .get(component)
            .copied()
            .unwrap_or(false)
        {
            return Ok(());
        }
        let members = self
            .components
            .get(component)
            .cloned()
            .ok_or(FhError::InvalidState)?;
        let member_set = members.iter().copied().collect::<BTreeSet<_>>();
        for state in &members {
            if let Some(slot) = self.visiting.get_mut(*state) {
                *slot = true;
            }
        }
        let mut exits = Vec::new();
        for state in &members {
            let groups = action_groups(self.product, ProbStateId(*state), self.item)?;
            for (choice_index, edges) in groups.iter().enumerate() {
                let internal = edges.iter().all(|edge| {
                    edge.probability.is_zero() || member_set.contains(&edge.to.index())
                });
                if internal {
                    continue;
                }
                let (exit_value, internal_mass) =
                    self.oracle_exit_expectation(edges, &member_set)?;
                let one = self.item.one()?;
                let denominator = self.item.sub(&one, &internal_mass)?;
                if denominator.is_zero() {
                    continue;
                }
                let value = self
                    .item
                    .div(&exit_value, &denominator)?
                    .ok_or(FhError::InvalidProbability)?;
                if !rational_fits(&value, self.max_rational_bits) {
                    return Err(FhError::InvalidProbability);
                }
                exits.push((*state, choice_index, value));
            }
        }
        // `Min` keeps the first least exit, `Max` the last greatest.
        let mut best: Option<usize> = None;
        for at in 0..exits.len() {
            best = match best {
                None => Some(at),
                Some(held) => {
                    let order = self.item.cmp(&exits[held].2, &exits[at].2)?;
                    match self.objective {
                        FhObjective::Min if order == Ordering::Greater => Some(at),
                        FhObjective::Max if order != Ordering::Greater => Some(at),
                        _ => Some(held),
                    }
                }
            };
        }
        let best = best.map(|at| exits[at].clone());
        let value = match &best {
            Some(exit) => exit.2.clone(),
            None => self.item.zero()?,
        };
        for state in &members {
            if let Some(slot) = self.values.get_mut(*state) {
                *slot = Some(value.clone());
            }
            if let Some(slot) = self.visiting.get_mut(*state) {
                *slot = false;
            }
        }
        if let Some((exit_state, exit_choice, _)) = best {
            if let Some(slot) = self.policy.get_mut(exit_state) {
                *slot = Some(exit_choice);
            }
            expand_zero_time_component_policy(
                self.product,
                &members,
                exit_state,
                &mut self.policy,
                self.item,
            )?;
        }
        if let Some(slot) = self.solved_components.get_mut(component) {
            *slot = true;
        }
        Ok(())
    }

    fn oracle_exit_expectation(
        &mut self,
        edges: &[&ProbEdge],
        members: &BTreeSet<usize>,
    ) -> Result<(Q, Q), FhError> {
        let mut outside = self.item.zero()?;
        let mut internal = self.item.zero()?;
        for edge in edges {
            if edge.probability.is_zero() {
                continue;
            }
            if members.contains(&edge.to.index()) {
                internal = self.item.add(&internal, &edge.probability)?;
            } else {
                let value = self.oracle_value(edge.to.index())?;
                let term = self.item.mul(&edge.probability, &value)?;
                outside = self.item.add(&outside, &term)?;
            }
        }
        Ok((outside, internal))
    }

    fn oracle_expectation(&mut self, edges: &[&ProbEdge]) -> Result<Q, FhError> {
        let mut mass = self.item.zero()?;
        let mut value = self.item.zero()?;
        for edge in edges {
            mass = self.item.add(&mass, &edge.probability)?;
            let successor = self.oracle_value(edge.to.index())?;
            let term = self.item.mul(&edge.probability, &successor)?;
            value = self.item.add(&value, &term)?;
        }
        if !is_one(&mass) {
            return Err(FhError::InvalidProbability);
        }
        Ok(value)
    }
}

/// Exact constants and a shared item, so a test builds values without
/// threading the item through every helper.
struct Kit {
    item: &'static ItemExec<'static>,
    zero: Q,
    one: Q,
    no_rewards: Rewards,
}

impl Kit {
    fn new() -> Self {
        let item = fixture::shared(Cancel::new());
        Self {
            item,
            zero: item.zero().expect("zero"),
            one: item.one().expect("one"),
            no_rewards: item.boxed(Vec::new()).expect("an empty reward list"),
        }
    }

    fn rational(&self, numerator: u64, denominator: u64) -> Q {
        self.item
            .ratio(&Integer::from(numerator), &Integer::from(denominator))
            .expect("nonzero")
    }

    fn edge(&self, from: usize, action: usize, to: usize, probability: Q) -> ProbEdge {
        ProbEdge {
            from: ProbStateId(from),
            choice: ProductAction::PostState(Box::new(key(action))),
            action: None,
            draw: None,
            to: ProbStateId(to),
            probability,
            elapsed: self.zero.clone(),
            rewards: self.no_rewards.clone(),
        }
    }
}

fn key(model: usize) -> ProbKey {
    ProbKey {
        binding: None,
        activation_binding: None,
        model: model.to_le_bytes().to_vec(),
        monitor: None,
        accumulator: None,
        pending: None,
        certificate_state: None,
    }
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
    }
}

/// A random product of up to eight states: each state is decided with a
/// terminal value, has no choice, or has up to three choices of up to three
/// edges whose probabilities usually sum to one. One in about thirty edges
/// leaves the state vector.
fn random_product(rng: &mut Rng, kit: &Kit) -> (ProbProduct, Vec<Option<Q>>) {
    let count = 1 + rng.below(8);
    let mut edges = Vec::new();
    let mut terminal = vec![None; count];
    for (state, decided) in terminal.iter_mut().enumerate() {
        match rng.below(6) {
            0 => *decided = Some(kit.rational(u64::try_from(rng.below(3)).expect("small"), 2)),
            1 if rng.below(3) == 0 => {}
            _ => {
                for action in 0..1 + rng.below(3) {
                    let targets = 1 + rng.below(3);
                    let whole = rng.below(8) != 0;
                    for _ in 0..targets {
                        let to = if rng.below(30) == 0 {
                            count + 1
                        } else {
                            rng.below(count)
                        };
                        let share = if whole {
                            kit.rational(1, u64::try_from(targets).expect("small"))
                        } else {
                            kit.rational(1, 2)
                        };
                        edges.push(kit.edge(state, state * 4 + action, to, share));
                    }
                }
            }
        }
    }
    let kind = if rng.below(4) == 0 {
        ProductKind::Dtmc
    } else {
        ProductKind::Mdp
    };
    let product = ProbProduct {
        states: (0..count).map(key).collect(),
        kind,
        edges,
        initial: vec![(0, None, ProbStateId(0))],
        decided: Vec::new(),
        labels: vec![Vec::new(); count],
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    };
    (product, terminal)
}

/// Up to two disjoint random components over the product's states.
fn random_components(rng: &mut Rng, count: usize) -> Vec<Vec<usize>> {
    let mut free: Vec<usize> = (0..count).collect();
    let mut components = Vec::new();
    for _ in 0..rng.below(3) {
        let mut members = Vec::new();
        for _ in 0..1 + rng.below(3) {
            if free.is_empty() {
                break;
            }
            members.push(free.remove(rng.below(free.len())));
        }
        if !members.is_empty() {
            members.sort_unstable();
            components.push(members);
        }
    }
    components
}

fn solver<'p, 'i, 'a>(
    product: &'p ProbProduct,
    terminal: &'p [Option<Q>],
    components: &[Vec<usize>],
    objective: FhObjective,
    item: &'i ItemExec<'a>,
) -> ZeroTimeSolver<'p, 'i, 'a> {
    let count = product.states.len();
    let mut component_of = vec![None; count];
    for (component, members) in components.iter().enumerate() {
        for state in members {
            component_of[*state] = Some(component);
        }
    }
    ZeroTimeSolver {
        product,
        terminal,
        objective,
        max_rational_bits: 64,
        item,
        component_of,
        components: components.to_vec(),
        values: vec![None; count],
        policy: vec![None; count],
        visiting: vec![false; count],
        solved_components: vec![false; count],
    }
}

/// The solver's whole observable state.
type Seen = (
    Vec<Option<Q>>,
    Vec<Option<usize>>,
    Vec<bool>,
    Vec<bool>,
);

fn seen(solver: &ZeroTimeSolver<'_, '_, '_>) -> Seen {
    (
        solver.values.clone(),
        solver.policy.clone(),
        solver.visiting.clone(),
        solver.solved_components.clone(),
    )
}

/// On random products, components and objectives, asking each state's value
/// in turn gives the same result or error as the recursive evaluation, and
/// leaves the same stored values, policy, visiting marks and solved
/// components after every call. The floors count only in-range states:
/// each error kind the walk raises there, the states solved, the
/// components solved and the component states the solved policy chose an
/// action for.
#[trace("FR-197-AC-1", "FR-356-AC-11", "TC-902")]
#[test]
fn the_explicit_stack_matches_the_recursive_evaluation() {
    let kit = Kit::new();
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let mut kinds = std::collections::BTreeMap::<String, usize>::new();
    let (mut solved, mut components_solved, mut exits) = (0, 0, 0);
    for _ in 0..6000 {
        let (product, terminal) = random_product(&mut rng, &kit);
        let components = random_components(&mut rng, product.states.len());
        let objective = if rng.below(2) == 0 {
            FhObjective::Min
        } else {
            FhObjective::Max
        };
        let mut oracle = solver(&product, &terminal, &components, objective, kit.item);
        let mut walked = solver(&product, &terminal, &components, objective, kit.item);
        let count = product.states.len();
        for state in 0..count + 1 {
            let expected = oracle.oracle_value(state);
            assert_eq!(walked.value(state), expected);
            assert_eq!(seen(&walked), seen(&oracle));
            match expected {
                Ok(_) => solved += 1,
                Err(error) => {
                    // The probe one past the last state errs on every product.
                    if state < count {
                        *kinds.entry(format!("{error:?}")).or_default() += 1;
                    }
                    break;
                }
            }
        }
        components_solved += walked
            .solved_components
            .iter()
            .filter(|done| **done)
            .count();
        exits += components
            .iter()
            .flatten()
            .filter(|state| walked.policy[**state].is_some())
            .count();
    }
    for kind in [
        "InvalidState",
        "MissingAction",
        "InvalidProbability",
        "Cycle",
    ] {
        let raised = kinds.get(kind).copied().unwrap_or(0);
        assert!(raised > 50, "the generator raises {kind}: {kinds:?}");
    }
    assert!(solved > 2000, "the generator exercises values: {solved}");
    assert!(
        components_solved > 300,
        "components solved: {components_solved}"
    );
    assert!(
        exits > 100,
        "component states with a chosen action: {exits}"
    );
}

/// A zero-time chain of 100,000 states into a component whose one exit
/// reaches a terminal value is decided on a 512 KiB stack; every chain
/// state takes the exit's value. The recursive evaluation used several
/// native frames per chain state.
#[trace("FR-197-AC-1", "TC-902")]
#[test]
fn a_deep_zero_time_chain_is_decided_on_a_small_stack() {
    const CHAIN: usize = 100_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let kit = Kit::new();
            // States 0..CHAIN form the chain, CHAIN is a one-state component
            // that loops or exits, CHAIN + 1 is decided at 1/2.
            let component = CHAIN;
            let decided = CHAIN + 1;
            let mut edges: Vec<ProbEdge> = (0..CHAIN)
                .map(|state| kit.edge(state, state, state + 1, kit.one.clone()))
                .collect();
            edges.push(kit.edge(component, component, component, kit.one.clone()));
            edges.push(kit.edge(component, decided, decided, kit.one.clone()));
            let count = CHAIN + 2;
            let product = ProbProduct {
                states: (0..count).map(key).collect(),
                kind: ProductKind::Mdp,
                edges,
                initial: vec![(0, None, ProbStateId(0))],
                decided: Vec::new(),
                labels: vec![Vec::new(); count],
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            };
            let mut terminal = vec![None; count];
            terminal[decided] = Some(kit.rational(1, 2));
            let mut walked = solver(
                &product,
                &terminal,
                &[vec![component]],
                FhObjective::Min,
                kit.item,
            );
            assert_eq!(walked.value(0), Ok(kit.rational(1, 2)));
            assert!(walked.values[..=component]
                .iter()
                .all(|value| *value == Some(kit.rational(1, 2))));
            assert_eq!(walked.policy[component], Some(1));
        })
        .expect("the thread starts")
        .join()
        .expect("the evaluation does not overflow the stack");
}
