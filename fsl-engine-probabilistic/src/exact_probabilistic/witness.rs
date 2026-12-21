// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-202's witness production on a built product (EN-5's side).
//!
//! From an evaluator's attaining policy, [`produce_witness`] emits a path
//! set, most probable path first, whose exact probabilities sum past a bound,
//! with the action the policy takes at each state the paths pass through.
//! The policy already applies FR-198's witness rules (the MEC exit rule of a
//! maximum, then canonical transition order), so this module reads it back:
//! at a `FreeDelays` state the whole action, one row choice per row
//! ([`super::free_delays_choice`]).
//!
//! A step through a `FreeDelays` action is a merged step (FR-196, FR-202): it
//! names the action and the post-state, carries no given vector or draw, and
//! its probability is the sum over the action's rows of the row's
//! given-vector probability times the mass the row's race gives that
//! post-state with those rewards. The product folds `P(g)` into each
//! row-choice edge, so the merged probability is the sum of the matching
//! edges of the action's row choices.
//!
//! A witness scheduler has an entry at every state the induced chain reaches
//! from the initial state before it accepts (FR-204 "Evidence": every
//! digital evidence and continuation state), not only at the states the
//! emitted paths leave. [`witness_scheduler`] reads a randomized policy the
//! same way and names an exact-rational randomized entry ([`EntryChoice`]).
//!
//! Entries are keyed by product state; the canonical FR-202 scheduler keys
//! each by its complete canonical product key, which the checker encodes.

use crate::exact_probabilistic::{Rewards, Values, Q};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use filament_exact::{Rational, StorageLease};
use fsl_eval::simulation::model::{same_rewards, same_values};
use ix_trace_rs::implements;

use super::finite_horizon::{is_one, rational_fits};
use super::item::{is_positive, Fail, ItemExec};
use super::rows::{
    free_delays_choice, free_delays_distribution, has_rows, ordinary_choices,
    scheduler_distribution, DistributionFault,
};
use super::unbounded::same_action;
use super::{
    ExactProbLimits, ProbProduct, ProbStateId, ProductAction, ProductKind, SchedulerChoice,
};

/// The largest randomized whole-action entry this analyzer materializes.
/// Product transition limits can be much larger and do not bound the memory
/// cost of cloning every row into every whole action.
const MAX_WITNESS_ENTRY_ALTERNATIVES: usize = 1_024;

/// Bound cumulative row copies while preflighting one randomized whole-action
/// entry.
const MAX_WITNESS_ENTRY_ROW_COPIES: usize = 16_384;

/// Which choices a witness scheduler resolves (FR-202, FR-204 "Evidence").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessScope {
    /// A claim `under every scheduler`: every choice.
    EveryScheduler,
    /// A claim under a workload: only the free-delay and observation
    /// choices; fixed race weights and distributions stay the workload's.
    Workload,
}
/// One step of a produced path.
#[derive(Clone, Debug)]
pub struct ProducedStep {
    /// The action taken: the whole `FreeDelays` action on a merged
    /// `FreeDelays` step, otherwise the choice of the step's first edge.
    pub action: ProductAction,
    /// The drawn random values; none on a merged `FreeDelays` step. Any other
    /// merged step carries the draw its edges share.
    pub draw: Option<Values>,
    /// The step's exact probability: summed over the action's rows on a
    /// `FreeDelays` step, and over the tied orders of a due episode on any
    /// other merged step.
    pub probability: Q,
    /// Exact time elapsed on this edge in the subject's declared time unit.
    pub elapsed: Q,
    /// The post-state.
    pub to: ProbStateId,
    /// The position, among [`ProbProduct::outgoing`] of the source state, of
    /// the edge the step takes; of one that runs an operation, where a merged
    /// `FreeDelays` step has one. Edges that differ only in the operation they
    /// run are told apart by this alone.
    pub edge: usize,
    /// The step's rewards, in ascending name order.
    pub rewards: Rewards,
}
/// One produced path from an initial state.
#[derive(Clone, Debug)]
pub struct ProducedPath {
    /// The steps, in order.
    pub steps: Vec<ProducedStep>,
    /// The product of the steps' probabilities.
    pub probability: Q,
}
/// A produced witness: the policy's actions on the evidence's states and the
/// path set.
#[derive(Clone, Debug)]
pub struct ProducedWitness {
    /// The action at each state the policy's chain reaches before accepting
    /// that the scope resolves, in state order.
    pub entries: Vec<(ProbStateId, ProductAction)>,
    /// The paths, most probable first; their sum exceeds the bound.
    pub paths: Vec<ProducedPath>,
}
/// Why no witness could be read from the product and policy.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum WitnessError {
    /// The item stopped at a count, a value or storage bound, its deadline or
    /// a cancellation. A stop is never a verdict.
    #[error(transparent)]
    Stopped(super::item::Stopped),
    /// The producer exhausted a caller-configured resource budget.
    #[error("witness production exhausted {limit:?} at its configured bound {value}")]
    Limit {
        /// The exact exhausted setting.
        limit: fsl_replay_base::result::terminal_data::ModelCheckLimit,
        /// The configured bound of that setting.
        value: u64,
    },
    /// The initial state or the accepting vector does not fit the product.
    #[error("the witness inputs do not fit the product")]
    InvalidState,
    /// The policy selects no action at a state the paths reach.
    #[error("the policy selects no action at state {state}")]
    NoChoice {
        /// The state's discovery index.
        state: usize,
    },
    /// A randomized entry exceeds the configured or analyzer-owned resource bound.
    #[error("the randomized entry at state {state} exceeds its resource bound")]
    TooManyAlternatives {
        /// The state's discovery index.
        state: usize,
    },
    /// The selected action's edges do not form one distribution.
    #[error("the selected action at state {state} is malformed")]
    MalformedAction {
        /// The state's discovery index.
        state: usize,
    },
}

/// The action `policy` takes at `state`: the whole `FreeDelays` action at a
/// `FreeDelays` state, otherwise the `policy[state]`-th distinct choice in
/// edge order; the one choice of a DTMC state. `None` when the state has no
/// edges or the policy selects none.
///
/// # Errors
///
/// [`WitnessError::Stopped`] when the item stops while scanning choices or
/// copying a `FreeDelays` action.
#[implements("FR-877-AC-21", "FR-202-AC-3")]
pub fn policy_action(
    product: &ProbProduct,
    state: ProbStateId,
    policy: &[Option<usize>],
    item: &ItemExec<'_>,
) -> Result<Option<ProductAction>, WitnessError> {
    let edges = product.outgoing(state);
    let Some(first) = edges.first() else {
        return Ok(None);
    };
    if has_rows(product, state, item)? {
        if let Some(index) = policy.get(state.index()).copied().flatten() {
            let ordinary = ordinary_choices(product, state, item)?;
            if let Some(action) = ordinary.get(index) {
                return Ok(Some((*action).clone()));
            }
        }
        return Ok(free_delays_choice(product, state, policy, item)?);
    }
    if product.kind == ProductKind::Dtmc {
        return Ok(Some(first.choice.clone()));
    }
    let Some(selected) = policy.get(state.index()).copied().flatten() else {
        return Ok(None);
    };
    Ok(choices_at(product, state, item)?
        .get(selected)
        .map(|choice| (*choice).clone()))
}

/// The chain `policy` induces on `product`: each state keeps only the edges
/// of its selected choice, its first when it selects none. A DTMC is its own
/// induced chain.
///
/// # Errors
///
/// The item's cancellation or deadline while scanning states and edges.
pub fn induced_chain(
    product: &ProbProduct,
    policy: &[Option<usize>],
    item: &ItemExec<'_>,
) -> Result<ProbProduct, WitnessError> {
    let mut chain = ProbProduct {
        states: Vec::with_capacity(product.states.len()),
        kind: ProductKind::Dtmc,
        edges: Vec::new(),
        initial: Vec::with_capacity(product.initial.len()),
        decided: Vec::with_capacity(product.decided.len()),
        labels: Vec::with_capacity(product.labels.len()),
        fairness_operations: Vec::with_capacity(product.fairness_operations.len()),
        fairness: Vec::with_capacity(product.fairness.len()),
    };
    for state in &product.states {
        item.poll()?;
        chain.states.push(state.clone());
    }
    for initial in &product.initial {
        item.poll()?;
        chain.initial.push(initial.clone());
    }
    for decided in &product.decided {
        item.poll()?;
        chain.decided.push(decided.clone());
    }
    for labels in &product.labels {
        item.poll()?;
        let mut copied = Vec::with_capacity(labels.len());
        for label in labels {
            item.poll()?;
            copied.push(*label);
        }
        chain.labels.push(copied);
    }
    for operation in &product.fairness_operations {
        item.poll()?;
        chain.fairness_operations.push(operation.clone());
    }
    for fairness in &product.fairness {
        item.poll()?;
        chain.fairness.push(fairness.clone());
    }
    if product.kind == ProductKind::Dtmc {
        for edge in &product.edges {
            item.poll()?;
            chain.edges.push(edge.clone());
        }
        return Ok(chain);
    }
    for state in product.ids() {
        item.poll()?;
        let selected = policy.get(state.index()).copied().flatten().unwrap_or(0);
        let action = choices_at(product, state, item)?
            .get(selected)
            .map(|choice| (*choice).clone());
        for edge in product.outgoing(state) {
            item.poll()?;
            if action
                .as_ref()
                .is_some_and(|action| same_action(action, &edge.choice))
            {
                chain.edges.push(edge.clone());
            }
        }
    }
    Ok(chain)
}

/// The distinct choices of `state` in edge order.
///
/// # Errors
///
/// The item's cancellation or deadline while scanning edges and choices.
#[implements("FR-201-AC-82", "FR-202-AC-3")]
pub fn choices_at<'p>(
    product: &'p ProbProduct,
    state: ProbStateId,
    item: &ItemExec<'_>,
) -> Result<Vec<&'p ProductAction>, Fail> {
    let mut choices: Vec<&ProductAction> = Vec::new();
    for edge in product.outgoing(state) {
        item.poll().map_err(Fail::Stopped)?;
        let mut present = false;
        for choice in &choices {
            item.poll().map_err(Fail::Stopped)?;
            if same_action(choice, &edge.choice) {
                present = true;
                break;
            }
        }
        if !present {
            choices.push(&edge.choice);
        }
    }
    Ok(choices)
}

/// One entry of a witness scheduler (FR-202, FR-204 "Evidence").
#[derive(Clone, Debug)]
pub enum EntryChoice {
    /// One action.
    Action(ProductAction),
    /// An exact-rational randomization over actions, each with positive
    /// probability; the probabilities sum to 1. At a `FreeDelays` state the
    /// alternatives are whole actions and their measure is the product of
    /// the rows' distributions.
    Randomized(Vec<(ProductAction, Q)>),
}

impl EntryChoice {
    /// The actions the entry can take.
    fn actions(&self) -> Vec<&ProductAction> {
        match self {
            Self::Action(action) => vec![action],
            Self::Randomized(alternatives) => {
                alternatives.iter().map(|(action, _)| action).collect()
            }
        }
    }
}

/// The entry a randomized `policy` takes at `state`; the one choice of a
/// DTMC state. Alternatives are in canonical choice order, each with a
/// positive probability, and are bounded by both `limits`' `max_transitions`
/// and the analyzer's witness-entry resource limit.
///
/// # Errors
///
/// [`WitnessError::NoChoice`] when the state has no edges, the policy selects
/// none, or a distribution repeats a choice, gives a choice no positive
/// probability, names a choice the state lacks, or does not sum to 1;
/// [`WitnessError::TooManyAlternatives`] past either resource limit.
#[implements("FR-202-AC-3", "FR-877-AC-21")]
pub fn entry_choice(
    product: &ProbProduct,
    state: ProbStateId,
    policy: &[Option<SchedulerChoice>],
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<EntryChoice, WitnessError> {
    let index = state.index();
    let no_choice = || WitnessError::NoChoice { state: index };
    let max_alternatives = limits.model.limits.max_transitions;
    let first = product.outgoing(state).first().ok_or_else(no_choice)?;
    let alternatives: Vec<(ProductAction, Q)> = if has_rows(product, state, item)? {
        free_delays_distribution(
            product,
            state,
            policy,
            max_alternatives.min(MAX_WITNESS_ENTRY_ALTERNATIVES),
            MAX_WITNESS_ENTRY_ROW_COPIES,
            item,
        )
        .map_err(|fault| match fault {
            DistributionFault::NoChoice => no_choice(),
            DistributionFault::TooMany => WitnessError::TooManyAlternatives { state: index },
            DistributionFault::Failed(fail) => fail.into(),
        })?
    } else if product.kind == ProductKind::Dtmc {
        vec![(first.choice.clone(), item.one()?)]
    } else {
        let choices = choices_at(product, state, item)?;
        let selected = match policy.get(index).and_then(Option::as_ref) {
            Some(choice) => scheduler_distribution(choice, item)?,
            None => None,
        }
        .ok_or_else(no_choice)?;
        if selected.len() > max_alternatives {
            return Err(WitnessError::TooManyAlternatives { state: index });
        }
        let mut alternatives = Vec::with_capacity(selected.len());
        for (choice, probability) in selected {
            let action = choices.get(choice).ok_or_else(no_choice)?;
            alternatives.push(((*action).clone(), probability));
        }
        alternatives
    };
    Ok(match alternatives.as_slice() {
        [(action, _)] => EntryChoice::Action(action.clone()),
        _ => EntryChoice::Randomized(alternatives),
    })
}

/// The witness scheduler of a randomized `policy` (FR-202, FR-204
/// "Evidence"): the entry `scope` resolves at every state reachable from
/// `initial` through the support of the entries, up to the `accepting`
/// states, in state order. Evidence and continuation states alike carry an
/// entry, whether or not an emitted path leaves them.
///
/// # Errors
///
/// [`WitnessError`] when the inputs do not fit the product, or the policy
/// selects no well-formed entry at a reached state.
pub fn witness_scheduler(
    product: &ProbProduct,
    policy: &[Option<SchedulerChoice>],
    scope: WitnessScope,
    initial: ProbStateId,
    accepting: &[bool],
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Vec<(ProbStateId, EntryChoice)>, WitnessError> {
    if accepting.len() != product.states.len() || initial.index() >= product.states.len() {
        return Err(WitnessError::InvalidState);
    }
    let mut scheduler: BTreeMap<ProbStateId, EntryChoice> = BTreeMap::new();
    let mut queue = VecDeque::from([initial]);
    while let Some(state) = queue.pop_front() {
        item.poll()?;
        let accepts = accepting
            .get(state.index())
            .copied()
            .ok_or(WitnessError::InvalidState)?;
        if accepts || scheduler.contains_key(&state) || product.outgoing(state).is_empty() {
            continue;
        }
        let index = state.index();
        let entry = entry_choice(product, state, policy, limits, item)?;
        for action in entry.actions() {
            item.poll()?;
            let steps = action_steps(product, state, action, item)?
                .ok_or(WitnessError::MalformedAction { state: index })?;
            for step in &steps {
                item.poll()?;
                queue.push_back(step.to);
            }
        }
        scheduler.insert(state, entry);
    }
    let mut resolved = Vec::new();
    for (state, entry) in scheduler {
        item.poll()?;
        let mut scope_resolved = true;
        for action in entry.actions() {
            item.poll()?;
            if !resolves(scope, action) {
                scope_resolved = false;
                break;
            }
        }
        if scope_resolved {
            resolved.push((state, entry));
        }
    }
    Ok(resolved)
}

/// The steps `action` takes from `state`, with positive probability. Edges
/// that are one observable step merge into one [`ProducedStep`] with their
/// probabilities summed exactly: a `FreeDelays` action's row-choice edges
/// merge by post-state, elapsed time and rewards; every other action's edges
/// (every edge of a DTMC state) merge when they run the same operation with
/// the same draw and choice to the same post-state, elapsed time and rewards,
/// as the order-tied edges of a due episode do. `None` when the action is not
/// offered at the state or its steps do not sum to 1.
///
/// Every edge read and every merge candidate compared is one visit of the
/// item. Merge candidates are the steps already produced for the same
/// post-state, so the comparisons are bounded by the edges that share a
/// post-state.
///
/// # Errors
///
/// [`WitnessError::Stopped`] when the item stops.
#[implements("FR-204-AC-38")]
pub fn action_steps(
    product: &ProbProduct,
    state: ProbStateId,
    action: &ProductAction,
    item: &ItemExec<'_>,
) -> Result<Option<Vec<ProducedStep>>, WitnessError> {
    let edges = product.outgoing(state);
    let mut steps: Vec<ProducedStep> = Vec::new();
    // The indices into `steps` of each post-state's steps.
    let mut by_post: BTreeMap<ProbStateId, Vec<usize>> = BTreeMap::new();
    if let ProductAction::FreeDelays(rows) = action {
        for row in rows {
            let mut offered = false;
            for (position, edge) in edges.iter().enumerate().filter(|(_, edge)| {
                matches!(&edge.choice, ProductAction::FreeDelays(body)
                    if matches!(body.as_slice(), [only] if only == row))
            }) {
                item.visit()?;
                offered = true;
                let mut merged = None;
                for &index in by_post.get(&edge.to).map_or(&[][..], Vec::as_slice) {
                    item.visit()?;
                    let step = &steps[index];
                    if step.elapsed == edge.elapsed && same_rewards(&step.rewards, &edge.rewards) {
                        merged = Some(index);
                        break;
                    }
                }
                match merged {
                    Some(index) => {
                        let step = &mut steps[index];
                        step.probability = item.add(&step.probability, &edge.probability)?;
                        if edges.get(step.edge).is_some_and(|own| own.action.is_none()) {
                            step.edge = position;
                        }
                    }
                    None => {
                        by_post.entry(edge.to).or_default().push(steps.len());
                        steps.push(ProducedStep {
                            action: action.clone(),
                            draw: None,
                            probability: edge.probability.clone(),
                            elapsed: edge.elapsed.clone(),
                            to: edge.to,
                            edge: position,
                            rewards: edge.rewards.clone(),
                        });
                    }
                }
            }
            if !offered {
                return Ok(None);
            }
        }
    } else {
        let dtmc = product.kind == ProductKind::Dtmc;
        for (position, edge) in edges
            .iter()
            .enumerate()
            .filter(|(_, edge)| dtmc || same_action(&edge.choice, action))
        {
            item.visit()?;
            // Edges that run the same operation with the same draw to the same
            // post-state, elapsed time and rewards are one observable step. A
            // due episode of tied identities keeps one edge per order of the
            // identities after the first, and a witness path cannot tell those
            // apart, so they take one step carrying their summed probability.
            let mut merged = None;
            for &index in by_post.get(&edge.to).map_or(&[][..], Vec::as_slice) {
                item.visit()?;
                let step = &steps[index];
                let own = &edges[step.edge];
                if step.elapsed == edge.elapsed
                    && same_rewards(&step.rewards, &edge.rewards)
                    && own.action.is_some()
                    && own.action == edge.action
                    && same_action(&own.choice, &edge.choice)
                    && match (&own.draw, &edge.draw) {
                        (Some(left), Some(right)) => same_values(left, right),
                        (None, None) => true,
                        _ => false,
                    }
                {
                    merged = Some(index);
                    break;
                }
            }
            match merged {
                Some(index) => {
                    let step = &mut steps[index];
                    step.probability = item.add(&step.probability, &edge.probability)?;
                }
                None => {
                    by_post.entry(edge.to).or_default().push(steps.len());
                    steps.push(ProducedStep {
                        action: edge.choice.clone(),
                        draw: edge.draw.clone(),
                        probability: edge.probability.clone(),
                        elapsed: edge.elapsed.clone(),
                        to: edge.to,
                        edge: position,
                        rewards: edge.rewards.clone(),
                    });
                }
            }
        }
    }
    let mut mass = item.zero()?;
    for step in &steps {
        mass = item.add(&mass, &step.probability)?;
    }
    if !is_one(&mass) {
        return Ok(None);
    }
    steps.retain(|step| is_positive(&step.probability));
    Ok(Some(steps))
}

/// One step of a partial path: which step of its source state's induced
/// steps it took, linked to the steps before it.
struct Link {
    from: ProbStateId,
    index: usize,
    parent: Option<Rc<Link>>,
}

/// A partial path in the best-first search.
struct Partial {
    probability: Q,
    sequence: u64,
    state: ProbStateId,
    last: Option<Rc<Link>>,
}

impl Partial {
    /// The path's steps, cloned from the induced chain; only accepted paths
    /// pay for this.
    fn steps(&self, induced: &Induced) -> Result<Vec<ProducedStep>, WitnessError> {
        let mut length = 0usize;
        let mut cursor = self.last.as_deref();
        while let Some(link) = cursor {
            length = length.saturating_add(1);
            cursor = link.parent.as_deref();
        }
        let mut steps = Vec::new();
        steps
            .try_reserve_exact(length)
            .map_err(|_| WitnessError::InvalidState)?;
        let mut link = self.last.as_deref();
        while let Some(current) = link {
            if let Some((_, taken)) = induced.get(&current.from) {
                steps.extend(taken.get(current.index).cloned());
            }
            link = current.parent.as_deref();
        }
        steps.reverse();
        Ok(steps)
    }
}

/// The partial paths of the best-first search, a binary heap whose order is
/// the item's exact comparison of path probabilities: the more probable
/// partial first; among equals, the earlier found.
struct Frontier<'i, 'a> {
    item: &'i ItemExec<'a>,
    heap: Vec<Partial>,
}

impl Frontier<'_, '_> {
    /// Whether `left` is taken before `right`.
    fn precedes(&self, left: &Partial, right: &Partial) -> Result<bool, WitnessError> {
        Ok(
            match self.item.cmp(&left.probability, &right.probability)? {
                Ordering::Greater => true,
                Ordering::Less => false,
                Ordering::Equal => left.sequence < right.sequence,
            },
        )
    }

    fn push(&mut self, partial: Partial) -> Result<(), WitnessError> {
        self.heap.push(partial);
        let mut at = self.heap.len() - 1;
        while at > 0 {
            let parent = (at - 1) / 2;
            if !self.precedes(&self.heap[at], &self.heap[parent])? {
                break;
            }
            self.heap.swap(at, parent);
            at = parent;
        }
        Ok(())
    }

    fn pop(&mut self) -> Result<Option<Partial>, WitnessError> {
        let Some(last) = self.heap.pop() else {
            return Ok(None);
        };
        if self.heap.is_empty() {
            return Ok(Some(last));
        }
        let top = std::mem::replace(&mut self.heap[0], last);
        let mut at = 0;
        loop {
            let left = 2 * at + 1;
            let right = left + 1;
            let mut first = at;
            if left < self.heap.len() && self.precedes(&self.heap[left], &self.heap[first])? {
                first = left;
            }
            if right < self.heap.len() && self.precedes(&self.heap[right], &self.heap[first])? {
                first = right;
            }
            if first == at {
                break;
            }
            self.heap.swap(at, first);
            at = first;
        }
        Ok(Some(top))
    }
}

/// The chain `policy` induces from `initial`, up to the accepting states:
/// each reached state's action and steps.
type Induced = BTreeMap<ProbStateId, (ProductAction, Vec<ProducedStep>)>;

/// The builder storage one witness search retains, leased from the item and
/// released when the search ends. Retention is admitted before ownership
/// changes.
struct Retained<'i, 'a> {
    item: &'i ItemExec<'a>,
    lease: StorageLease,
}

impl<'i, 'a> Retained<'i, 'a> {
    fn new(item: &'i ItemExec<'a>) -> Result<Self, WitnessError> {
        Ok(Self {
            item,
            lease: item.kernel(item.storage().reserve(0))?,
        })
    }

    /// Admit `bytes` more retained storage.
    fn retain(&mut self, bytes: usize) -> Result<(), WitnessError> {
        let bytes = u64::try_from(bytes).map_err(|_| WitnessError::InvalidState)?;
        let total = self.lease.bytes().saturating_add(bytes);
        self.item.kernel(self.lease.resize(total))?;
        Ok(())
    }

    /// Admit one state or edge visit against the item-wide count.
    fn visit(&self) -> Result<(), WitnessError> {
        Ok(self.item.visit()?)
    }
}

fn slots(count: usize, size: usize) -> Result<usize, WitnessError> {
    count.checked_mul(size).ok_or(WitnessError::InvalidState)
}

fn native_action<'p>(
    product: &'p ProbProduct,
    state: ProbStateId,
    policy: &[Option<usize>],
    held: &mut Retained<'_, '_>,
) -> Result<&'p ProductAction, WitnessError> {
    let edges = product.outgoing(state);
    let selected = if product.kind == ProductKind::Dtmc {
        0
    } else {
        policy
            .get(state.index())
            .copied()
            .flatten()
            .ok_or(WitnessError::NoChoice {
                state: state.index(),
            })?
    };
    let mut distinct = 0usize;
    for (index, edge) in edges.iter().enumerate() {
        held.visit()?;
        let mut seen = false;
        for previous in &edges[..index] {
            held.visit()?;
            if same_action(&previous.choice, &edge.choice) {
                seen = true;
                break;
            }
        }
        if !seen {
            if distinct == selected {
                if matches!(
                    edge.choice,
                    ProductAction::Identity(_) | ProductAction::TerminalStutter
                ) {
                    return Ok(&edge.choice);
                }
                return Err(WitnessError::MalformedAction {
                    state: state.index(),
                });
            }
            distinct = distinct.saturating_add(1);
        }
    }
    Err(WitnessError::NoChoice {
        state: state.index(),
    })
}

fn native_steps(
    product: &ProbProduct,
    state: ProbStateId,
    action: &ProductAction,
    held: &mut Retained<'_, '_>,
) -> Result<Vec<ProducedStep>, WitnessError> {
    let selected = |edge: &&super::ProbEdge| {
        product.kind == ProductKind::Dtmc || same_action(&edge.choice, action)
    };
    let mut count = 0usize;
    for _ in product.outgoing(state).iter().filter(selected) {
        held.visit()?;
        count = count.checked_add(1).ok_or(WitnessError::InvalidState)?;
    }
    held.retain(slots(count, std::mem::size_of::<ProducedStep>())?)?;
    held.retain(slots(count, std::mem::size_of::<ProbStateId>())?)?;
    held.retain(std::mem::size_of::<(
        ProbStateId,
        (ProductAction, Vec<ProducedStep>),
    )>())?;
    let mut steps = Vec::new();
    steps
        .try_reserve_exact(count)
        .map_err(|_| WitnessError::InvalidState)?;
    for (position, edge) in product
        .outgoing(state)
        .iter()
        .enumerate()
        .filter(|(_, edge)| selected(edge))
    {
        steps.push(ProducedStep {
            action: edge.choice.clone(),
            draw: edge.draw.clone(),
            probability: edge.probability.clone(),
            elapsed: edge.elapsed.clone(),
            to: edge.to,
            edge: position,
            rewards: edge.rewards.clone(),
        });
    }
    let mut mass = held.item.zero()?;
    for step in &steps {
        mass = held.item.add(&mass, &step.probability)?;
    }
    if !is_one(&mass) {
        return Err(WitnessError::MalformedAction {
            state: state.index(),
        });
    }
    steps.retain(|step| is_positive(&step.probability));
    Ok(steps)
}

fn induce(
    product: &ProbProduct,
    policy: &[Option<usize>],
    initial: ProbStateId,
    accepting: &[bool],
    stopped: Option<&[bool]>,
    held: &mut Retained<'_, '_>,
) -> Result<Induced, WitnessError> {
    let mut induced = Induced::new();
    held.retain(std::mem::size_of::<ProbStateId>())?;
    let mut queue = VecDeque::new();
    queue
        .try_reserve_exact(1)
        .map_err(|_| WitnessError::InvalidState)?;
    queue.push_back(initial);
    while let Some(state) = queue.pop_front() {
        held.visit()?;
        let accepts = accepting
            .get(state.index())
            .copied()
            .ok_or(WitnessError::InvalidState)?;
        if accepts
            || stopped.is_some_and(|stopped| stopped.get(state.index()) == Some(&true))
            || induced.contains_key(&state)
            || product.outgoing(state).is_empty()
        {
            continue;
        }
        let index = state.index();
        let (action, steps) = if stopped.is_some() {
            let action = native_action(product, state, policy, held)?;
            let steps = native_steps(product, state, action, held)?;
            (action.clone(), steps)
        } else {
            let action = policy_action(product, state, policy, held.item)?
                .ok_or(WitnessError::NoChoice { state: index })?;
            let steps = action_steps(product, state, &action, held.item)?
                .ok_or(WitnessError::MalformedAction { state: index })?;
            (action, steps)
        };
        queue
            .try_reserve_exact(steps.len())
            .map_err(|_| WitnessError::InvalidState)?;
        queue.extend(steps.iter().map(|step| step.to));
        induced.insert(state, (action, steps));
    }
    Ok(induced)
}

/// The states of the induced chain from which an accepting state is
/// reachable: one reverse breadth-first search from the accepting states.
fn reaching(
    induced: &Induced,
    accepting: &[bool],
    held: &mut Retained<'_, '_>,
) -> Result<BTreeSet<ProbStateId>, WitnessError> {
    let mut predecessors: BTreeMap<ProbStateId, Vec<ProbStateId>> = BTreeMap::new();
    let mut queue = VecDeque::new();
    let mut reaching: BTreeSet<ProbStateId> = BTreeSet::new();
    for (state, (_, steps)) in induced {
        held.visit()?;
        for step in steps {
            held.visit()?;
            if !predecessors.contains_key(&step.to) {
                held.retain(std::mem::size_of::<(ProbStateId, Vec<ProbStateId>)>())?;
            }
            held.retain(std::mem::size_of::<ProbStateId>())?;
            let predecessors = predecessors.entry(step.to).or_default();
            predecessors
                .try_reserve_exact(1)
                .map_err(|_| WitnessError::InvalidState)?;
            predecessors.push(*state);
            if accepting.get(step.to.index()).copied().unwrap_or(false) && !reaching.contains(state)
            {
                held.retain(std::mem::size_of::<ProbStateId>().saturating_mul(2))?;
                queue
                    .try_reserve_exact(1)
                    .map_err(|_| WitnessError::InvalidState)?;
                reaching.insert(*state);
                queue.push_back(*state);
            }
        }
    }
    while let Some(state) = queue.pop_front() {
        held.visit()?;
        for predecessor in predecessors.get(&state).into_iter().flatten() {
            held.visit()?;
            if !reaching.contains(predecessor) {
                held.retain(std::mem::size_of::<ProbStateId>().saturating_mul(2))?;
                queue
                    .try_reserve_exact(1)
                    .map_err(|_| WitnessError::InvalidState)?;
                reaching.insert(*predecessor);
                queue.push_back(*predecessor);
            }
        }
    }
    Ok(reaching)
}

/// Produce FR-202's path-set witness on the chain `policy` induces from
/// `initial`: the paths that first reach an `accepting` state, most probable
/// first, until their exact sum exceeds `past`, and the policy's action at
/// each state they leave that `scope` resolves. A partial path at a state
/// from which no accepting state is reachable is not extended.
///
/// `Ok(None)` only when the induced chain's finite paths do not have enough
/// mass to cross `past`. Resource exhaustion is `WitnessError::Limit`, naming
/// the actual path, transition-work or rational-bit setting; it is never
/// mathematical insufficiency.
///
/// # Errors
///
/// [`WitnessError`] when the inputs do not fit the product, or the policy
/// selects no well-formed action at a reached state.
#[allow(
    clippy::too_many_arguments,
    reason = "The witness producer takes the product, policy and bounds together."
)]
pub fn produce_witness(
    product: &ProbProduct,
    policy: &[Option<usize>],
    scope: WitnessScope,
    initial: ProbStateId,
    accepting: &[bool],
    past: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Option<ProducedWitness>, WitnessError> {
    produce_witness_stopping(
        product, policy, scope, initial, accepting, None, past, limits, item,
    )
}

/// Search finite paths while stopping at either verdict of a direct state event.
#[allow(clippy::too_many_arguments)]
pub fn produce_witness_stopping(
    product: &ProbProduct,
    policy: &[Option<usize>],
    scope: WitnessScope,
    initial: ProbStateId,
    accepting: &[bool],
    stopped: Option<&[bool]>,
    past: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Option<ProducedWitness>, WitnessError> {
    produce_with_goal(
        product,
        policy,
        scope,
        initial,
        accepting,
        stopped,
        WitnessGoal::Mass(past),
        limits,
        item,
    )
}

/// The product, policy and limits needed to search represented rejecting
/// cylinders of a bounded partial product.
pub struct PartialRejectingWitnessInput<'a> {
    pub product: &'a ProbProduct,
    pub policy_product: &'a ProbProduct,
    pub policy: &'a [Option<usize>],
    pub scope: WitnessScope,
    pub initial: ProbStateId,
    pub rejecting: &'a [bool],
    pub stopped: &'a [bool],
    pub past: &'a Q,
    pub limits: &'a ExactProbLimits,
}

/// Search the represented rejecting cylinders of a bounded partial product.
///
/// Unlike [`produce_witness_stopping`], this candidate search deliberately
/// accepts incomplete transition rows: the partial product may have omitted
/// successors at its state limit. It only sums paths that are present and end
/// at a decided rejecting monitor state. It never assigns probability to an
/// omitted edge. The caller must independently replay the returned path set
/// before settling a refutation.
#[implements("FR-203-AC-40")]
pub fn produce_partial_rejecting_witness(
    input: PartialRejectingWitnessInput<'_>,
    item: &ItemExec<'_>,
) -> Result<Option<ProducedWitness>, WitnessError> {
    let PartialRejectingWitnessInput {
        product,
        policy_product,
        policy,
        scope,
        initial,
        rejecting,
        stopped,
        past,
        limits,
    } = input;
    if rejecting.len() != product.states.len()
        || stopped.len() != product.states.len()
        || policy_product.states.len() < product.states.len()
        || initial.index() >= product.states.len()
    {
        return Err(WitnessError::InvalidState);
    }

    let mut held = Retained::new(item)?;
    let mut induced = Induced::new();
    let mut queue = VecDeque::new();
    held.retain(std::mem::size_of::<ProbStateId>())?;
    queue
        .try_reserve_exact(1)
        .map_err(|_| WitnessError::InvalidState)?;
    queue.push_back(initial);

    while let Some(state) = queue.pop_front() {
        held.visit()?;
        if stopped[state.index()] || induced.contains_key(&state) {
            continue;
        }
        let edges = product.outgoing(state);
        if edges.is_empty() {
            continue;
        }

        // A single edge-choice group is a product-internal continuation
        // (for example, a post-state step). At scheduler states, use the
        // candidate policy chosen on the lower completion.
        let mut choices = Vec::<&ProductAction>::new();
        for edge in edges {
            held.visit()?;
            if !choices
                .iter()
                .any(|choice| same_action(choice, &edge.choice))
            {
                held.retain(std::mem::size_of::<&ProductAction>())?;
                choices
                    .try_reserve_exact(1)
                    .map_err(|_| WitnessError::InvalidState)?;
                choices.push(&edge.choice);
            }
        }
        let action = if choices.len() == 1 {
            (*choices[0]).clone()
        } else if product.kind == ProductKind::Dtmc {
            // A workload product has no scheduler decision. Do not combine
            // distinct action groups into one stochastic row.
            return Ok(None);
        } else {
            let Some(action) = policy_action(policy_product, state, policy, item)? else {
                return Ok(None);
            };
            action
        };
        if !matches!(
            &action,
            ProductAction::Identity(_)
                | ProductAction::PostState(_)
                | ProductAction::TerminalStutter
        ) {
            // Timed row-factor and other choice forms have their own evidence
            // semantics; this bounded ordinary-product candidate does not
            // reinterpret them.
            return Ok(None);
        }

        let selected = |edge: &super::ProbEdge| same_action(&edge.choice, &action);
        let count = edges.iter().filter(|edge| selected(edge)).count();
        if count == 0 {
            continue;
        }
        held.retain(slots(count, std::mem::size_of::<ProducedStep>())?)?;
        let mut steps = Vec::new();
        steps
            .try_reserve_exact(count)
            .map_err(|_| WitnessError::InvalidState)?;
        for (position, edge) in edges.iter().enumerate().filter(|(_, edge)| selected(edge)) {
            steps.push(ProducedStep {
                action: edge.choice.clone(),
                draw: edge.draw.clone(),
                probability: edge.probability.clone(),
                elapsed: edge.elapsed.clone(),
                to: edge.to,
                edge: position,
                rewards: edge.rewards.clone(),
            });
        }
        queue
            .try_reserve_exact(steps.len())
            .map_err(|_| WitnessError::InvalidState)?;
        queue.extend(steps.iter().map(|step| step.to));
        induced.insert(state, (action, steps));
    }

    search_induced(
        induced,
        scope,
        initial,
        rejecting,
        WitnessGoal::Mass(past),
        limits,
        &mut held,
    )
}

enum WitnessGoal<'a> {
    Mass(&'a Rational),
    Quantile {
        level: &'a Rational,
        never: &'a [bool],
        strict: bool,
    },
}

/// Produce FR-202's V/N path set, classifying nonactivation separately.
#[allow(clippy::too_many_arguments)]
pub fn produce_quantile_witness(
    product: &ProbProduct,
    policy: &[Option<usize>],
    scope: WitnessScope,
    initial: ProbStateId,
    accepting: &[bool],
    never: &[bool],
    level: &Rational,
    strict: bool,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Option<ProducedWitness>, WitnessError> {
    if never.len() != product.states.len() {
        return Err(WitnessError::InvalidState);
    }
    produce_with_goal(
        product,
        policy,
        scope,
        initial,
        accepting,
        None,
        WitnessGoal::Quantile {
            level,
            never,
            strict,
        },
        limits,
        item,
    )
}

#[allow(clippy::too_many_arguments)]
fn produce_with_goal(
    product: &ProbProduct,
    policy: &[Option<usize>],
    scope: WitnessScope,
    initial: ProbStateId,
    accepting: &[bool],
    stopped: Option<&[bool]>,
    goal: WitnessGoal<'_>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Option<ProducedWitness>, WitnessError> {
    super::observe_path_search();
    if accepting.len() != product.states.len() || initial.index() >= product.states.len() {
        return Err(WitnessError::InvalidState);
    }
    if stopped.is_some_and(|stopped| stopped.len() != product.states.len()) {
        return Err(WitnessError::InvalidState);
    }
    let mut held = Retained::new(item)?;
    let induced = induce(product, policy, initial, accepting, stopped, &mut held)?;
    search_induced(induced, scope, initial, accepting, goal, limits, &mut held)
}

/// A randomized witness: the entry at each state the randomized policy's
/// chain reaches before accepting, and the path set it induces.
#[derive(Clone, Debug)]
pub struct ProducedRandomizedWitness {
    /// Entries in state order; a state with one certain action carries
    /// [`EntryChoice::Action`].
    pub entries: Vec<(ProbStateId, EntryChoice)>,
    /// The paths, most probable first. Each path's probability, and each
    /// step's `probability`, includes the entry's choice weight.
    pub paths: Vec<ProducedPath>,
}

impl From<ProducedWitness> for ProducedRandomizedWitness {
    fn from(witness: ProducedWitness) -> Self {
        Self {
            entries: witness
                .entries
                .into_iter()
                .map(|(state, action)| (state, EntryChoice::Action(action)))
                .collect(),
            paths: witness.paths,
        }
    }
}

/// Produce FR-202's path set on the chain a memoryless randomized `policy`
/// induces (FR-413 randomized witness): the paths that first reach an
/// `accepting` state, most probable first, until their exact sum exceeds
/// `past`, with the randomized entry at each state the chain reaches.
///
/// # Errors
///
/// [`WitnessError`] when the policy selects no well-formed entry at a reached
/// state, or a resource limit is exhausted.
pub fn produce_randomized_witness(
    product: &ProbProduct,
    policy: &[Option<SchedulerChoice>],
    initial: ProbStateId,
    accepting: &[bool],
    past: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Option<ProducedRandomizedWitness>, WitnessError> {
    super::observe_path_search();
    let mut held = Retained::new(item)?;
    let entries = witness_scheduler(
        product,
        policy,
        WitnessScope::EveryScheduler,
        initial,
        accepting,
        limits,
        item,
    )?;
    let mut induced = Induced::new();
    for (state, entry) in &entries {
        held.visit()?;
        let alternatives = match entry {
            EntryChoice::Action(action) => vec![(action.clone(), item.one()?)],
            EntryChoice::Randomized(alternatives) => alternatives.clone(),
        };
        let mut folded = Vec::new();
        for (action, weight) in &alternatives {
            let steps = action_steps(product, *state, action, item)?.ok_or(
                WitnessError::MalformedAction {
                    state: state.index(),
                },
            )?;
            for mut step in steps {
                held.visit()?;
                step.probability = item.mul(&step.probability, weight)?;
                folded.push(step);
            }
        }
        let placeholder = alternatives
            .first()
            .map(|(action, _)| action.clone())
            .ok_or(WitnessError::NoChoice {
                state: state.index(),
            })?;
        induced.insert(*state, (placeholder, folded));
    }
    let found = search_induced(
        induced,
        WitnessScope::EveryScheduler,
        initial,
        accepting,
        WitnessGoal::Mass(past),
        limits,
        &mut held,
    )?;
    Ok(found.map(|witness| ProducedRandomizedWitness {
        entries,
        paths: witness.paths,
    }))
}

#[allow(clippy::too_many_arguments)]
fn search_induced(
    induced: Induced,
    scope: WitnessScope,
    initial: ProbStateId,
    accepting: &[bool],
    goal: WitnessGoal<'_>,
    limits: &ExactProbLimits,
    held: &mut Retained<'_, '_>,
) -> Result<Option<ProducedWitness>, WitnessError> {
    let item = held.item;
    let reaching = reaching(&induced, accepting, held)?;
    let accepts = |state: ProbStateId| accepting.get(state.index()).copied().unwrap_or(false);
    let transition_limit = || WitnessError::Limit {
        limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::ExactProbMaxTransitions,
        value: u64::try_from(limits.model.limits.max_transitions).unwrap_or(u64::MAX),
    };
    let rational_limit = || WitnessError::Limit {
        limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::ExactProbMaxRationalBits,
        value: limits.max_rational_bits,
    };
    if limits.model.limits.max_transitions == 0 {
        return Err(transition_limit());
    }
    let one = item.one()?;
    if !rational_fits(&one, limits.max_rational_bits) {
        return Err(rational_limit());
    }
    held.retain(std::mem::size_of::<Partial>())?;
    let mut frontier = Frontier {
        item,
        heap: Vec::new(),
    };
    frontier.push(Partial {
        probability: one.clone(),
        sequence: 0,
        state: initial,
        last: None,
    })?;
    let mut sequence = 0_u64;
    let mut expansions = 0_usize;
    let mut pushes = 1_usize;
    let mut paths: Vec<ProducedPath> = Vec::new();
    let mut sum = item.zero()?;
    let mut never_mass = item.zero()?;
    let mut violating_mass = item.zero()?;
    while let Some(partial) = frontier.pop()? {
        held.visit()?;
        if accepts(partial.state) {
            if u64::try_from(paths.len()).map_or(true, |count| count >= limits.max_witness_paths) {
                return Err(WitnessError::Limit {
                    limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::ExactProbMaxWitnessPaths,
                    value: limits.max_witness_paths,
                });
            }
            sum = item.add(&sum, &partial.probability)?;
            if !rational_fits(&sum, limits.max_rational_bits) {
                return Err(rational_limit());
            }
            let mut link = partial.last.as_deref();
            let mut length = 0usize;
            while let Some(current) = link {
                induced
                    .get(&current.from)
                    .and_then(|(_, steps)| steps.get(current.index))
                    .ok_or(WitnessError::InvalidState)?;
                length = length.checked_add(1).ok_or(WitnessError::InvalidState)?;
                link = current.parent.as_deref();
            }
            held.retain(
                slots(length, std::mem::size_of::<ProducedStep>())?
                    .saturating_add(std::mem::size_of::<ProducedPath>()),
            )?;
            paths
                .try_reserve_exact(1)
                .map_err(|_| WitnessError::InvalidState)?;
            let sufficient = match &goal {
                WitnessGoal::Mass(past) => item.gt(&sum, past)?,
                WitnessGoal::Quantile {
                    level,
                    never,
                    strict,
                } => {
                    if never.get(partial.state.index()).copied().unwrap_or(false) {
                        never_mass = item.add(&never_mass, &partial.probability)?;
                    } else {
                        violating_mass = item.add(&violating_mass, &partial.probability)?;
                    }
                    let coefficient = if *strict {
                        item.copy(level)?
                    } else {
                        item.sub(&one, level)?
                    };
                    let remaining = item.sub(&one, &never_mass)?;
                    let threshold = item.mul(&coefficient, &remaining)?;
                    for value in [&never_mass, &violating_mass, &threshold] {
                        if !rational_fits(value, limits.max_rational_bits) {
                            return Err(rational_limit());
                        }
                    }
                    if *strict {
                        is_positive(&violating_mass) && item.ge(&violating_mass, &threshold)?
                    } else {
                        item.gt(&violating_mass, &threshold)?
                    }
                }
            };
            paths.push(ProducedPath {
                steps: partial.steps(&induced)?,
                probability: partial.probability,
            });
            if sufficient {
                held.retain(slots(
                    induced
                        .values()
                        .filter(|(action, _)| resolves(scope, action))
                        .count(),
                    std::mem::size_of::<(ProbStateId, ProductAction)>(),
                )?)?;
                return Ok(Some(ProducedWitness {
                    entries: entries(&induced, scope)?,
                    paths,
                }));
            }
            continue;
        }
        let Some((_, steps)) = induced.get(&partial.state) else {
            continue;
        };
        expansions += 1;
        if expansions > limits.model.limits.max_transitions {
            return Err(transition_limit());
        }
        for (index, step) in steps.iter().enumerate() {
            held.visit()?;
            if !accepts(step.to) && !reaching.contains(&step.to) {
                continue;
            }
            pushes += 1;
            if pushes > limits.model.limits.max_transitions {
                return Err(transition_limit());
            }
            let probability = item.mul(&partial.probability, &step.probability)?;
            if !rational_fits(&probability, limits.max_rational_bits) {
                return Err(rational_limit());
            }
            sequence += 1;
            held.retain(
                std::mem::size_of::<Partial>().saturating_add(std::mem::size_of::<Link>()),
            )?;
            frontier
                .heap
                .try_reserve_exact(1)
                .map_err(|_| WitnessError::InvalidState)?;
            frontier.push(Partial {
                probability,
                sequence,
                state: step.to,
                last: Some(Rc::new(Link {
                    from: partial.state,
                    index,
                    parent: partial.last.clone(),
                })),
            })?;
        }
    }
    Ok(None)
}

/// The scope's entries on every state the induced chain reaches before it
/// accepts: the evidence states the paths leave and the continuation states
/// beside them.
fn entries(
    induced: &Induced,
    scope: WitnessScope,
) -> Result<Vec<(ProbStateId, ProductAction)>, WitnessError> {
    let count = induced
        .values()
        .filter(|(action, _)| resolves(scope, action))
        .count();
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(count)
        .map_err(|_| WitnessError::InvalidState)?;
    for (state, (action, _)) in induced {
        if resolves(scope, action) {
            entries.push((*state, action.clone()));
        }
    }
    Ok(entries)
}

/// Whether `scope`'s witness scheduler names `action`'s choice.
#[implements("FR-196-AC-16", "FR-202-AC-3")]
fn resolves(scope: WitnessScope, action: &ProductAction) -> bool {
    match scope {
        WitnessScope::EveryScheduler => true,
        WitnessScope::Workload => match action {
            ProductAction::UnitDelay
            | ProductAction::EnterIdleDelay
            | ProductAction::EnterIdleTail
            | ProductAction::IdleDelay
            | ProductAction::IdleObserve
            | ProductAction::WorkloadResolve { .. }
            | ProductAction::FreeDelays(_) => true,
            ProductAction::Reset => false,
            ProductAction::Identity(_)
            | ProductAction::PostState(_)
            | ProductAction::TerminalStutter => false,
        },
    }
}

impl From<Fail> for WitnessError {
    fn from(fail: Fail) -> Self {
        match fail {
            Fail::Stopped(record) => Self::Stopped(record.into()),
            Fail::Kernel(_) => Self::InvalidState,
        }
    }
}

impl From<Box<fsl_foundation::stop_record::StopRecord>> for WitnessError {
    fn from(record: Box<fsl_foundation::stop_record::StopRecord>) -> Self {
        Self::Stopped(record.into())
    }
}

#[cfg(test)]
mod tests {
    use super::super::item::fixture;
    use super::super::{ProbEdge, ProbKey};
    use super::*;
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel, Integer, Value};
    use fsl_eval::context::{EvalContext, StorageSettings};
    use fsl_foundation::stop_record::StopCause;
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    use ix_trace_rs::trace;

    thread_local! {
        static ITEM: &'static ItemExec<'static> = fixture::shared(Cancel::new());
    }

    /// The test thread's item: every value a test builds is leased from it.
    fn item() -> &'static ItemExec<'static> {
        ITEM.with(|item| *item)
    }

    /// An item whose builder storage holds at most `builder_bytes`.
    fn limited_item(builder_bytes: u64) -> &'static ItemExec<'static> {
        let bounds: &'static Bounds =
            Box::leak(Box::new(Bounds::new(fixture::LIMITS, Cancel::new())));
        let settings = StorageSettings {
            builder: "exact_prob.storage_bytes",
            pending: "exact_prob.storage_bytes",
        };
        let storage = StorageLimits {
            pending_bytes: 1 << 30,
            builder_bytes,
        };
        Box::leak(Box::new(ItemExec::new(
            EvalContext::route_root(bounds, storage, settings),
            u64::MAX,
        )))
    }

    /// An item that admits `visits` state and edge visits.
    fn visit_limited_item(visits: u64) -> &'static ItemExec<'static> {
        fixture::shared_with(Cancel::new(), visits, fixture::LIMITS.integer_bits)
    }

    fn rational(value: i64) -> Q {
        fraction(value, 1)
    }

    fn fraction(numerator: i64, denominator: i64) -> Q {
        item()
            .small(numerator, denominator)
            .expect("nonzero denominator")
    }

    fn no_rewards() -> Rewards {
        item().boxed(Vec::new()).expect("an empty reward list")
    }

    fn terminal_product() -> ProbProduct {
        let state = ProbStateId(0);
        ProbProduct {
            states: vec![ProbKey {
                binding: None,
                activation_binding: None,
                model: vec![0],
                monitor: None,
                accumulator: None,
                pending: None,
                certificate_state: None,
            }],
            kind: ProductKind::Dtmc,
            edges: vec![ProbEdge {
                from: state,
                choice: ProductAction::TerminalStutter,
                action: None,
                draw: None,
                to: state,
                probability: rational(1),
                elapsed: rational(0),
                rewards: no_rewards(),
            }],
            initial: vec![(0, None, state)],
            decided: Vec::new(),
            labels: vec![vec![false]],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        }
    }

    fn tick(name: &str) -> ProductAction {
        ProductAction::Identity(
            item()
                .boxed(fsl_eval::simulation::model::ScheduledIdentity {
                    operation: format!("\"{name}\""),
                    receiver: crate::exact_probabilistic::item::fixture::object_reference(
                        item(),
                        "1",
                        "n",
                    ),
                    arguments: Vec::new(),
                })
                .expect("an admitted identity"),
        )
    }

    fn tied_edge(draw: Option<i64>, to: usize, probability: Q) -> ProbEdge {
        let choice = tick("tick");
        ProbEdge {
            from: ProbStateId(0),
            action: match &choice {
                ProductAction::Identity(identity) => Some(identity.clone()),
                _ => None,
            },
            choice,
            draw: draw.map(|draw| {
                item()
                    .boxed(vec![Value::Integer(Integer::from(draw))])
                    .expect("an admitted draw")
            }),
            to: ProbStateId(to),
            probability,
            elapsed: rational(0),
            rewards: no_rewards(),
        }
    }

    /// Five edges of one operation from state 0: two undrawn edges to state 1
    /// of 1/4 each, one undrawn edge to state 2 of 1/4, and two edges drawing
    /// 7 to state 1 of 1/8 each. The undrawn pair and the drawn pair are each
    /// one observable step; a different post-state or draw stays apart.
    fn tied_product() -> ProbProduct {
        let mut product = terminal_product();
        product.kind = ProductKind::Mdp;
        product.edges = vec![
            tied_edge(None, 1, fraction(1, 4)),
            tied_edge(None, 1, fraction(1, 4)),
            tied_edge(None, 2, fraction(1, 4)),
            tied_edge(Some(7), 1, fraction(1, 8)),
            tied_edge(Some(7), 1, fraction(1, 8)),
        ];
        product
    }

    #[trace("TC-639", "FR-204-AC-38")]
    #[test]
    fn action_steps_sum_tied_edges_and_keep_other_draws_and_post_states_apart() {
        let product = tied_product();
        let steps = action_steps(&product, ProbStateId(0), &tick("tick"), item())
            .expect("the item does not stop")
            .expect("an offered action whose steps sum to 1");
        let shape: Vec<_> = steps
            .iter()
            .map(|step| (step.to.index(), step.draw.is_some(), step.edge))
            .collect();
        assert_eq!(shape, [(1, false, 0), (2, false, 2), (1, true, 3)]);
        let sums: Vec<_> = steps.iter().map(|step| step.probability.clone()).collect();
        assert_eq!(sums, [fraction(1, 2), fraction(1, 4), fraction(1, 4)]);
        assert!(
            action_steps(&product, ProbStateId(0), &tick("other"), item())
                .expect("the item does not stop")
                .is_none()
        );
    }

    #[trace("TC-639", "FR-204-AC-38")]
    #[test]
    fn action_steps_charge_each_edge_and_only_comparisons_within_a_post_state() {
        let product = tied_product();
        // Five edges, and one comparison for each of: edge 1 (against step 0),
        // edge 3 (against step 0, the draw differs), edge 4 (against step 0,
        // then the drawn step); edge 2 reaches a post-state of its own. Each
        // is one visit of the item, so a bound of exactly that many admits the
        // action and one fewer stops it.
        let charges = 5 + 1 + 1 + 2;
        let steps = action_steps(
            &product,
            ProbStateId(0),
            &tick("tick"),
            visit_limited_item(charges),
        )
        .expect("the visits are within the bound")
        .expect("an offered action");
        assert_eq!(steps.len(), 3);
        let refused = action_steps(
            &product,
            ProbStateId(0),
            &tick("tick"),
            visit_limited_item(charges - 1),
        );
        assert!(matches!(
            refused,
            Err(WitnessError::Stopped(stopped)) if stopped.0.cause == StopCause::SearchLimit
        ));
        let refused = action_steps(
            &product,
            ProbStateId(0),
            &tick("tick"),
            visit_limited_item(3),
        );
        assert!(matches!(
            refused,
            Err(WitnessError::Stopped(stopped)) if stopped.0.cause == StopCause::SearchLimit
        ));
    }

    #[trace("TC-637", "FR-202-AC-22")]
    #[test]
    fn wide_native_action_is_reserved_before_any_step_is_materialized() {
        let width = 128usize;
        let mut product = terminal_product();
        let mut edge = product.edges.remove(0);
        edge.probability = item()
            .ratio(
                &Integer::from(1_i64),
                &Integer::from(u64::try_from(width).unwrap()),
            )
            .expect("a nonzero denominator");
        product.edges = vec![edge; width];
        // The probabilities are shared, already leased handles, so the
        // retention is the slots alone: the initial state, each step and
        // its post-state, and the action's entry.
        let entry = std::mem::size_of::<(ProbStateId, (ProductAction, Vec<ProducedStep>))>();
        let exact = std::mem::size_of::<ProbStateId>()
            + width * (std::mem::size_of::<ProducedStep>() + std::mem::size_of::<ProbStateId>())
            + entry;

        // The whole retention is admitted, and the action materializes its
        // full fanout.
        let mut held = Retained::new(item()).expect("a lease");
        let induced = induce(
            &product,
            &[Some(0)],
            ProbStateId(0),
            &[false],
            Some(&[false]),
            &mut held,
        )
        .expect("the logical retention budget is admitted");
        assert_eq!(induced.len(), 1);
        assert_eq!(induced[&ProbStateId(0)].1.len(), width);
        assert_eq!(held.lease.bytes(), u64::try_from(exact).unwrap());
        drop(induced);
        drop(held);

        // One byte short stops at the last reservation, before the first
        // owned step is built: only the slots reserved earlier are held.
        let short = limited_item(u64::try_from(exact).unwrap() - 1);
        let mut held = Retained::new(short).expect("a lease");
        let result = induce(
            &product,
            &[Some(0)],
            ProbStateId(0),
            &[false],
            Some(&[false]),
            &mut held,
        );
        assert!(matches!(
            result,
            Err(WitnessError::Stopped(stopped)) if stopped.0.cause == StopCause::StorageLimit
        ));
        assert_eq!(
            held.lease.bytes(),
            u64::try_from(exact - entry).unwrap(),
            "one byte short must stop before the first owned step is built"
        );
    }

    #[trace("TC-637", "FR-202-AC-11")]
    #[test]
    fn zero_producer_budgets_return_the_actual_setting_before_evidence() {
        let product = terminal_product();
        let paths = ExactProbLimits {
            max_witness_paths: 0,
            ..ExactProbLimits::default()
        };
        let mut frontier = ExactProbLimits::default();
        frontier.model.limits.max_transitions = 0;
        let arithmetic = ExactProbLimits {
            max_rational_bits: 0,
            ..ExactProbLimits::default()
        };
        for (limits, expected) in [
            (paths, ModelCheckLimit::ExactProbMaxWitnessPaths),
            (frontier, ModelCheckLimit::ExactProbMaxTransitions),
            (arithmetic, ModelCheckLimit::ExactProbMaxRationalBits),
        ] {
            assert!(
                matches!(produce_witness(&product,&[Some(0)],WitnessScope::EveryScheduler,ProbStateId(0),&[true],&rational(0),&limits,item()),Err(WitnessError::Limit { limit, value: 0 }) if limit == expected)
            );
        }
    }

    #[trace("TC-637", "FR-202-AC-11")]
    #[test]
    fn mathematical_insufficiency_is_distinct_from_a_producer_stop() {
        let product = terminal_product();
        assert!(produce_witness(
            &product,
            &[Some(0)],
            WitnessScope::EveryScheduler,
            ProbStateId(0),
            &[false],
            &rational(0),
            &ExactProbLimits::default(),
            item()
        )
        .expect("the chain is well formed and no budget is exhausted")
        .is_none());
        assert!(produce_witness(
            &product,
            &[Some(0)],
            WitnessScope::EveryScheduler,
            ProbStateId(0),
            &[true],
            &rational(0),
            &ExactProbLimits::default(),
            item()
        )
        .expect("the initial target has unit mass")
        .is_some());
    }
}
