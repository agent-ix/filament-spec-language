// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned elapsed region continuation, quotient and signed values.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use crate::exact_probabilistic::route::{
    FundedProbability, ProbabilityFunding, ProbabilityOperations,
};
use filament_canonical::{Encode, Node, NodeRef, Sink, Writer};
use filament_exact::{Cancel, IntegerDecimalBudget, Rational, WorkScope};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{DelayClass, ModelSystem, TimedSystem};
use fsl_foundation::budget::Budget;
#[cfg(test)]
use fsl_replay::ProbabilityKeyAdmission;
use ix_trace_rs::implements;
use serde_json::{json, Value as JsonValue};

use fsl_engine_kernel::model_check::scc::{walk_components, Walk};

use super::{
    configured, fault, lattice_undefined, one, zero, Builder, DState, ExactProbLimits, Form, Halt,
    MonitorVerdict, Planned, ProbBuild, ProbKey, ProbProduct, ProductAction, ProductRefusal,
    SourceMap, SourceSet, TraceStep,
};

type SourceKey = Vec<u8>;

#[path = "elapsed_region/long_run.rs"]
pub mod long_run;

#[path = "elapsed_region/solve.rs"]
mod solve;
pub use solve::{solve, solve_at, Solution};

#[derive(Clone)]
struct Choice {
    action: ProductAction,
    edges: Vec<(usize, Rational)>,
}

/// Continuation facts derived from the complete source, without a measure.
pub struct SourceGraph {
    lattice: bool,
    product_states: usize,
    keys: Vec<SourceKey>,
    fresh: Vec<bool>,
    choices: Vec<Vec<Choice>>,
    ticks: SourceSet<(usize, usize)>,
    divergent: SourceSet<SourceKey>,
    source_grid: Option<long_run::Grid>,
    clock_identities: Vec<Vec<u8>>,
}

#[path = "elapsed_region/funded_source.rs"]
mod funded_source;
#[path = "elapsed_region/source_region.rs"]
mod source_region;

/// Producer-private continuation metadata for an elapsed product.
pub struct Analysis {
    source: Rc<SourceGraph>,
    region: bool,
    mixed: bool,
}

/// Build the symbolic elapsed product and its complete source continuation.
#[implements("FR-877-AC-7", "FR-877-AC-8", "FR-877-AC-14")]
pub fn build<'s, 'a, N: ProbabilityOperations>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &'s Cancel,
    region: bool,
    operations: N,
) -> Result<(ProbBuild, Option<Analysis>), ProductRefusal> {
    match configured(
        system,
        timed,
        claim,
        limits,
        cancel,
        Some(region),
        operations,
    )?
    .run_symbolic()
    {
        Err(shape @ ProductRefusal::TimedFormShape { .. }) => {
            match lattice_undefined(system, claim, limits, cancel, Some(region), operations)? {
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

fn source_part<'a>(node: NodeRef<'a>, at: usize) -> Result<NodeRef<'a>, filament_canonical::Error> {
    match node.node() {
        Node::Array(parts) => parts.clone().nth(at),
        _ => None,
    }
    .ok_or_else(|| filament_canonical::Error::Serialize("source projection member".into()))
}

fn source_fraction(row: NodeRef<'_>) -> Result<u64, filament_canonical::Error> {
    let Node::Array(parts) = row.node() else {
        return Err(filament_canonical::Error::Serialize(
            "source clock row".into(),
        ));
    };
    if parts.len() == 3 {
        return Ok(0);
    }
    let Node::String(text) = source_part(row, 3)?.node() else {
        return Err(filament_canonical::Error::Serialize(
            "source fraction".into(),
        ));
    };
    text.parse()
        .map_err(|_| filament_canonical::Error::Serialize("source fraction".into()))
}

fn source_decimal<S: Sink + ?Sized>(
    mut value: u64,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_canonical::Error> {
    let mut digits = [0_u8; 20];
    let mut start = digits.len();
    loop {
        start -= 1;
        digits[start] = b'0' + u8::try_from(value % 10).expect("one decimal digit");
        value /= 10;
        if value == 0 {
            break;
        }
    }
    writer.string(std::str::from_utf8(&digits[start..]).expect("decimal digits are ASCII"))
}

struct SourceProjection<'a> {
    root: NodeRef<'a>,
}

impl Encode for SourceProjection<'_> {
    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let model = source_part(source_part(self.root, 4)?, 1)?;
        let Node::Array(clocks) = source_part(model, 4)?.node() else {
            return Err(filament_canonical::Error::Serialize(
                "source clock family".into(),
            ));
        };
        writer.begin_array()?;
        for at in 1..=3 {
            source_part(model, at)?.encode_into(writer)?;
        }
        writer.begin_array()?;
        for row in clocks.clone() {
            writer.begin_array()?;
            for at in 0..3 {
                source_part(row, at)?.encode_into(writer)?;
            }
            let fraction = source_fraction(row)?;
            let mut rank = 0_u64;
            if fraction > 0 {
                for (at, previous) in clocks.clone().enumerate() {
                    let class = source_fraction(previous)?;
                    if class == 0 || class > fraction {
                        continue;
                    }
                    let mut repeated = false;
                    for before in clocks.clone().take(at) {
                        if source_fraction(before)? == class {
                            repeated = true;
                            break;
                        }
                    }
                    if !repeated {
                        rank += 1;
                    }
                }
            }
            source_decimal(rank, writer)?;
            writer.end_array()?;
        }
        writer.end_array()?;
        source_part(self.root, 7)?.encode_into(writer)?;
        writer.end_array()
    }
}

#[implements("FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
fn project_admitted<'fund>(
    key: &ProbKey,
    admission: &mut impl FundedProbability<'fund>,
) -> Result<SourceKey, ProductRefusal> {
    let key = key
        .certificate_state
        .as_ref()
        .ok_or_else(|| fault("elapsed-key-exists"))?;
    let parsed = admission
        .read_identity(key.as_bytes(), IdentityLimits::default())
        .map_err(|error| super::source_admission_refusal(admission.refusal(error)))?;
    let model = source_part(
        source_part(parsed.root(), 4).map_err(|_| fault("elapsed-model-key"))?,
        1,
    )
    .map_err(|_| fault("elapsed-model-key"))?;
    let clocks = source_part(model, 4).map_err(|_| fault("elapsed-model-clocks"))?;
    let Node::Array(clocks) = clocks.node() else {
        return Err(fault("elapsed-model-clocks"));
    };
    let count = u64::try_from(clocks.len())
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    admission
        .work(count.saturating_mul(count).saturating_mul(count))
        .map_err(|_| {
            super::source_admission_refusal(
                admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
            )
        })?;
    admission
        .encode_identity(
            &SourceProjection {
                root: parsed.root(),
            },
            IdentityLimits::default(),
        )
        .map_err(|error| super::source_admission_refusal(admission.refusal(error)))
}

#[implements("FR-877-AC-14", "FR-877-AC-18")]
fn choices(product: &ProbProduct) -> Vec<Vec<Choice>> {
    match choices_with(
        product,
        &mut |left, right| Ok::<bool, std::convert::Infallible>(super::same_action(left, right)),
        &mut |action| Ok(action.clone()),
        &mut |probability| Ok(probability.clone()),
        None,
    ) {
        Ok(choices) => choices,
        Err(never) => match never {},
    }
}

#[implements("FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
fn choices_with<E>(
    product: &ProbProduct,
    same_action: &mut impl FnMut(&ProductAction, &ProductAction) -> Result<bool, E>,
    copy_action: &mut impl FnMut(&ProductAction) -> Result<ProductAction, E>,
    copy_probability: &mut impl FnMut(&Rational) -> Result<Rational, E>,
    mut capacity: super::SourceCapacity<'_, E>,
) -> Result<Vec<Vec<Choice>>, E> {
    let admitted = capacity.is_some();
    let mut result = Vec::new();
    super::reserve_source_capacity_with(&mut result, product.states.len(), &mut capacity)?;
    let rows = product.ids().map(|state| {
        let mut groups: Vec<Choice> = Vec::new();
        for edge in product.outgoing(state) {
            if edge.probability.is_zero() {
                continue;
            }
            let mut matching = None;
            for (at, choice) in groups.iter().enumerate() {
                if same_action(&choice.action, &edge.choice)? {
                    matching = Some(at);
                    break;
                }
            }
            let probability = copy_probability(&edge.probability)?;
            if let Some(at) = matching {
                super::reserve_source_capacity_with(&mut groups[at].edges, 1, &mut capacity)?;
                groups[at].edges.push((edge.to.index(), probability));
            } else {
                super::reserve_source_capacity_with(&mut groups, 1, &mut capacity)?;
                let action = copy_action(&edge.choice)?;
                let edges = if admitted {
                    let mut edges = Vec::new();
                    super::reserve_source_capacity_with(&mut edges, 1, &mut capacity)?;
                    edges.push((edge.to.index(), probability));
                    edges
                } else {
                    vec![(edge.to.index(), probability)]
                };
                groups.push(Choice { action, edges });
            }
        }
        Ok(groups)
    });
    if admitted {
        for row in rows {
            result.push(row?);
        }
        Ok(result)
    } else {
        rows.collect()
    }
}

#[implements("FR-877-AC-14", "FR-877-AC-16")]
fn components(
    adjacency: &[Vec<usize>],
    allowed: &BTreeSet<usize>,
    poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
) -> Result<Vec<Vec<usize>>, ProductRefusal> {
    components_in(
        adjacency,
        allowed.iter().copied(),
        &mut |state| allowed.contains(&state),
        poll,
        None::<&Rc<RefCell<dyn ProbabilityFunding<'_>>>>,
    )
}

/// The walk's hooks: borrowed membership and original source admission. Every
/// root, step, source and popped node polls; an edge of the reverse table is
/// polled only under admission. Buffers, reservations and bulk fills go to the
/// admission in the kernel's order, and each component is sorted and retained
/// as it closes.
struct SourceWalk<'a, A: ?Sized, C> {
    admission: Option<&'a Rc<RefCell<A>>>,
    contains: &'a mut C,
    poll: &'a mut dyn FnMut() -> Result<(), ProductRefusal>,
    component: Vec<usize>,
    result: Vec<Vec<usize>>,
}

impl<'fund, A: ProbabilityFunding<'fund> + ?Sized, C: FnMut(usize) -> bool> Walk
    for SourceWalk<'_, A, C>
{
    type Error = ProductRefusal;

    fn node(&mut self) -> Result<(), ProductRefusal> {
        (self.poll)()
    }

    fn edge(&mut self) -> Result<(), ProductRefusal> {
        if self.admission.is_some() {
            (self.poll)()?;
        }
        Ok(())
    }

    fn contains(&mut self, node: usize) -> bool {
        (self.contains)(node)
    }

    fn buffer<T>(&mut self, count: usize) -> Result<Vec<T>, ProductRefusal> {
        traversal_buffer(self.admission, count)
    }

    fn reserve<T>(&mut self, values: &mut Vec<T>, more: usize) -> Result<(), ProductRefusal> {
        traversal_reserve(self.admission, values, more)
    }

    fn bulk(&mut self, units: usize) -> Result<(), ProductRefusal> {
        traversal_work(self.admission, Some(units))
    }

    fn member(&mut self, node: usize) -> Result<(), ProductRefusal> {
        traversal_reserve(self.admission, &mut self.component, 1)?;
        self.component.push(node);
        Ok(())
    }

    fn close(&mut self) -> Result<(), ProductRefusal> {
        let mut component = std::mem::take(&mut self.component);
        super::source_sort_usizes(self.admission, &mut component).map_err(traversal_refusal)?;
        traversal_reserve(self.admission, &mut self.result, 1)?;
        self.result.push(component);
        Ok(())
    }
}

/// The SCC kernel with borrowed membership and original source admission.
#[implements("FR-877-AC-14", "FR-877-AC-16", "FR-204-AC-45")]
fn components_in<'fund, I: Iterator<Item = usize> + Clone>(
    adjacency: &[Vec<usize>],
    allowed: I,
    contains: &mut impl FnMut(usize) -> bool,
    poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
) -> Result<Vec<Vec<usize>>, ProductRefusal> {
    let mut walk = SourceWalk {
        admission,
        contains,
        poll,
        component: Vec::new(),
        result: Vec::new(),
    };
    walk_components(
        adjacency.len(),
        allowed,
        |state, next| adjacency[state].get(next).copied(),
        &mut walk,
    )?;
    traversal_work(admission, Some(0))?;
    Ok(walk.result)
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
    let reached = backwards_in(
        adjacency,
        targets.iter().copied(),
        &mut |_| true,
        poll,
        None::<&Rc<RefCell<dyn ProbabilityFunding<'_>>>>,
    )?;
    Ok(reached
        .into_iter()
        .enumerate()
        .filter_map(|(at, reached)| reached.then_some(at))
        .collect())
}

#[implements("FR-877-AC-12", "FR-877-AC-16", "FR-204-AC-45")]
fn backwards_in<'fund>(
    adjacency: &[Vec<usize>],
    targets: impl Iterator<Item = usize>,
    is_target: &mut impl FnMut(usize) -> bool,
    poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
) -> Result<Vec<bool>, ProductRefusal> {
    let mut reverse = traversal_buffer(admission, adjacency.len())?;
    traversal_work(admission, Some(adjacency.len()))?;
    reverse.resize_with(adjacency.len(), Vec::new);
    for (state, edges) in adjacency.iter().enumerate() {
        poll()?;
        for next in edges {
            if admission.is_some() {
                poll()?;
            }
            traversal_reserve(admission, &mut reverse[*next], 1)?;
            reverse[*next].push(state);
        }
    }
    let mut reached = traversal_buffer(admission, adjacency.len())?;
    traversal_work(admission, Some(adjacency.len()))?;
    reached.resize(adjacency.len(), false);
    let mut queue = VecDeque::new();
    for state in targets {
        traversal_work(admission, Some(1))?;
        if !is_target(state) {
            continue;
        }
        super::reserve_source_queue_capacity(admission, &mut queue, 1)
            .map_err(traversal_refusal)?;
        reached[state] = true;
        queue.push_back(state);
    }
    while !queue.is_empty() {
        poll()?;
        let state = queue
            .pop_front()
            .expect("a nonempty reverse queue has a front");
        for next in &reverse[state] {
            if admission.is_some() {
                poll()?;
            }
            if !reached[*next] {
                super::reserve_source_queue_capacity(admission, &mut queue, 1)
                    .map_err(traversal_refusal)?;
                reached[*next] = true;
                queue.push_back(*next);
            }
        }
    }
    traversal_work(admission, Some(0))?;
    Ok(reached)
}

fn traversal_refusal(halt: Halt) -> ProductRefusal {
    match halt {
        Halt::Refusal(refusal) => refusal,
        Halt::Undefined(_) => fault("source-collection-does-not-read-predicates"),
    }
}

#[implements("FR-204-AC-45")]
fn traversal_work<'fund>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    count: Option<usize>,
) -> Result<(), ProductRefusal> {
    super::source_collection_work(admission, count).map_err(traversal_refusal)
}

#[implements("FR-204-AC-45")]
fn traversal_reserve<'fund, T>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    values: &mut Vec<T>,
    count: usize,
) -> Result<(), ProductRefusal> {
    super::reserve_source_capacity(admission, values, count).map_err(traversal_refusal)
}

#[implements("FR-204-AC-45")]
fn traversal_buffer<'fund, T>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    count: usize,
) -> Result<Vec<T>, ProductRefusal> {
    if admission.is_none() {
        return Ok(Vec::with_capacity(count));
    }
    let mut values = Vec::new();
    traversal_reserve(admission, &mut values, count)?;
    Ok(values)
}

#[implements("FR-204-AC-45")]
fn traversal_sorted_find<'fund>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    values: &[usize],
    state: usize,
) -> Result<Result<usize, usize>, ProductRefusal> {
    let (mut lower, mut upper) = (0, values.len());
    while lower < upper {
        traversal_work(admission, Some(1))?;
        let at = lower + (upper - lower) / 2;
        match values[at].cmp(&state) {
            std::cmp::Ordering::Less => lower = at + 1,
            std::cmp::Ordering::Greater => upper = at,
            std::cmp::Ordering::Equal => return Ok(Ok(at)),
        }
    }
    Ok(Err(lower))
}

impl<'r, 'a, 'c, 'fund, N: ProbabilityOperations> Builder<'r, 'a, 'c, 'fund, N> {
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

    #[implements("FR-877-AC-16", "FR-877-AC-17", "FR-877-AC-21", "FR-204-AC-45")]
    pub(super) fn source_tick(&mut self, at: usize, state: &DState) -> super::Step<Vec<Planned>> {
        let mut planned = self.source_buffer::<Planned>(1)?;
        planned.push(self.reset_source_clock(at, state, &[])?);
        Ok(planned)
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
        let target = self.state_in(&region, state)?;
        let taken = TraceStep {
            choice_source: None,
            choice: Some(ProductAction::TerminalStutter),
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

    #[implements("FR-877-AC-16", "FR-877-AC-17", "FR-877-AC-21", "FR-204-AC-45")]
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
        super::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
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

#[cfg(all(test, feature = "test-support"))]
mod source_admission_tests {
    use super::*;
    use crate::exact_probabilistic::{
        product_construction_counts, reset_product_construction_counts, ProductConstructionCounts,
        ProductStop,
    };
    use filament_exact::{CancelCause, Charge, ChargePoint, Integer, LimitKind};
    use ix_trace_rs::trace;

    fn world() -> crate::timed_world::World {
        world_with_given("")
    }

    fn world_with_given(given: &str) -> crate::timed_world::World {
        crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("pulse", &["x"])]),
            "profile ev = \"filament.temporal.timed/v1\";\n",
            &format!("{}\n\
                pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
                post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
                time invariant Bounded when {{ true }} {{ self.x <= 1 ms }}\n{given}\n\
                probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{\
                quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}\n",
                crate::timed_world::DENSE),
        )
    }

    fn limits() -> ExactProbLimits {
        let mut limits = ExactProbLimits::default();
        limits.document.storage_bytes = 1 << 26;
        limits
    }

    #[trace("FR-204-AC-45", "FR-877-AC-10")]
    #[test]
    fn source_constructor_preserves_consumed_storage_before_graph_allocation() {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let work = WorkScope::new(system.meter_limits());
        let cancel = Cancel::new();
        let limits = limits();
        let mut storage = limits.document.storage_bytes;
        reset_product_construction_counts();
        let result = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            limits.document.storage_bytes,
            &cancel,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        );
        assert!(
            matches!(result, Err(ProductRefusal::Stopped(ProductStop::Limit {
            limit: fsl_replay_base::model_check::limits::ModelCheckLimit::CertificateMaxWorkingBytes, value,
        })) if value == limits.document.storage_bytes)
        );
        assert_eq!(storage, limits.document.storage_bytes);
        assert_eq!(
            product_construction_counts(),
            ProductConstructionCounts::default()
        );
        assert_eq!(work.consumed_work(), 1);
    }

    #[trace("FR-204-AC-45", "FR-877-AC-10")]
    #[test]
    fn source_constructor_cannot_reset_spent_original_work() {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let mut accounting = system.meter_limits();
        accounting.work_units = 5;
        let work = WorkScope::new(accounting);
        work.meter()
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
            .expect("the caller's earlier phase spent its original allowance");
        let cancel = Cancel::new();
        let limits = limits();
        let mut storage = 17;
        reset_product_construction_counts();
        let result = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            limits.document.storage_bytes,
            &cancel,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        );
        assert!(
            matches!(result, Err(ProductRefusal::PredicateRefused(outcome))
            if matches!(outcome.as_ref(), fsl_eval::simulation::model::ClauseOutcome::Incomplete(error)
                if error.limit_kind == LimitKind::WorkUnits))
        );
        assert_eq!(work.consumed_work(), 5);
        assert_eq!(storage, 17);
        assert_eq!(
            product_construction_counts(),
            ProductConstructionCounts::default()
        );
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn source_constructor_retains_the_original_scalar_refusal_before_undecided_conversion() {
        let world =
            world_with_given("pre ScalarBudget using v on M::Call::pulse { self.phase + 8 > 0 }");
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let mut accounting = system.meter_limits();
        accounting.integer_bits = 3;
        let work = WorkScope::new(accounting);
        let cancel = Cancel::new();
        let limits = limits();
        let mut storage = 0;
        let result = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            limits.document.storage_bytes,
            &cancel,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        );
        assert!(
            matches!(
                &result,
                Err(ProductRefusal::Expansion(
                    fsl_eval::simulation::ExpansionStop {
                        limit: Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(
                            LimitKind::IntegerBits,
                        )),
                        ..
                    }
                ))
            ),
            "the original guard expansion must retain its scalar stop: {:?}",
            result.as_ref().err(),
        );
    }

    #[trace("FR-204-AC-45", "FR-877-AC-10")]
    #[test]
    fn source_constructor_keeps_both_stricter_storage_ceilings() {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let work = WorkScope::new(system.meter_limits());
        let cancel = Cancel::new();
        for (caller_bound, operation_bound) in [(1, 1 << 26), (1 << 26, 1)] {
            let mut limits = limits();
            limits.document.storage_bytes = operation_bound;
            let mut storage = 0;
            reset_product_construction_counts();
            let result = SourceGraph::build_admitted(
                &system,
                claim,
                &limits,
                &work,
                &mut storage,
                caller_bound,
                &cancel,
             crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations);
            assert!(matches!(
                result,
                Err(ProductRefusal::Stopped(ProductStop::Limit {
                    limit: fsl_replay_base::model_check::limits::ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: 1,
                }))
            ));
            assert_eq!(storage, 0);
            assert_eq!(
                product_construction_counts(),
                ProductConstructionCounts::default()
            );
        }
    }

    #[trace("FR-204-AC-45", "FR-877-AC-10")]
    #[test]
    fn source_constructor_preserves_original_cancellation_before_allocation() {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let work = WorkScope::new(system.meter_limits());
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let limits = limits();
        let mut storage = 29;
        reset_product_construction_counts();
        let result = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            limits.document.storage_bytes,
            &cancel,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        );
        assert!(matches!(
            result,
            Err(ProductRefusal::Stopped(ProductStop::Cancelled(
                CancelCause::Deadline
            )))
        ));
        assert_eq!(storage, 29);
        assert_eq!(work.consumed_work(), 0);
        assert_eq!(
            product_construction_counts(),
            ProductConstructionCounts::default()
        );
    }

    #[trace("FR-877-AC-7", "FR-877-AC-10", "FR-204-AC-45")]
    #[test]
    fn source_constructor_refuses_unqualified_given_carry_and_clock_identity_shapes() {
        let given = world_with_given("delay M::Call::pulse ~ discrete { 1 ms: 1 };");
        let timer = |n: &str| {
            json!({"record": {"type": crate::timed_world::ident("Timer"),
            "fields": {"n": {"integer": n}}}})
        };
        let collection = |written| {
            crate::timed_world::world_holding(
            &crate::timed_world::timers_document(2, &[("drop", if written { &["ts"][..] } else { &[][..] })]),
            "profile ev = \"filament.temporal.timed/v1\";\n",
            &format!("{}\npre DropGuard using v on M::Call::drop {{ true }}\n{}\n\
                probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{\
                quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}\n",
                crate::timed_world::DENSE,
                if written { "post DropFilter using v on M::Call::drop { self.ts = filter(e in pre(self.ts): e.n = 2) }" } else { "" }),
            &json!({"ts": {"sequence": [timer("1"), timer("2")]}}),
        )
        };
        for (world, carries) in [
            (given, false),
            (collection(true), true),
            (collection(false), false),
        ] {
            let system = world.system();
            let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
            let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
            assert_eq!(timed.carries_clocks(), carries);
            let work = WorkScope::new(system.meter_limits());
            let cancel = Cancel::new();
            let limits = limits();
            let mut storage = 0;
            reset_product_construction_counts();
            let result = SourceGraph::build_admitted(
                &system,
                claim,
                &limits,
                &work,
                &mut storage,
                limits.document.storage_bytes,
                &cancel,
             crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations);
            assert!(matches!(result, Err(ProductRefusal::TimedFormShape { .. })));
            assert_eq!(
                product_construction_counts(),
                ProductConstructionCounts::default()
            );
        }
    }

    #[trace("FR-196-AC-6", "FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
    #[test]
    fn admitted_source_constructor_preserves_actual_legacy_source_keys_and_divergence() {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let work = WorkScope::new(system.meter_limits());
        let cancel = Cancel::new();
        let limits = limits();
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            &cancel,
            Some(true),
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let mut legacy =
            SourceGraph::build(&builder).unwrap_or_else(|_| panic!("tiny source builds"));
        let mut storage = 37;
        let mut admitted = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            limits.document.storage_bytes,
            &cancel,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        assert_eq!(admitted.keys, legacy.keys);
        assert_eq!(admitted.fresh, legacy.fresh);
        assert_eq!(admitted.ticks, legacy.ticks);
        assert_eq!(admitted.divergent, legacy.divergent);
        assert_eq!(admitted.choices.len(), legacy.choices.len());
        for (paid, original) in admitted.choices.iter().zip(&legacy.choices) {
            assert_eq!(
                paid.len(),
                original.len(),
                "grouping order survives requested-layout admission"
            );
            for (paid, original) in paid.iter().zip(original) {
                assert!(super::super::same_action(&paid.action, &original.action));
                assert_eq!(
                    paid.edges, original.edges,
                    "exact positive draw probabilities are unchanged"
                );
            }
        }
        assert!(
            !admitted.divergent.is_empty(),
            "the actual pulse source diverges"
        );
        assert!(storage > 37 && work.consumed_work() > 0);
        builder
            .explore()
            .unwrap_or_else(|_| panic!("tiny objective builds"));
        let mut meter = work.meter();
        let mut admission = ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            limits.document.storage_bytes,
            &cancel,
        );
        for node in &builder.nodes {
            assert_eq!(
                project_admitted(&node.key, &mut admission).unwrap(),
                project(&node.key).unwrap()
            );
            assert_eq!(
                admitted
                    .is_locked_admitted(&node.key, &mut admission)
                    .unwrap(),
                legacy.is_locked(&node.key).unwrap()
            );
        }
        let mut unknown = builder.nodes[0].key.clone();
        let mut wire: JsonValue =
            serde_json::from_slice(unknown.certificate_state.as_ref().unwrap().as_bytes()).unwrap();
        wire[4][1][3] = json!("999");
        unknown.certificate_state = Some(
            fsl_replay_base::product_action::ProbabilityProductKey::from_canonical_bytes(
                serde_json::to_vec(&wire).unwrap(),
            ),
        );
        assert_eq!(
            admitted
                .is_locked_admitted(&unknown, &mut admission)
                .unwrap(),
            None
        );
        assert_eq!(legacy.is_locked(&unknown).unwrap(), None);
        legacy.fresh.fill(false);
        assert_eq!(legacy.is_locked(&builder.nodes[0].key).unwrap(), None);
        admitted.fresh.fill(false);
        assert_eq!(
            admitted
                .is_locked_admitted(&builder.nodes[0].key, &mut admission)
                .unwrap(),
            None,
            "a known projection without a fresh source member is unavailable"
        );
        builder.source_graph = Some(Rc::new(legacy));
        assert!(matches!(
            builder.moves(0),
            Err(Halt::Refusal(ProductRefusal::Internal(cause)))
                if cause.invariant() == "elapsed-source-lock-requires-fresh-source-member"
        ));
    }

    #[trace("FR-204-AC-35", "FR-877-AC-12", "FR-877-AC-17")]
    #[test]
    fn a_real_mixed_tie_keeps_due_dispatch_without_an_idle_summary() {
        let world = crate::timed_world::mixed_elapsed_race_world(
            "profile ev = \"filament.temporal.timed/v1\";\n",
            "probabilistic Refuted using ev on M over (c: M::Call) under every scheduler \
             on origin { quantile 0.75 of (elapsed from holds(c.inflight) until holds(c.late) \
             within 4 ms) <= 1 ms }\n",
            1,
        );
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Refuted");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let cancel = Cancel::new();
        let limits = limits();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            &cancel,
            Some(true),
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let source = SourceGraph::build(&builder).unwrap_or_else(|halt| match halt {
            Halt::Refusal(cause) => panic!("native source: {cause:?}"),
            Halt::Undefined(_) => panic!("model-only source has no predicate"),
        });
        builder.source_graph = Some(Rc::new(source));
        builder.explore().unwrap_or_else(|halt| match halt {
            Halt::Refusal(cause) => panic!("native objective: {cause:?}"),
            Halt::Undefined(_) => panic!("the original Boolean observation is defined"),
        });
        let mut ties = 0;
        for (at, node) in builder.nodes.iter().enumerate() {
            if node.state.tied.is_empty() {
                continue;
            }
            ties += 1;
            let edges = builder
                .edges
                .iter()
                .filter(|edge| edge.from.index() == at)
                .collect::<Vec<_>>();
            assert_eq!(
                edges.len(),
                node.state.tied.len(),
                "both native due choices remain"
            );
            for edge in edges {
                assert!(matches!(edge.choice, ProductAction::Identity(_)));
                assert!(edge
                    .action
                    .as_ref()
                    .is_some_and(|identity| node.state.tied.contains(identity)));
                assert!(
                    edge.elapsed.is_zero(),
                    "a due choice stays at the same instant"
                );
            }
        }
        assert!(
            ties > 0,
            "the unchanged public mixed fixture reaches a real tie"
        );
    }

    #[trace("FR-877-AC-10", "FR-877-AC-12", "FR-877-AC-17")]
    #[test]
    fn a_fresh_native_source_lock_still_offers_its_idle_summary_without_pending_due() {
        let world = world_with_given("delay M::Call::pulse ~ discrete { 2 ms: 1 };\n");
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let cancel = Cancel::new();
        let limits = limits();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            &cancel,
            Some(true),
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let source = SourceGraph::build(&builder).unwrap_or_else(|halt| match halt {
            Halt::Refusal(cause) => panic!("native source: {cause:?}"),
            Halt::Undefined(_) => panic!("model-only source has no predicate"),
        });
        builder.source_graph = Some(Rc::new(source));
        builder.explore().unwrap_or_else(|halt| match halt {
            Halt::Refusal(cause) => panic!("native objective: {cause:?}"),
            Halt::Undefined(_) => panic!("the original Boolean observation is defined"),
        });
        let source = builder.source_graph.as_ref().unwrap();
        let mut locks = 0;
        for (at, node) in builder.nodes.iter().enumerate() {
            if node.state.tail != super::super::Tail::Running || !node.state.tied.is_empty() {
                continue;
            }
            if source.is_locked(&node.key).unwrap() == Some(true) {
                locks += 1;
                assert!(builder.edges.iter().any(|edge| {
                    edge.from.index() == at && matches!(edge.choice, ProductAction::EnterIdleTail)
                }));
            }
        }
        assert!(
            locks > 0,
            "Given2 has no support in the native x=1 firing window"
        );
    }
}

#[cfg(test)]
mod source_traversal_tests {
    use super::*;
    use crate::exact_probabilistic::ProductStop;
    use filament_exact::{CancelCause, Charge, ChargePoint, Integer};
    use fsl_replay::ModelCheckLimit;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-45")]
    #[test]
    fn admitted_scc_and_backwards_preserve_exact_components_and_positive_paths() {
        let adjacency = vec![vec![1], vec![0, 2], vec![2], vec![4], vec![], vec![5]];
        let domain = (0..adjacency.len()).collect();
        let legacy = components(&adjacency, &domain, &mut || Ok(())).unwrap();
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 17;
        let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            1 << 20,
            &cancel,
        )));
        let mut poll = || traversal_work(Some(&admission), Some(1));
        let paid = components_in(
            &adjacency,
            0..adjacency.len(),
            &mut |_| true,
            &mut poll,
            Some(&admission),
        )
        .unwrap();
        assert_eq!(
            paid, legacy,
            "canonical SCC contents and order use the same walk"
        );
        let mut normalized = paid;
        normalized.sort();
        assert_eq!(
            normalized,
            vec![vec![0, 1], vec![2], vec![3], vec![4], vec![5]]
        );
        let reached = backwards_in(
            &adjacency,
            0..adjacency.len(),
            &mut |state| state == 2,
            &mut poll,
            Some(&admission),
        )
        .unwrap();
        assert_eq!(reached, vec![true, true, true, false, false, false],
            "the full positive path 0→1→2 is retained; unrelated cycles are not target predecessors");
        let targets = [2].into_iter().collect();
        assert_eq!(
            backwards(&adjacency, &targets, &mut || Ok(())).unwrap(),
            [0, 1, 2].into_iter().collect()
        );
        drop(admission);
        assert!(storage > 17 && work.consumed_work() > 0);
    }

    /// One walk of `components_in` over the members of a six-node graph that
    /// leave out node 4, under a work ceiling and a storage ceiling: the
    /// result, the work already consumed at each poll, and the work and
    /// storage consumed at the end.
    fn restricted_walk(
        admitted: bool,
        work_units: u64,
        storage_bytes: u64,
    ) -> (String, Vec<u64>, u64, u64) {
        let adjacency = vec![
            vec![1, 4],
            vec![2],
            vec![0, 3, 3],
            vec![5],
            vec![0],
            vec![3, 5, 4],
        ];
        let mut scalar = crate::timed_world::METER;
        scalar.work_units = work_units;
        let work = WorkScope::new(scalar);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 0;
        let admission = admitted.then(|| {
            Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                storage_bytes,
                &cancel,
            )))
        });
        let mut polls = Vec::new();
        let result = components_in(
            &adjacency,
            [0, 1, 2, 3, 5].into_iter(),
            &mut |state| state != 4,
            &mut || {
                polls.push(work.consumed_work());
                traversal_work(admission.as_ref(), Some(1))
            },
            admission.as_ref(),
        );
        let result = format!("{result:?}");
        drop(admission);
        (result, polls, work.consumed_work(), storage)
    }

    /// FNV-1a, so a long record of a walk is one literal.
    fn digest(record: &str) -> u64 {
        record.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
        })
    }

    /// The restricted walk's components, polls, charges and first refusal at
    /// every work and storage ceiling, recorded as literals.
    #[trace("FR-204-AC-45")]
    #[test]
    fn restricted_walk_keeps_its_polls_charges_and_refusal_points() {
        let components = "Ok([[0, 1, 2], [3, 5]])";
        let (result, polls, work, storage) = restricted_walk(false, u64::MAX, u64::MAX);
        assert_eq!(result, components);
        let unadmitted = (polls.len(), work, storage);

        let (result, polls, work, storage) = restricted_walk(true, u64::MAX, u64::MAX);
        assert_eq!(result, components);
        let admitted = (polls.len(), work, storage, digest(&format!("{polls:?}")));
        let by_work = (0..=work)
            .map(|ceiling| format!("{:?};", restricted_walk(true, ceiling, u64::MAX)))
            .collect::<String>();
        let by_storage = (0..=storage)
            .map(|ceiling| format!("{:?};", restricted_walk(true, u64::MAX, ceiling)))
            .collect::<String>();
        assert_eq!(
            (unadmitted, admitted, digest(&by_work), digest(&by_storage)),
            (
                (35, 0, 0),
                (53, 901, 782, 16_399_501_146_757_293_615),
                15_439_563_752_010_771_003,
                8_231_304_821_732_047_257
            )
        );
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn admitted_large_reverse_component_sorts_within_original_work_ceiling() {
        let count = 128;
        let adjacency = (0..count)
            .map(|state| vec![(state + 1) % count])
            .collect::<Vec<_>>();
        let mut scalar = crate::timed_world::METER;
        scalar.work_units = 30_000;
        let work = WorkScope::new(scalar);
        work.meter()
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(17_u64)))
            .unwrap();
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 0;
        let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            1 << 20,
            &cancel,
        )));
        let result = components_in(
            &adjacency,
            0..count,
            &mut |_| true,
            &mut || traversal_work(Some(&admission), Some(1)),
            Some(&admission),
        )
        .unwrap();
        assert_eq!(
            result,
            vec![(0..count).collect::<Vec<_>>()],
            "the reverse DFS order is sorted without quadratic insertion shifts"
        );
        assert!(work.consumed_work() > 17 && work.consumed_work() <= scalar.work_units);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn admitted_traversal_retains_spent_storage_and_false_mask_cancellation() {
        let adjacency = vec![Vec::new(); 8];
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            23,
            &cancel,
        )));
        let error = components_in(
            &adjacency,
            0..8,
            &mut |_| true,
            &mut || Ok(()),
            Some(&admission),
        )
        .unwrap_err();
        assert!(matches!(
            error,
            ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: 23,
            })
        ));
        drop(admission);
        assert_eq!(
            storage, 23,
            "the first traversal allocation uses the spent original prefix"
        );

        let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            1 << 20,
            &cancel,
        )));
        let mut visited = 0;
        let error = backwards_in(
            &adjacency,
            0..8,
            &mut |_| {
                visited += 1;
                cancel.cancel(CancelCause::Deadline);
                false
            },
            &mut || traversal_work(Some(&admission), Some(1)),
            Some(&admission),
        )
        .unwrap_err();
        assert!(matches!(
            error,
            ProductRefusal::Stopped(ProductStop::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(
            visited, 1,
            "false target-mask entries cannot bypass original cancellation"
        );
    }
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
            ticks: SourceMap::Legacy(BTreeMap::from([((1, 1), ())])),
            divergent: SourceMap::Legacy(BTreeMap::new()),
            source_grid: None,
            clock_identities: Vec::new(),
        };
        assert!(source
            .can_stay(&BTreeSet::from([vec![1]]), &mut || Ok(()))
            .unwrap());
        assert!(!source
            .can_stay(&BTreeSet::from([vec![0], vec![1]]), &mut || Ok(()))
            .unwrap());
    }
}
