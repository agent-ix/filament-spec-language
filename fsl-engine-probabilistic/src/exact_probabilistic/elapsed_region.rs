// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned elapsed region continuation, quotient and signed values.

use crate::exact_probabilistic::Q;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use crate::exact_probabilistic::route::{
    FundedProbability, ProbabilityFunding, ProbabilityOperations,
};
use filament_canonical::{Encode, Node, NodeRef, Sink, Writer};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{DelayClass, ModelSystem, TimedSystem};
use fsl_foundation::budget::Budget;

#[cfg(feature = "test-support")]
pub(super) fn run_private_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    long_run::run_scenario(name, scenario)
        || source_region::run_scenario(name, scenario)
        || solve::run_scenario(name, scenario)
        || source_admission_tests::run_scenario(name, scenario)
        || source_traversal_tests::run_scenario(name, scenario)
}
use ix_trace_rs::implements;
use serde_json::{json, Value as JsonValue};

use fsl_engine_kernel::model_check::scc::{walk_components, Walk};

use super::{
    configured, fault, lattice_undefined, Builder, DState, ExactProbLimits, Form, Halt,
    MonitorVerdict, Planned, ProbBuild, ProbKey, ProbProduct, ProductAction, ProductRefusal,
    SourceMap, SourceSet, TraceStep,
};
use crate::exact_probabilistic::item::ItemExec;

type SourceKey = Vec<u8>;

/// The refusal a subject's timed placement gives; a stop stays a stop.
fn subject_refusal(error: fsl_eval::simulation::model::TimedSubjectRefusal) -> ProductRefusal {
    use fsl_eval::simulation::model::TimedSubjectRefusal as Refused;
    match error {
        Refused::Construction(stop) => ProductRefusal::Expansion(stop),
        Refused::Cancelled(cause) => ProductRefusal::Stopped(super::ProductStop::Cancelled(cause)),
        Refused::NotSimulated(refusal) => ProductRefusal::NotSimulated(refusal),
        Refused::NoTimedModel { .. } | Refused::Unbounded { .. } => {
            fault("elapsed-source-timed-system")
        }
    }
}

/// The refusal a row evaluation gives; a stop stays a stop.
fn rows_refusal(
    error: crate::exact_probabilistic::rows::RowsError,
    invariant: &'static str,
) -> ProductRefusal {
    match error {
        crate::exact_probabilistic::rows::RowsError::Failed(fail) => fail.into(),
        crate::exact_probabilistic::rows::RowsError::Malformed => fault(invariant),
    }
}

/// The refusal a witness read gives; a stop stays a stop.
fn witness_refusal(
    error: crate::exact_probabilistic::WitnessError,
    invariant: &'static str,
) -> ProductRefusal {
    use crate::exact_probabilistic::WitnessError as Failed;
    match error {
        Failed::Stopped(stopped) => ProductRefusal::Stopped(super::ProductStop::Record(stopped.0)),
        Failed::Limit { limit, value } => {
            ProductRefusal::Stopped(super::ProductStop::Limit { limit, value })
        }
        _ => fault(invariant),
    }
}

#[path = "elapsed_region/long_run.rs"]
pub mod long_run;

#[path = "elapsed_region/solve.rs"]
mod solve;
pub use solve::{solve, solve_at, Solution};

#[derive(Clone)]
struct Choice {
    action: ProductAction,
    edges: Vec<(usize, Q)>,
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
pub fn build<'s, 'a, 'borrow, N: ProbabilityOperations>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    limits: &ExactProbLimits,
    region: bool,
    operations: N,
    item: &'borrow mut ItemExec<'_>,
) -> Result<(ProbBuild, Option<Analysis>), ProductRefusal>
where
    N: 'borrow,
{
    let result = configured(system, timed, claim, limits, item, Some(region), operations)?
        .run_symbolic();
    match result {
        Err(shape @ ProductRefusal::TimedFormShape { .. }) => {
            match lattice_undefined(system, claim, limits, item, Some(region), operations)? {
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

/// A byte count as the storage owner reads it.
fn storage_bytes(bytes: usize) -> u64 {
    u64::try_from(bytes).unwrap_or(u64::MAX)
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
    let Node::Array(_) = clocks.node() else {
        return Err(fault("elapsed-model-clocks"));
    };
    admission
        .poll()
        .map_err(|_| super::source_admission_refusal(admission.denied()))?;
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
fn choices(
    product: &ProbProduct,
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<Choice>>, ProductRefusal> {
    let mut poll = || {
        item.poll()
            .map_err(|record| ProductRefusal::Stopped(super::ProductStop::Record(record)))
    };
    choices_with(
        product,
        &mut poll,
        &mut |left, right| Ok::<bool, ProductRefusal>(super::same_action(left, right)),
        &mut |action| Ok(action.clone()),
        &mut |probability| Ok(probability.clone()),
        None,
    )
}

#[implements("FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
fn choices_with<E>(
    product: &ProbProduct,
    poll: &mut impl FnMut() -> Result<(), E>,
    same_action: &mut impl FnMut(&ProductAction, &ProductAction) -> Result<bool, E>,
    copy_action: &mut impl FnMut(&ProductAction) -> Result<ProductAction, E>,
    copy_probability: &mut impl FnMut(&Q) -> Result<Q, E>,
    mut capacity: super::SourceCapacity<'_, E>,
) -> Result<Vec<Vec<Choice>>, E> {
    let admitted = capacity.is_some();
    let mut result = Vec::new();
    super::reserve_source_capacity_with(&mut result, product.states.len(), &mut capacity)?;
    let rows = product.ids().map(|state| {
        poll()?;
        let mut groups: Vec<Choice> = Vec::new();
        for edge in product.outgoing(state) {
            poll()?;
            if edge.probability.is_zero() {
                continue;
            }
            let mut matching = None;
            for (at, choice) in groups.iter().enumerate() {
                poll()?;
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

impl<'r, 'a, 'c, 'setup, 'call, 'owner, 'ctx, N: ProbabilityOperations + 'owner>
    Builder<'r, 'a, 'c, 'setup, 'call, 'owner, 'ctx, N>
where
    'call: 'setup,
    'owner: 'call,
    'ctx: 'setup,
    'ctx: 'owner,
{
    #[implements("FR-877-AC-7", "FR-877-AC-8", "FR-877-AC-10", "FR-877-AC-20")]
    pub(super) fn run_symbolic(mut self) -> Result<(ProbBuild, Option<Analysis>), ProductRefusal> {
        let source = match SourceGraph::build(&mut self) {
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
        let taken = {
            let item = self.item();
            TraceStep {
                choice_source: None,
                choice: Some(ProductAction::TerminalStutter),
                action: None,
                draw: None,
                probability: item.one()?,
                elapsed_ticks: 0,
                chain: Vec::new(),
            }
        };
        let target = self.arrive(at, target, 0, &[], Some(&taken), planned, |_| false)?;
        crate::exact_probabilistic::observe_edge_construction();
        let (probability, rewards) = {
            let item = self.item();
            let zero_rewards = item.kernel(self.system.zero_rewards(&item.ctx()))?;
            (item.one()?, item.boxed(zero_rewards)?)
        };
        Ok(Planned {
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            target,
            probability,
            rewards,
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
        super::reserve_source_capacity(super::item_owner_admission(&self.owner), planned, 1)?;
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

#[cfg(feature = "test-support")]
#[path = "elapsed_region/source_admission_tests.rs"]
mod source_admission_tests;

#[cfg(feature = "test-support")]
#[path = "elapsed_region/source_traversal_tests.rs"]
mod source_traversal_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-877-AC-21", "FR-877-AC-22")]
    #[test]
    fn one_winning_given_row_does_not_establish_an_inactive_source_stay() {
        let item = crate::exact_probabilistic::item::fixture::item();
        let one = item.one().unwrap();
        let half = item.small(1, 2).unwrap();
        let choice = |edges| Choice {
            action: ProductAction::TerminalStutter,
            edges,
        };
        let source = SourceGraph {
            lattice: false,
            product_states: 3,
            keys: vec![vec![0], vec![1], vec![2], vec![0], vec![0]],
            fresh: vec![true; 5],
            choices: vec![
                vec![choice(vec![(3, half.clone()), (4, half)])],
                vec![choice(vec![(1, one.clone())])],
                vec![choice(vec![(2, one.clone())])],
                vec![choice(vec![(1, one.clone())])],
                vec![choice(vec![(2, one.clone())])],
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

/// Helpers the private scenario tests of this module share: an item whose
/// builder storage has a small bound, and the readings of a stop the funded
/// view recorded in a document error.
#[cfg(feature = "test-support")]
mod scenario_support {
    use crate::exact_probabilistic::item::{fixture, ItemExec, STORAGE_SETTING};
    use crate::exact_probabilistic::{ProductRefusal, ProductStop};
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel};
    use fsl_eval::context::{EvalContext, StorageSettings};
    use fsl_foundation::stop_record::StopCause;
    use fsl_replay_base::probability_certificate::document::vocabulary::{
        ProbabilityDocumentError, ProbabilityDocumentLimit,
    };

    /// An item whose builder storage holds at most `bytes`, so any growth a
    /// view asks for beyond it is a storage stop naming that bound.
    pub(super) fn limited(bytes: u64, cancel: Cancel) -> &'static mut ItemExec<'static> {
        let bounds: &'static Bounds = Box::leak(Box::new(Bounds::new(fixture::LIMITS, cancel)));
        Box::leak(Box::new(ItemExec::new(
            EvalContext::route_root(
                bounds,
                StorageLimits {
                    pending_bytes: bytes,
                    builder_bytes: bytes,
                },
                StorageSettings {
                    builder: STORAGE_SETTING,
                    pending: STORAGE_SETTING,
                },
            ),
            u64::MAX,
        )))
    }

    /// The cause of the stop a document error carries.
    pub(super) fn stop_cause(error: &ProbabilityDocumentError) -> Option<StopCause> {
        match error {
            ProbabilityDocumentError::Stopped(record) => Some(record.cause),
            ProbabilityDocumentError::Cancelled(cause) => Some(match cause {
                filament_exact::CancelCause::Deadline => StopCause::Deadline,
                _ => StopCause::Cancelled,
            }),
            _ => None,
        }
    }

    /// The bound a storage stop names, whether the view reports it as the
    /// stop record or as the storage-byte limit.
    pub(super) fn storage_bound(error: &ProbabilityDocumentError) -> Option<u64> {
        match error {
            ProbabilityDocumentError::Stopped(record)
                if record.cause == StopCause::StorageLimit =>
            {
                record.bound
            }
            ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound,
                ..
            } => Some(*bound),
            _ => None,
        }
    }

    /// The bound a storage stop names when a traversal reports it as a
    /// product refusal, whether as the stop record or as the working-byte limit.
    pub(super) fn refusal_storage_bound(refusal: &ProductRefusal) -> Option<u64> {
        match refusal {
            ProductRefusal::Stopped(ProductStop::Record(record))
                if record.cause == StopCause::StorageLimit =>
            {
                record.bound
            }
            ProductRefusal::Stopped(ProductStop::Limit {
                limit:
                    fsl_replay_base::result::terminal_data::ModelCheckLimit::CertificateMaxWorkingBytes,
                value,
            }) => Some(*value),
            _ => None,
        }
    }

    /// The cause of the stop a product refusal carries, whether it holds the
    /// stop record or the caller's cancellation cause.
    pub(super) fn refusal_stop_cause(refusal: &ProductRefusal) -> Option<StopCause> {
        match refusal {
            ProductRefusal::Stopped(ProductStop::Record(record)) => Some(record.cause),
            ProductRefusal::Stopped(ProductStop::Cancelled(cause)) => Some(match cause {
                filament_exact::CancelCause::Deadline => StopCause::Deadline,
                _ => StopCause::Cancelled,
            }),
            _ => None,
        }
    }

    /// The storage a refused growth needed in all, held bytes included.
    pub(super) fn storage_needed(error: &ProbabilityDocumentError) -> Option<u64> {
        match error {
            ProbabilityDocumentError::Stopped(record)
                if record.cause == StopCause::StorageLimit =>
            {
                match record.needed?.amount {
                    filament_exact::Needed::Exact(bytes) => Some(bytes),
                    _ => None,
                }
            }
            ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                actual,
                ..
            } => Some(*actual),
            _ => None,
        }
    }
}
