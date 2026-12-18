// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-6's symbolic pass over a task product (FSpec FR-418, producer side).
//!
//! The concrete search in `task_product.rs` walks event instants and can only
//! end at `RegionClosureRequired`: it never covers dense release instants.
//! This pass closes the product the way FR-418 requires. It runs the task
//! automaton `fsl-eval` lowers (the lowering the checker shares, as it shares
//! `ModelSystem`) through the engine's own [`Dbm`] and its own enumeration of
//! the finite refined regions, and returns the closed quotient: vertices
//! `(task product key, refined region)`, discrete edges, positive-delay edges
//! and the bounded subtractions the reachable edges apply.
//!
//! Nothing here calls the checker's exploration (`fsl_replay`'s
//! `explore_task_product`) or its zone code: the DBM is the engine's
//! (ADR-026 CF-6), the region walk is written here from FR-418's definition
//! of a refined region, and the quotient's shape (what is a vertex, when time
//! may pass, what an edge's identity is) is decided here. The checker then
//! recomputes all of it; a mistake the two share would have to be in the
//! lowering itself.
//!
//! Every symbolic state, edge, stored zone byte, retained byte and unit of
//! work is charged to the item's [`Budget`] before it is stored or taken
//! (FR-239).

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::mem::size_of;
use std::rc::Rc;

use crate::task_admission::key::TaskProductKey;
use filament_exact::Rational;
use fsl_eval::simulation::model::{
    AllowancePhase, CertificationRefusal, ClockAtom, EdgeKind, JobPhase, LiveJob, LocationInfo,
    TaskAutomaton, TaskAutomatonRefusal, TaskEdge, TaskLocation, TaskTemplate,
};
use fsl_eval::simulation::StateKey;
use fsl_foundation::budget::{Budget, BudgetStop, SearchPolicy};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::Setting;
use fsl_replay_base::certificate::task_product::key::{
    TaskArrivalPhase, TaskJobPhase, TaskLiveJob, TaskSchedulerControl,
};
use fsl_replay_base::task_transition::TaskTransitionTemplate;
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{One, Zero};

use super::dbm::{Bound, ConstraintEffect, Dbm};
use super::search::{widen, zone_bytes};

/// A clock bounded below and above and the position of the lower bound's
/// guard, as a cycle's advance rule reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicEffect {
    /// `(clock, bound, strict)`: the guard requires `clock > bound` when
    /// strict, else `clock >= bound`.
    pub lowers: Vec<(usize, BigInt, bool)>,
    /// `(clock, value)`: reset to a constant.
    pub resets: Vec<(usize, BigInt)>,
    /// Clocks assigned from another clock.
    pub assigned: Vec<usize>,
}

/// The identity of a symbolic edge.
#[derive(Clone, Debug)]
pub enum SymbolicIdentity {
    /// A source transition releasing no task or several at once.
    Source(filament_semantic_value::model_transition::ModelTransition),
    /// A task-scheduler action, or the release of exactly one task.
    Template(TaskTransitionTemplate),
}

/// One vertex of the closed quotient.
#[derive(Clone, Debug)]
pub struct SymbolicVertex {
    /// The task product key octets.
    pub key: StateKey,
    /// The refined region.
    pub zone: Dbm,
    /// Whether the control has taken a deadline miss.
    pub missed: bool,
}

/// A discrete edge of the quotient.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SymbolicEdge {
    /// The source vertex.
    pub from: usize,
    /// The index into [`SymbolicGraph::identities`].
    pub identity: usize,
    /// The target vertex.
    pub to: usize,
    /// The index into [`SymbolicGraph::effects`].
    pub effect: usize,
}

/// One initial symbolic state and the regions it meets.
#[derive(Clone, Debug)]
pub struct SymbolicInitial {
    /// The task product key.
    pub key: StateKey,
    /// The zero valuation held to its invariants.
    pub zone: Dbm,
    /// The vertices of the regions the zone meets.
    pub vertices: Vec<usize>,
}

/// One bounded subtraction a reachable edge applies.
#[derive(Clone, Debug)]
pub struct SymbolicSubtraction {
    /// The edge's template.
    pub template: TaskTransitionTemplate,
    /// The service clock's name.
    pub clock: String,
    /// The scaled constant.
    pub constant: BigInt,
}

/// The engine's closed refined-region quotient of a task automaton.
#[derive(Clone, Debug)]
pub struct SymbolicGraph {
    /// The scale every constant was multiplied by.
    pub scale: BigInt,
    /// The vertices, in discovery order.
    pub vertices: Vec<SymbolicVertex>,
    /// The distinct edge identities.
    pub identities: Vec<SymbolicIdentity>,
    /// The distinct clock effects.
    pub effects: Vec<SymbolicEffect>,
    /// The zero-delay edges, sorted without repeats.
    pub discrete: Vec<SymbolicEdge>,
    /// The positive-delay edges, sorted without repeats.
    pub time: Vec<(usize, usize)>,
    /// The initial symbolic states that admit a valuation.
    pub initials: Vec<SymbolicInitial>,
    /// The bounded subtractions of every reachable edge, once each.
    pub subtractions: Vec<SymbolicSubtraction>,
    /// The scaled region ceiling of each clock.
    pub ceilings: Vec<BigInt>,
    /// The work the exploration spent.
    pub work: u64,
}

/// Why the symbolic pass produced no quotient.
#[derive(Debug)]
pub enum SymbolicStop {
    /// A `zone_check.*` or `analysis.retained_bytes` bound, or a cancel.
    Budget(BudgetStop),
    /// The lowering cannot certify the set, or an allocation past a task's
    /// slot bound or a subtraction outside its guarded range is reachable.
    Uncertified,
    /// A deadline miss is reachable, so no certificate states a proof: the
    /// pass stops at the first one and leaves the verdict to the concrete
    /// search. (A miss FR-418 would allow as a time-locked `locked` node is
    /// stopped the same way: a completeness loss only.)
    Missed,
    /// The lowering refused for another reason.
    Refused(TaskAutomatonRefusal),
    /// The engine broke an invariant of its own.
    Fault(&'static str),
}

impl From<TaskAutomatonRefusal> for SymbolicStop {
    fn from(refusal: TaskAutomatonRefusal) -> Self {
        match refusal {
            TaskAutomatonRefusal::Uncertified(_) => Self::Uncertified,
            other => Self::Refused(other),
        }
    }
}

impl From<super::dbm::DbmError> for SymbolicStop {
    fn from(_: super::dbm::DbmError) -> Self {
        Self::Fault("dbm")
    }
}

/// A constant that is not an integer at the current scale.
struct Rescale(BigInt);

enum Failure {
    Stop(SymbolicStop),
    Rescale(Rescale),
}

impl<T: Into<SymbolicStop>> From<T> for Failure {
    fn from(stop: T) -> Self {
        Self::Stop(stop.into())
    }
}

type Done<T> = Result<T, Failure>;

/// Explores `automaton` into its closed refined-region quotient, charging
/// `budget` and choosing the least scale that makes every constant an
/// integer. A rescaled attempt starts over; what the dropped attempt charged
/// stays charged.
/// `same_identity` compares finite transition templates for subtraction-row
/// deduplication.
///
/// # Errors
///
/// [`SymbolicStop`] when the set is not certifiable, a bound of `budget` or a
/// cancel stops the pass, or the lowering refuses.
#[implements("FR-239-AC-8")]
pub fn explore(
    automaton: &TaskAutomaton<'_, '_, '_>,
    budget: &Budget,
    same_identity: fn(&TaskTransitionTemplate, &TaskTransitionTemplate) -> bool,
) -> Result<SymbolicGraph, SymbolicStop> {
    explore_under(automaton, budget, same_identity, SearchPolicy::V1)
}

/// Explore under the search policy selected for this task product.
///
/// # Errors
/// As [`explore`].
#[implements("FR-239-AC-8")]
pub fn explore_under(
    automaton: &TaskAutomaton<'_, '_, '_>,
    budget: &Budget,
    same_identity: fn(&TaskTransitionTemplate, &TaskTransitionTemplate) -> bool,
    policy: SearchPolicy,
) -> Result<SymbolicGraph, SymbolicStop> {
    match automaton.certification() {
        Ok(()) => {}
        Err(
            CertificationRefusal::DualWcetModeSwitch
            | CertificationRefusal::NotFixedWork
            | CertificationRefusal::EqualPriorities
            | CertificationRefusal::Jitter,
        ) => return Err(SymbolicStop::Uncertified),
    }
    let mut scale = BigInt::one();
    let mut storage = VertexStorage::default();
    let meter = budget.meter();
    loop {
        match Explorer::run(
            automaton,
            &scale,
            budget,
            same_identity,
            policy,
            &mut storage,
            meter.cancel(),
        ) {
            Ok(graph) => return Ok(graph),
            Err(Failure::Stop(stop)) => return Err(stop),
            Err(Failure::Rescale(Rescale(denominator))) => {
                scale = scale.lcm(&denominator);
            }
        }
    }
}

/// `value` in units of `1 / scale`, or the denominator that does not divide
/// the scale.
fn scaled(value: &Rational, scale: &BigInt) -> Result<BigInt, Rescale> {
    let denominator = value.denominator().as_big();
    if (scale % denominator).is_zero() {
        Ok(value.numerator().as_big() * (scale / denominator))
    } else {
        Err(Rescale(denominator.clone()))
    }
}

/// Where one clock lies against its ceiling.
#[derive(Clone)]
enum Place {
    Whole,
    Open(BigInt),
    Saturated,
}

/// A declared diagonal predicate `left - right ≺ value`.
struct Diagonal {
    left: usize,
    right: usize,
    value: BigInt,
    strict: bool,
}

/// A constraint `x_i - x_j ≺ value`.
type Cut = (usize, usize, BigInt, bool);

type RegionViews<'r, 'm> = (Cow<'r, Dbm>, Cow<'m, Dbm>);

fn bound_of(cut: &Cut) -> Bound {
    if cut.3 {
        Bound::lt(cut.2.clone())
    } else {
        Bound::le(cut.2.clone())
    }
}

/// Intersect sibling views without copying an unchanged parent matrix.
#[implements("FR-238-AC-2", "FR-249-AC-8")]
fn narrowed_views<'r, 'm>(
    region: &'r Dbm,
    meet: &'m Dbm,
    cuts: &[Cut],
) -> Result<Option<RegionViews<'r, 'm>>, super::dbm::DbmError> {
    let (mut region, mut meet) = (Cow::Borrowed(region), Cow::Borrowed(meet));
    for cut in cuts {
        let bound = bound_of(cut);
        match meet.constraint_effect(cut.0, cut.1, &bound)? {
            ConstraintEffect::Empty => return Ok(None),
            ConstraintEffect::Implied => {}
            ConstraintEffect::Tightens => {
                meet.to_mut().constrain(cut.0, cut.1, bound.clone())?;
            }
        }
        if meet.is_empty() {
            return Ok(None);
        }
        // In the walk, meet is a subset of region. Preserve the existing
        // mutation even for an empty region supplied outside that invariant.
        if !matches!(
            region.constraint_effect(cut.0, cut.1, &bound)?,
            ConstraintEffect::Implied
        ) {
            region.to_mut().constrain(cut.0, cut.1, bound)?;
        }
    }
    Ok(Some((region, meet)))
}

struct Explorer<'t, 's, 'a, 'c> {
    automaton: &'t TaskAutomaton<'t, 's, 'a>,
    scale: &'c BigInt,
    budget: &'c Budget,
    policy: SearchPolicy,
    storage: &'c mut VertexStorage,
    cancel: Option<&'c filament_exact::Cancel>,
    same_identity: fn(&TaskTransitionTemplate, &TaskTransitionTemplate) -> bool,
    dim: usize,
    ceilings: Vec<BigInt>,
    diagonals: Vec<Diagonal>,
    data: BTreeMap<StateKey, std::rc::Rc<LocationData>>,
    locations: Vec<TaskLocation>,
    index: BTreeMap<(StateKey, Fingerprint), usize>,
    /// The position in `graph.identities` of each identity.
    identities: BTreeMap<IdentityKey, usize>,
    discrete: BTreeSet<SymbolicEdge>,
    time: BTreeSet<(usize, usize)>,
    graph: SymbolicGraph,
}

/// The three route gates that admit one symbolic vertex as a unit. Keep the
/// paid prefix across rescaling, and update it only after every gate fits.
#[derive(Default)]
struct VertexStorage {
    states: u64,
    zones: u64,
    retained: u64,
}

impl VertexStorage {
    #[implements("FR-239-AC-14")]
    fn charge(&mut self, budget: &Budget, zone: u64, retained: u64) -> Result<(), BudgetStop> {
        fn next(budget: &Budget, setting: Setting, used: u64, add: u64) -> Result<u64, BudgetStop> {
            let bound = budget.bound(setting).ok_or(BudgetStop::NotHeld(setting))?;
            used.checked_add(add)
                .filter(|&total| total <= bound)
                .ok_or_else(|| {
                    LimitExceeded::new(setting, bound, u128::from(used) + u128::from(add)).into()
                })
        }
        let states = next(budget, Setting::ZoneCheckMaxSymbolicStates, self.states, 1)?;
        let retained = next(
            budget,
            Setting::AnalysisRetainedBytes,
            self.retained,
            retained,
        )?;
        let zones = next(budget, Setting::ZoneCheckMaxZoneBytes, self.zones, zone)?;
        *self = Self {
            states,
            zones,
            retained,
        };
        Ok(())
    }
}

struct LocationData {
    info: LocationInfo,
    edges: Option<Vec<TaskEdge>>,
    overflows: Vec<fsl_eval::simulation::model::Overflow>,
    /// Per edge, its identity's position, filled when first expanded.
    identities: Vec<OnceCell<usize>>,
    /// Per edge, whether its subtraction rows are recorded.
    recorded: Vec<OnceCell<()>>,
}

/// What makes two edge identities the same: the wire spelling of their
/// transitions, as `same_identity` and `same_source_transition` compare them.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum IdentityKey {
    Source(String),
    Template {
        action: u8,
        task_set: String,
        task: String,
        job_rank: u64,
        slot: u64,
        priority: Option<u64>,
        release: String,
        source: Option<String>,
    },
}

/// A zone's bounds, row by row, `None` for infinity.
type Fingerprint = Vec<Option<(BigInt, bool)>>;

/// The retained-byte estimate of one symbolic vertex (FR-255 Behavior 14):
/// the fixed size of the vertex, its index entry and its location, and the
/// lengths of the buffers they own.
#[implements("FR-239-AC-8")]
fn retained_bytes(location: &TaskLocation, key: &StateKey, zone: &Dbm) -> u64 {
    let cells = zone.dim() * zone.dim();
    let limbs: u64 = (0..zone.dim())
        .flat_map(|i| (0..zone.dim()).map(move |j| (i, j)))
        .map(|(i, j)| match zone.bound(i, j) {
            Ok(Bound::Finite { value, .. }) => value.bits().div_ceil(64),
            _ => 0,
        })
        .sum();
    let control = location.control();
    let fixed = size_of::<SymbolicVertex>() + size_of::<TaskLocation>() + size_of::<usize>();
    let buffers = 2 * key.as_bytes().len()
        + cells * (size_of::<Bound>() + size_of::<Option<(BigInt, bool)>>())
        + location.source_key().as_bytes().len()
        + control.arrival_started.len()
        + control.jobs.len() * size_of::<LiveJob>();
    // The vertex's zone and its fingerprint each hold the limbs.
    widen(fixed + buffers).saturating_add(limbs.saturating_mul(16))
}

fn fingerprint(zone: &Dbm) -> Fingerprint {
    let dim = zone.dim();
    let mut cells = Vec::with_capacity(dim * dim);
    for i in 0..dim {
        for j in 0..dim {
            cells.push(match zone.bound(i, j) {
                Ok(Bound::Finite { value, strict }) => Some((value.clone(), *strict)),
                _ => None,
            });
        }
    }
    cells
}

/// The refinement of one zone into regions ([`Explorer::regions`]): the
/// budget each narrowing charges, and the clock ceilings and diagonals it
/// cuts by.
struct RegionWalk<'w> {
    budget: &'w Budget,
    dim: usize,
    ceilings: &'w [BigInt],
    diagonals: &'w [Diagonal],
}

/// A region, or its part of the zone, held by an open level of the walk: the
/// zone itself, or a matrix shared with the levels whose cuts left it
/// unchanged, so an unchanged parent is never copied.
#[derive(Clone)]
enum View<'z> {
    Zone(&'z Dbm),
    Shared(Rc<Dbm>),
}

impl std::ops::Deref for View<'_> {
    type Target = Dbm;

    fn deref(&self) -> &Dbm {
        match self {
            Self::Zone(matrix) => matrix,
            Self::Shared(matrix) => matrix,
        }
    }
}

impl View<'_> {
    /// The view of `parent` after a narrowing: `parent`'s own matrix when the
    /// cuts left it unchanged.
    fn narrowed(&self, narrowed: Cow<'_, Dbm>) -> Self {
        match narrowed {
            Cow::Borrowed(_) => self.clone(),
            Cow::Owned(matrix) => Self::Shared(Rc::new(matrix)),
        }
    }

    fn into_owned(self) -> Dbm {
        match self {
            Self::Zone(matrix) => matrix.clone(),
            Self::Shared(matrix) => {
                Rc::try_unwrap(matrix).unwrap_or_else(|shared| (*shared).clone())
            }
        }
    }
}

/// A level of the region walk not yet entered: a clock to class, a
/// fractional order to decide, or a diagonal whose truth to decide.
enum Node<'z> {
    Clock {
        clock: usize,
        region: View<'z>,
        meet: View<'z>,
    },
    Pairs {
        pairs: Rc<[(usize, usize, BigInt)]>,
        at: usize,
        region: View<'z>,
        meet: View<'z>,
    },
    Diagonals {
        index: usize,
        region: View<'z>,
        meet: View<'z>,
    },
}

/// The next cut a clock level tries at its current class `k`.
#[derive(Clone, Copy)]
enum ClockCut {
    /// The clock is exactly `k`.
    Whole,
    /// Above the ceiling, once `k` reached it.
    Above,
    /// Strictly between `k` and `k + 1`.
    Open,
    /// Move to `k + 1`, or stop at the zone's highest value.
    Next,
    Done,
}

/// An open level of the region walk, with where it resumes once its current
/// child is finished. A level holds one class of one clock, one pair of open
/// clocks or one diagonal, so the heap stack holds one entry per clock, pair
/// and diagonal on the current path.
enum Level<'z> {
    Clock {
        clock: usize,
        region: View<'z>,
        meet: View<'z>,
        ceiling: BigInt,
        highest: Option<BigInt>,
        k: BigInt,
        next: ClockCut,
        /// Whether this level pushed a place for its current child.
        placed: bool,
    },
    Pairs {
        pairs: Rc<[(usize, usize, BigInt)]>,
        at: usize,
        region: View<'z>,
        meet: View<'z>,
        /// The next of the pair's three fractional orders to try.
        next: usize,
    },
    Diagonals {
        index: usize,
        region: View<'z>,
        meet: View<'z>,
        /// The next of the diagonal's two truths to try.
        next: usize,
    },
}

impl RegionWalk<'_> {
    /// The refined regions `zone` meets, in the order the classes, orders
    /// and truths are tried. Each level is a frame on an explicit heap stack,
    /// so the walk's native stack use does not grow with the clock, pair or
    /// diagonal count.
    #[implements("FR-249-AC-8")]
    fn regions(&self, zone: &Dbm) -> Done<Vec<Dbm>> {
        let mut out = Vec::new();
        if zone.is_empty() {
            return Ok(out);
        }
        let mut places = Vec::new();
        let root = Node::Clock {
            clock: 1,
            region: View::Shared(Rc::new(Dbm::universe(self.dim))),
            meet: View::Zone(zone),
        };
        let mut stack: Vec<Level<'_>> = self.enter(root, &places, &mut out)?.into_iter().collect();
        while let Some(level) = stack.last_mut() {
            match self.resume(level, &mut places)? {
                Some(child) => stack.extend(self.enter(child, &places, &mut out)?),
                None => {
                    stack.pop();
                }
            }
        }
        Ok(out)
    }

    /// Narrows a region and its part of the zone by `cuts`; `None` when the
    /// part is empty. One unit of work per call.
    #[implements("FR-239-AC-9", "FR-249-AC-8")]
    fn narrow<'r, 'm>(
        &self,
        region: &'r Dbm,
        meet: &'m Dbm,
        cuts: &[Cut],
    ) -> Done<Option<RegionViews<'r, 'm>>> {
        self.budget
            .charge(Setting::ZoneCheckMaxCheckWork, 1)
            .map_err(|stop| Failure::Stop(SymbolicStop::Budget(stop)))?;
        narrowed_views(region, meet, cuts).map_err(Failure::from)
    }

    /// Enter `node`: the open level it starts, or `None` when it is a leaf,
    /// whose region is pushed onto `out`. A clock past the last starts the
    /// fractional orders of the open clocks in `places`, and the orders past
    /// the last pair start the diagonals.
    #[implements("FR-249-AC-8")]
    fn enter<'z>(
        &self,
        mut node: Node<'z>,
        places: &[Place],
        out: &mut Vec<Dbm>,
    ) -> Done<Option<Level<'z>>> {
        loop {
            node = match node {
                Node::Clock {
                    clock,
                    region,
                    meet,
                } if clock == self.dim => {
                    let open: Vec<(usize, &BigInt)> = places
                        .iter()
                        .enumerate()
                        .filter_map(|(k, place)| match place {
                            Place::Open(base) => Some((k + 1, base)),
                            _ => None,
                        })
                        .collect();
                    let mut pairs = Vec::new();
                    for (position, &(a, base_a)) in open.iter().enumerate() {
                        for &(b, base_b) in &open[position + 1..] {
                            pairs.push((a, b, base_a - base_b));
                        }
                    }
                    Node::Pairs {
                        pairs: pairs.into(),
                        at: 0,
                        region,
                        meet,
                    }
                }
                Node::Clock {
                    clock,
                    region,
                    meet,
                } => {
                    let ceiling = self.ceilings[clock - 1].clone();
                    let lowest = match meet.bound(0, clock)? {
                        Bound::Finite { value, .. } if -value > BigInt::zero() => -value,
                        _ => BigInt::zero(),
                    };
                    let highest = match meet.bound(clock, 0)? {
                        Bound::Finite { value, .. } => Some(value.clone()),
                        Bound::Infinite => None,
                    };
                    let k = if lowest < ceiling {
                        lowest
                    } else {
                        ceiling.clone()
                    };
                    return Ok(Some(Level::Clock {
                        clock,
                        region,
                        meet,
                        ceiling,
                        highest,
                        k,
                        next: ClockCut::Whole,
                        placed: false,
                    }));
                }
                Node::Pairs {
                    pairs,
                    at,
                    region,
                    meet,
                } if at == pairs.len() => Node::Diagonals {
                    index: 0,
                    region,
                    meet,
                },
                Node::Pairs {
                    pairs,
                    at,
                    region,
                    meet,
                } => {
                    return Ok(Some(Level::Pairs {
                        pairs,
                        at,
                        region,
                        meet,
                        next: 0,
                    }))
                }
                Node::Diagonals { index, region, .. } if index == self.diagonals.len() => {
                    out.push(region.into_owned());
                    return Ok(None);
                }
                Node::Diagonals {
                    index,
                    region,
                    meet,
                } => {
                    return Ok(Some(Level::Diagonals {
                        index,
                        region,
                        meet,
                        next: 0,
                    }))
                }
            };
        }
    }

    /// Resume `level` after its last child finished: the next child to
    /// enter, or `None` when the level is done. Each narrowing is charged
    /// here, after the previous child's whole subtree, as the recursive
    /// walk charged it.
    #[implements("FR-249-AC-8")]
    fn resume<'z>(&self, level: &mut Level<'z>, places: &mut Vec<Place>) -> Done<Option<Node<'z>>> {
        match level {
            Level::Clock {
                clock,
                region,
                meet,
                ceiling,
                highest,
                k,
                next,
                placed,
            } => {
                if *placed {
                    places.pop();
                    *placed = false;
                }
                let clock = *clock;
                loop {
                    let (cuts, place): (Vec<Cut>, Place) = match *next {
                        ClockCut::Whole => {
                            *next = ClockCut::Above;
                            (
                                vec![(clock, 0, k.clone(), false), (0, clock, -k.clone(), false)],
                                Place::Whole,
                            )
                        }
                        ClockCut::Above if *k >= *ceiling => {
                            *next = ClockCut::Done;
                            (vec![(0, clock, -ceiling.clone(), true)], Place::Saturated)
                        }
                        ClockCut::Above => {
                            *next = ClockCut::Open;
                            continue;
                        }
                        ClockCut::Open => {
                            *next = ClockCut::Next;
                            let upper = &*k + BigInt::one();
                            (
                                vec![(0, clock, -k.clone(), true), (clock, 0, upper, true)],
                                Place::Open(k.clone()),
                            )
                        }
                        ClockCut::Next => {
                            if highest.as_ref().is_some_and(|top| *k >= *top) {
                                *next = ClockCut::Done;
                            } else {
                                *k += BigInt::one();
                                *next = ClockCut::Whole;
                            }
                            continue;
                        }
                        ClockCut::Done => return Ok(None),
                    };
                    if let Some((r, m)) = self.narrow(region, meet, &cuts)? {
                        let child = Node::Clock {
                            clock: clock + 1,
                            region: region.narrowed(r),
                            meet: meet.narrowed(m),
                        };
                        places.push(place);
                        *placed = true;
                        return Ok(Some(child));
                    }
                }
            }
            Level::Pairs {
                pairs,
                at,
                region,
                meet,
                next,
            } => {
                let (a, b, gap) = &pairs[*at];
                while *next < 3 {
                    let minus = -gap.clone();
                    let cuts: Vec<Cut> = match *next {
                        0 => vec![(*a, *b, gap.clone(), true)],
                        1 => vec![(*a, *b, gap.clone(), false), (*b, *a, minus, false)],
                        _ => vec![(*b, *a, minus, true)],
                    };
                    *next += 1;
                    if let Some((r, m)) = self.narrow(region, meet, &cuts)? {
                        return Ok(Some(Node::Pairs {
                            pairs: Rc::clone(pairs),
                            at: *at + 1,
                            region: region.narrowed(r),
                            meet: meet.narrowed(m),
                        }));
                    }
                }
                Ok(None)
            }
            Level::Diagonals {
                index,
                region,
                meet,
                next,
            } => {
                let diagonal = &self.diagonals[*index];
                while *next < 2 {
                    let cuts: Vec<Cut> = if *next == 0 {
                        vec![(
                            diagonal.left,
                            diagonal.right,
                            diagonal.value.clone(),
                            diagonal.strict,
                        )]
                    } else {
                        vec![(
                            diagonal.right,
                            diagonal.left,
                            -diagonal.value.clone(),
                            !diagonal.strict,
                        )]
                    };
                    *next += 1;
                    if let Some((r, m)) = self.narrow(region, meet, &cuts)? {
                        return Ok(Some(Node::Diagonals {
                            index: *index + 1,
                            region: region.narrowed(r),
                            meet: meet.narrowed(m),
                        }));
                    }
                }
                Ok(None)
            }
        }
    }
}

impl<'t, 's, 'a, 'c> Explorer<'t, 's, 'a, 'c> {
    fn run(
        automaton: &'t TaskAutomaton<'t, 's, 'a>,
        scale: &'c BigInt,
        budget: &'c Budget,
        same_identity: fn(&TaskTransitionTemplate, &TaskTransitionTemplate) -> bool,
        policy: SearchPolicy,
        storage: &'c mut VertexStorage,
        cancel: Option<&'c filament_exact::Cancel>,
    ) -> Done<SymbolicGraph> {
        let mut ceilings = Vec::new();
        for clock in automaton.clocks() {
            ceilings.push(scaled(&clock.ceiling, scale).map_err(Failure::Rescale)?);
        }
        let mut diagonals = Vec::new();
        for diagonal in automaton.diagonals() {
            diagonals.push(Diagonal {
                left: diagonal.left,
                right: diagonal.right,
                value: scaled(&diagonal.constant, scale).map_err(Failure::Rescale)?,
                // The automaton states `left - right > c` (or `>=`); the
                // region keeps the truth of its complement `left - right <= c`.
                strict: !diagonal.strict,
            });
        }
        let mut explorer = Explorer {
            automaton,
            scale,
            budget,
            policy,
            storage,
            cancel,
            same_identity,
            dim: automaton.clocks().len() + 1,
            ceilings: ceilings.clone(),
            diagonals,
            data: BTreeMap::new(),
            locations: Vec::new(),
            index: BTreeMap::new(),
            identities: BTreeMap::new(),
            discrete: BTreeSet::new(),
            time: BTreeSet::new(),
            graph: SymbolicGraph {
                scale: scale.clone(),
                vertices: Vec::new(),
                identities: Vec::new(),
                effects: Vec::new(),
                discrete: Vec::new(),
                time: Vec::new(),
                initials: Vec::new(),
                subtractions: Vec::new(),
                ceilings,
                work: 0,
            },
        };
        let mut queue = explorer.initial()?;
        while let Some(at) = queue.pop_front() {
            explorer.expand(at, &mut queue)?;
        }
        let mut graph = explorer.graph;
        graph.discrete.sort_unstable();
        graph.discrete.dedup();
        graph.time.sort_unstable();
        graph.time.dedup();
        graph.work = budget.held_consumed(fsl_foundation::held_setting!(
            Setting::ZoneCheckMaxCheckWork
        ));
        Ok(graph)
    }

    /// One unit per elementary step.
    fn spend(&self) -> Done<()> {
        self.charge(Setting::ZoneCheckMaxCheckWork, 1)
    }

    fn charge(&self, setting: Setting, amount: u64) -> Done<()> {
        self.budget
            .charge(setting, amount)
            .map_err(|stop| Failure::Stop(SymbolicStop::Budget(stop)))
    }

    fn sc(&self, value: &Rational) -> Done<BigInt> {
        scaled(value, self.scale).map_err(Failure::Rescale)
    }

    fn constrain(&self, zone: &mut Dbm, atoms: &[ClockAtom]) -> Done<()> {
        for atom in atoms {
            let value = self.sc(&atom.bound)?;
            zone.constrain(
                atom.left,
                atom.right,
                if atom.strict {
                    Bound::lt(value)
                } else {
                    Bound::le(value)
                },
            )?;
        }
        Ok(())
    }

    /// The refined regions the zone meets: each clock's class up to its
    /// ceiling, the order of the fractional parts of the open clocks, then
    /// the truth of every declared diagonal.
    #[implements("FR-249-AC-8")]
    fn regions(&self, zone: &Dbm) -> Done<Vec<Dbm>> {
        RegionWalk {
            budget: self.budget,
            dim: self.dim,
            ceilings: &self.ceilings,
            diagonals: &self.diagonals,
        }
        .regions(zone)
    }

    /// The data of the discrete location `location`, one automaton state of
    /// the product, charged once before it is stored.
    #[implements("FR-239-AC-8")]
    fn location(&mut self, location: &TaskLocation) -> Done<(StateKey, std::rc::Rc<LocationData>)> {
        let key = product_key(location).ok_or(Failure::Stop(SymbolicStop::Fault("key")))?;
        if let Some(found) = self.data.get(&key) {
            return Ok((key, std::rc::Rc::clone(found)));
        }
        if self.policy == SearchPolicy::Successor {
            self.charge(Setting::ZoneCheckMaxAutomatonStates, 1)?;
        }
        let info = self.automaton.location_info(location)?;
        let (edges, overflows) = if location.control().missed {
            (None, Vec::new())
        } else {
            let successors = self.automaton.successors(location)?;
            (Some(successors.edges), successors.overflows)
        };
        let count = edges.as_ref().map_or(0, Vec::len);
        if self.policy == SearchPolicy::V1 {
            self.charge(Setting::ZoneCheckMaxAutomatonStates, 1)?;
        }
        let data = std::rc::Rc::new(LocationData {
            info,
            edges,
            overflows,
            identities: vec![OnceCell::new(); count],
            recorded: vec![OnceCell::new(); count],
        });
        self.data.insert(key.clone(), std::rc::Rc::clone(&data));
        Ok((key, data))
    }

    /// The vertex of `zone` at `location`, stored once its state, zone bytes
    /// and retained bytes are charged.
    #[implements("FR-239-AC-8")]
    fn vertex(
        &mut self,
        location: &TaskLocation,
        key: &StateKey,
        zone: Dbm,
    ) -> Done<(usize, bool)> {
        let print = (key.clone(), fingerprint(&zone));
        if let Some(&found) = self.index.get(&print) {
            return Ok((found, false));
        }
        if location.control().missed {
            return Err(Failure::Stop(SymbolicStop::Missed));
        }
        if self.policy == SearchPolicy::Successor {
            if let Some(cause) = self
                .cancel
                .and_then(|cancel| cancel.poll().then(|| cancel.cause()).flatten())
            {
                return Err(Failure::Stop(SymbolicStop::Budget(BudgetStop::Cancelled(
                    cause,
                ))));
            }
            self.storage
                .charge(
                    self.budget,
                    zone_bytes(&zone),
                    retained_bytes(location, key, &zone),
                )
                .map_err(|stop| Failure::Stop(SymbolicStop::Budget(stop)))?;
        } else {
            self.charge(Setting::ZoneCheckMaxSymbolicStates, 1)?;
            self.charge(Setting::ZoneCheckMaxZoneBytes, zone_bytes(&zone))?;
            self.charge(
                Setting::AnalysisRetainedBytes,
                retained_bytes(location, key, &zone),
            )?;
        }
        let id = self.graph.vertices.len();
        self.graph.vertices.push(SymbolicVertex {
            key: key.clone(),
            zone,
            missed: location.control().missed,
        });
        self.locations.push(location.clone());
        self.index.insert(print, id);
        Ok((id, true))
    }

    fn identity(&mut self, wanted: SymbolicIdentity) -> Done<usize> {
        let key = identity_key(&wanted).ok_or(Failure::Stop(SymbolicStop::Fault("identity")))?;
        let next = self.graph.identities.len();
        let found = *self.identities.entry(key).or_insert(next);
        if found == next {
            self.graph.identities.push(wanted);
        }
        Ok(found)
    }

    fn pin_dead(&self, zone: &mut Dbm, info: &LocationInfo) -> Done<()> {
        for (clock, live) in info.live[..self.dim].iter().enumerate().skip(1) {
            if !live {
                zone.reset(clock, &BigInt::zero())?;
            }
        }
        Ok(())
    }

    fn initial(&mut self) -> Done<VecDeque<usize>> {
        let mut queue = VecDeque::new();
        for (location, valuation) in self.automaton.initial()? {
            self.spend()?;
            let (key, data) = self.location(&location)?;
            let mut zone = Dbm::zero(self.dim);
            for (clock, entry) in valuation.iter().enumerate().skip(1) {
                let value = self.sc(entry)?;
                if !value.is_zero() {
                    zone.reset(clock, &value)?;
                }
            }
            self.constrain(&mut zone, &data.info.invariant)?;
            if zone.is_empty() {
                continue;
            }
            let mut vertices = Vec::new();
            for region in self.regions(&zone)? {
                let (id, new) = self.vertex(&location, &key, region)?;
                vertices.push(id);
                if new {
                    queue.push_back(id);
                }
            }
            self.graph.initials.push(SymbolicInitial {
                key,
                zone,
                vertices,
            });
        }
        Ok(queue)
    }

    fn expand(&mut self, at: usize, queue: &mut VecDeque<usize>) -> Done<()> {
        self.spend()?;
        let location = self.locations[at].clone();
        let zone = self.graph.vertices[at].zone.clone();
        let (key, data) = self.location(&location)?;
        let Some(edges) = &data.edges else {
            return Ok(());
        };
        self.delays(at, &location, &key, &zone, &data.info, queue)?;
        for ((edge, identity), recorded) in edges.iter().zip(&data.identities).zip(&data.recorded) {
            let identity = match identity.get() {
                Some(&found) => found,
                None => {
                    let found = self.identity(identity_of(edge))?;
                    *identity.get_or_init(|| found)
                }
            };
            for alternative in edge.guard.alternatives() {
                self.spend()?;
                let mut post = zone.clone();
                self.constrain(&mut post, alternative)?;
                for subtraction in &edge.subtractions {
                    if post.is_empty() {
                        break;
                    }
                    let amount = self.sc(&subtraction.amount)?;
                    let ceiling = self.sc(&subtraction.ceiling)?;
                    // The subtraction is proved only over `amount <= x <=
                    // ceiling`; a valuation outside it would lose its
                    // completion successor, so the pass stops instead.
                    let mut range = post.clone();
                    range.constrain(0, subtraction.clock, Bound::le(-amount.clone()))?;
                    range.constrain(subtraction.clock, 0, Bound::le(ceiling.clone()))?;
                    if !range.includes(&post)? {
                        return Err(Failure::Stop(SymbolicStop::Uncertified));
                    }
                    post.subtract_bounded(subtraction.clock, &amount, &ceiling)?;
                }
                if post.is_empty() {
                    continue;
                }
                self.rows(edge, recorded)?;
                let carries: Vec<(usize, usize)> =
                    edge.carries.iter().map(|c| (c.to, c.from)).collect();
                let mut resets = Vec::new();
                for reset in &edge.resets {
                    resets.push((reset.clock, self.sc(&reset.value)?));
                }
                let effect = self.effect(alternative, &carries, &resets)?;
                post.assign_clocks(&carries, &resets)?;
                let (target_key, target) = self.location(&edge.target)?;
                self.pin_dead(&mut post, &target.info)?;
                self.constrain(&mut post, &target.info.invariant)?;
                for region in self.regions(&post)? {
                    let (to, new) = self.vertex(&edge.target, &target_key, region)?;
                    if new {
                        queue.push_back(to);
                    }
                    self.retain_discrete(SymbolicEdge {
                        from: at,
                        identity,
                        to,
                        effect,
                    })?;
                }
            }
        }
        for overflow in &data.overflows {
            for alternative in overflow.guard.alternatives() {
                let mut post = zone.clone();
                self.constrain(&mut post, alternative)?;
                if !post.is_empty() {
                    return Err(Failure::Stop(SymbolicStop::Uncertified));
                }
            }
        }
        Ok(())
    }

    fn effect(
        &mut self,
        alternative: &[ClockAtom],
        carries: &[(usize, usize)],
        resets: &[(usize, BigInt)],
    ) -> Done<usize> {
        let mut lowers = Vec::new();
        for atom in alternative {
            // `x >= c` is `0 - x <= -c`.
            if atom.left == 0 && atom.right != 0 {
                lowers.push((atom.right, -self.sc(&atom.bound)?, atom.strict));
            }
        }
        let effect = SymbolicEffect {
            lowers,
            resets: resets.to_vec(),
            assigned: carries.iter().map(|(to, _)| *to).collect(),
        };
        if let Some(found) = self.graph.effects.iter().position(|own| own == &effect) {
            return Ok(found);
        }
        self.graph.effects.push(effect);
        Ok(self.graph.effects.len() - 1)
    }

    /// Records `edge`'s subtraction rows, once per `recorded`.
    fn rows(&mut self, edge: &TaskEdge, recorded: &OnceCell<()>) -> Done<()> {
        for subtraction in &edge.subtractions {
            self.spend()?;
            if recorded.get().is_some() {
                continue;
            }
            let row = SymbolicSubtraction {
                template: template_of(&subtraction.template),
                clock: self.automaton.clocks()[subtraction.clock - 1].name.clone(),
                constant: self.sc(&subtraction.amount)?,
            };
            let known = self.graph.subtractions.iter().any(|own| {
                own.clock == row.clock
                    && own.constant == row.constant
                    && (self.same_identity)(&own.template, &row.template)
            });
            if !known {
                self.graph.subtractions.push(row);
            }
        }
        recorded.get_or_init(|| ());
        Ok(())
    }

    /// The positive-delay edges of the region at `at`: no delay from the part
    /// of it where a scheduler action is enabled or the source blocks time.
    fn delays(
        &mut self,
        at: usize,
        location: &TaskLocation,
        key: &StateKey,
        zone: &Dbm,
        info: &LocationInfo,
        queue: &mut VecDeque<usize>,
    ) -> Done<()> {
        if info.time_stopped {
            return Ok(());
        }
        // The region minus every urgent alternative, as a list of convex
        // pieces: against an alternative `a1 & ... & an`, the pieces
        // `rest & !ai` and then `rest & ai`.
        let mut free = vec![zone.clone()];
        for alternative in info.urgent.alternatives() {
            let mut rest_pieces = Vec::new();
            for piece in &free {
                self.spend()?;
                let mut inside = piece.clone();
                for atom in alternative {
                    let value = self.sc(&atom.bound)?;
                    let mut outside = inside.clone();
                    // The complement of `x_l - x_r ≺ c` is
                    // `x_r - x_l ≺' -c`.
                    outside.constrain(
                        atom.right,
                        atom.left,
                        if atom.strict {
                            Bound::le(-value.clone())
                        } else {
                            Bound::lt(-value.clone())
                        },
                    )?;
                    if !outside.is_empty() {
                        rest_pieces.push(outside);
                    }
                    inside.constrain(
                        atom.left,
                        atom.right,
                        if atom.strict {
                            Bound::lt(value)
                        } else {
                            Bound::le(value)
                        },
                    )?;
                    if inside.is_empty() {
                        break;
                    }
                }
            }
            free = rest_pieces;
        }
        if free.is_empty() {
            return Ok(());
        }
        for piece in &free {
            let mut later = piece.clone();
            later.up();
            self.pin_dead(&mut later, info)?;
            self.constrain(&mut later, &info.invariant)?;
            for region in self.regions(&later)? {
                if &region == zone {
                    continue;
                }
                let (to, new) = self.vertex(location, key, region)?;
                if new {
                    queue.push_back(to);
                }
                self.retain_time(at, to)?;
            }
        }
        // A region whose every live clock is saturated lets time pass
        // without leaving it.
        let mut saturated = true;
        for clock in 1..self.dim {
            if !info.live[clock] {
                continue;
            }
            let mut within = zone.clone();
            within.constrain(clock, 0, Bound::le(self.ceilings[clock - 1].clone()))?;
            if !within.is_empty() {
                saturated = false;
                break;
            }
        }
        if saturated {
            self.retain_time(at, at)?;
        }
        Ok(())
    }

    #[implements("FR-239-AC-8")]
    fn retain_discrete(&mut self, edge: SymbolicEdge) -> Done<()> {
        let successor = self.policy == SearchPolicy::Successor;
        if successor && self.discrete.contains(&edge) {
            return Ok(());
        }
        self.charge(Setting::ZoneCheckMaxSymbolicTransitions, 1)?;
        if successor {
            self.discrete.insert(edge);
        }
        self.graph.discrete.push(edge);
        Ok(())
    }

    #[implements("FR-239-AC-8")]
    fn retain_time(&mut self, from: usize, to: usize) -> Done<()> {
        let successor = self.policy == SearchPolicy::Successor;
        let edge = (from, to);
        if successor && self.time.contains(&edge) {
            return Ok(());
        }
        self.charge(Setting::ZoneCheckMaxSymbolicTransitions, 1)?;
        if successor {
            self.time.insert(edge);
        }
        self.graph.time.push(edge);
        Ok(())
    }
}

fn template_of(template: &TaskTemplate) -> TaskTransitionTemplate {
    TaskTransitionTemplate {
        action: template.action,
        task_set: template.task_set.clone(),
        task: template.task.clone(),
        job_rank: template.job_rank,
        slot: template.slot,
        release: template.release.clone(),
        source_transition: template.source_transition.clone(),
        priority: template.priority,
    }
}

fn identity_of(edge: &TaskEdge) -> SymbolicIdentity {
    match &edge.kind {
        EdgeKind::Source {
            transition,
            activations,
        } => match activations.as_slice() {
            [one] => SymbolicIdentity::Template(template_of(one)),
            _ => SymbolicIdentity::Source(transition.clone()),
        },
        EdgeKind::Scheduler(template) => SymbolicIdentity::Template(template_of(template)),
    }
}

/// The index key of `identity`, or `None` when a transition has no wire
/// spelling.
fn identity_key(identity: &SymbolicIdentity) -> Option<IdentityKey> {
    let spelled = |transition: &filament_semantic_value::model_transition::ModelTransition| {
        fsl_replay_base::outcome::counterexample::task_source_transition_wire(transition)
            .ok()
            .map(|wire| wire.to_string())
    };
    Some(match identity {
        SymbolicIdentity::Source(transition) => IdentityKey::Source(spelled(transition)?),
        SymbolicIdentity::Template(template) => IdentityKey::Template {
            action: template.action as u8,
            task_set: template.task_set.clone(),
            task: template.task.clone(),
            job_rank: template.job_rank,
            slot: template.slot,
            priority: template.priority,
            release: spelled(&template.release)?,
            source: match &template.source_transition {
                Some(source) => Some(spelled(source)?),
                None => None,
            },
        },
    })
}

/// The complete source-plus-scheduler product key of a location. The queue
/// lists the ready jobs in `(task, rank)` order under every policy: the
/// policy order is carried by the region's diagonal truth, not the key.
#[implements("FSpec-FR-418-AC-13")]
fn product_key(location: &TaskLocation) -> Option<StateKey> {
    let control = location.control();
    let arrivals = control
        .arrival_started
        .iter()
        .map(|started| {
            if *started {
                TaskArrivalPhase::Arrived
            } else {
                TaskArrivalPhase::NotArrived
            }
        })
        .collect();
    let mut jobs = Vec::new();
    let mut queue = Vec::new();
    for (position, job) in control.jobs.iter().enumerate() {
        let rank = crate::task_admission::key::live_job_rank(&control.jobs, position)?;
        let phase = match job.phase {
            JobPhase::Pending => TaskJobPhase::Pending,
            JobPhase::Ready => TaskJobPhase::Ready,
            JobPhase::Running => TaskJobPhase::Running,
        };
        if phase == TaskJobPhase::Ready {
            queue.push((job.task_index, rank));
        }
        jobs.push(TaskLiveJob {
            task: job.task_index,
            rank,
            slot: job.slot,
            phase,
            started: job.started,
            allowance: AllowancePhase::Lo,
            release: job.release.clone(),
        });
    }
    queue.sort_unstable();
    TaskProductKey::new(
        location.source_key().clone(),
        TaskSchedulerControl {
            arrivals,
            jobs,
            queue,
            mode: control.mode,
            pending_budget_changes: Vec::new(),
            missed: control.missed,
        },
    )
    .ok()?
    .octets()
    .ok()
}

#[cfg(test)]
mod tests;
