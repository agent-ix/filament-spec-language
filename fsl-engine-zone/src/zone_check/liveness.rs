// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-240's liveness phase: ADR-018 EN-1's second phase on a symbolic
//! product, with time divergence as one more acceptance set (ADR-026 EZ-6).
//!
//! For each `over` instance in order, the zone graph is multiplied with the
//! clause's negation automaton, read over positions
//! ([`fsl_eval::automaton::position_automaton`]): untimed for a clause with
//! no timed interval, otherwise FR-242's timed automaton, whose clocks join
//! the zone after the clock places, each guard read and each reset taken at
//! the position. A vertex pairs a model state, an automaton state and a
//! zone with:
//!
//! - its **cell**: for each clock constraint of a fairness-constrained
//!   step's guard at the state, whether the clock is below, at or above the
//!   constant. Each constraint is then enabled at every valuation of the
//!   vertex or at none (EZ-6). A delay that crosses into the next cell is a
//!   silent edge, so every instant a behaviour passes through lies in a
//!   vertex it visits, and FR-126's filter reads enabledness over time
//!   (FR-232).
//! - **Divergence**: under a dense source, a clock `z` that a silent edge
//!   resets once it reaches a fixed positive bound, the non-Zeno construction of Herbreteau,
//!   Srivathsan and Walukiewicz: a cycle through such resets has unbounded
//!   total delay. Under a tick source, a cycle through a tick step.
//! - **Positions**: a cycle must take a step or idle, so a vertex entered by
//!   a position belongs to one more acceptance set.
//! - **The idle tail** (FR-231): at a quiescent state, or under a tick source
//!   a terminal one, the behaviour may stutter forever, its clocks growing
//!   past every constant; its vertices read the state's letter again.
//!
//! Zones are identified when each covers the other under the aM
//! abstraction, so the product is finite and its accepting cycles are those
//! of the timed product. FR-126's candidate rule and fairness filter run on
//! it; each passing component in canonical order is concretised to a timed
//! lasso (FR-241, [`super::lasso`]) until one is.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::num::NonZeroUsize;

use crate::numbers::{not_positive, Numbers};
use filament_checked::model::temporal::CaptureSite;
use filament_exact::Rational;
use filament_exact::Stop;
use filament_semantic_value::fairness::FairnessGranularity;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_kernel::instance_records::InstanceFold;
use fsl_eval::automaton::{Atom, AutomatonError, ClockedEdge, Letter, PositionAutomaton, StateId};
use fsl_eval::fairness::{analyze, Analysis, EdgeLabel, FairnessError, Graph, Identity, Vertex};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{states_non_zeno, GuardedStep, ModelSimState, PlaceConstraint};
use fsl_eval::simulation::Permutation;
use fsl_eval::temporal::{AtomReading, CaptureReading, UndefinedCause};
use fsl_eval_kernel::automaton::TimedClaimError;
use fsl_replay_base::certificate::zone_certificate::vocabulary::{FairnessMember, NonZeno};
use fsl_replay_base::instance_records::vocabulary::{
    Combined, InstanceRecordStep, InstanceVerdict,
};
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, Lasso, ModelStep, TemporalCounterexample, TimedPoint, UndefinedEvaluation,
    UndefinedLocus, UndefinedSite,
};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use std::cmp::Ordering;

use super::concretise::{concretise, Concrete, NotConcretised, Stage, Target};
use super::lasso::{solve_loop, LoopStage};
use super::search::{
    copy_constraint, scaled, Badness, Halt, Run, ZoneCheckLimit, ZoneStop, ZoneUndecided,
};
use super::{Bound, Dbm, ZoneCheckRefusal};
use fsl_engine_kernel::model_check::fair_walk::{fairness_constraints, FairModel};

/// Where a clock lies against one constant of its state's cells.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Sign {
    Below,
    At,
    Above,
}

/// One constant a cell compares a clock with: the zone clock and the scaled
/// constant.
pub(super) type CellAtom = (usize, BigInt);

/// The cells of a product's model states (EZ-6): the operations whose
/// enabledness the cells decide, and each state's cell atoms, computed
/// once.
pub(super) struct Cells {
    /// The operation texts the fairness constrains.
    constrained: BTreeSet<String>,
    /// The cell atoms of each model state, by its key.
    atoms: BTreeMap<Vec<u8>, Vec<CellAtom>>,
}

impl Cells {
    /// The cells that decide the enabledness of the operations
    /// `constrained`.
    pub(super) fn new(constrained: BTreeSet<String>) -> Self {
        Self {
            constrained,
            atoms: BTreeMap::new(),
        }
    }
}

/// The one way past an undefined reading: `q` stays and the claim is read no
/// further. The certificate lists such a vertex as the reserved automaton
/// state, so the checker, which enters every undefined reading, finds it.
fn past(q: StateId, locus: UndefinedLocus, cause: UndefinedCause) -> Vec<Taken> {
    vec![(None, q, Some(Box::new((locus, cause))))]
}

/// One vertex of the product.
#[derive(Clone, Debug)]
pub(super) struct LiveVertex {
    pub(super) state: ModelSimState,
    pub(super) q: StateId,
    /// The vertex's sign against each of its state's cell atoms.
    cell: Vec<Sign>,
    /// The zone, over the clock places and, under a dense source, `z`.
    pub(super) zone: Dbm,
    /// Entered by a position: a step, the initial position or a stutter.
    pub(super) positioned: bool,
    /// Entered by a divergence reset, or under a tick source by a tick.
    pub(super) divergent: bool,
    /// In the idle tail: the behaviour takes no further step.
    pub(super) tail: bool,
    /// The initial state's index, for an initial vertex.
    pub(super) initial: Option<usize>,
    /// The undefined reading the behaviour has passed, under a fairness or
    /// where no behaviour diverges from it:
    /// from there the claim is read no further, `q` stays and the vertex is
    /// in every automaton acceptance set, so a fair accepting cycle here is
    /// an admitted behaviour through that position, and none is none.
    pub(super) undefined: Option<Box<(UndefinedLocus, UndefinedCause)>>,
}

/// How an edge of the product is taken.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Via {
    /// A guarded step's convex part.
    Step { step: usize, part: usize },
    /// A delay into the next cell.
    Wait,
    /// The silent reset of the divergence clock `z`.
    Diverge,
    /// An idle-tail stutter position.
    Stutter,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct LiveEdge {
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) via: Via,
    /// A position's claim-automaton transition, by index into the
    /// product's `reads`.
    pub(super) read: Option<usize>,
}

/// Where an undefined position is read: an initial state, by its index,
/// or the edge from a vertex.
#[derive(Clone, Copy, Debug)]
enum Origin {
    Initial(usize),
    Edge(usize, Via),
}

/// One instance's product.
#[derive(Default)]
pub(super) struct Product {
    pub(super) vertices: Vec<LiveVertex>,
    pub(super) edges: Vec<LiveEdge>,
    /// The edges out of each vertex, by index into `edges`.
    pub(super) out: Vec<Vec<usize>>,
    /// The edge that discovered each vertex.
    parent: Vec<Option<usize>>,
    passed: BTreeMap<Vec<u8>, Vec<usize>>,
    /// The claim-automaton transitions positions took, each once.
    pub(super) reads: Vec<ClockedEdge>,
}

impl Product {
    /// The index of `read` in `reads`, added when new.
    fn read(&mut self, read: &ClockedEdge) -> usize {
        match self.reads.iter().position(|known| same_edge(known, read)) {
            Some(at) => at,
            None => {
                self.reads.push(read.clone());
                self.reads.len() - 1
            }
        }
    }
}

/// Whether two claim-automaton transitions are the same: the target, the
/// guard and the resets.
fn same_edge(left: &ClockedEdge, right: &ClockedEdge) -> bool {
    left.target == right.target
        && left.resets == right.resets
        && left.guard.len() == right.guard.len()
        && left
            .guard
            .iter()
            .zip(right.guard.iter())
            .all(|(a, b)| a.place() == b.place() && a.op() == b.op() && a.bound() == b.bound())
}

/// A position's letter, or the first condition undefined there.
#[derive(Clone, Debug)]
enum Reading {
    Defined(Letter),
    Undefined(UndefinedLocus, UndefinedCause),
}

/// How a position is taken: the claim automaton's transition, none past an
/// undefined reading, and the undefined reading the target has passed.
type Taken = (
    Option<ClockedEdge>,
    StateId,
    Option<Box<(UndefinedLocus, UndefinedCause)>>,
);

/// What expanding a vertex gives.
enum Expansion {
    /// The vertices it created, in canonical order.
    Created(Vec<usize>),
    /// The counterexample of an undefined position it reaches.
    Found(Box<TemporalCounterexample>),
}

/// What one instance's product found.
enum Found {
    Counterexample(Box<TemporalCounterexample>),
    /// A fair accepting cycle, none of which concretised.
    NotConcretised,
    /// No fair accepting cycle: why, by component.
    Nothing(Box<InstanceProof>),
}

/// FR-240's decision over every instance.
pub(super) enum Liveness {
    /// The first instance's counterexample.
    Violated(Box<TemporalCounterexample>),
    /// No instance has a fair accepting cycle: each instance's product and
    /// the fairness kernels' analysis of it, in instance order.
    ///
    /// The subject's product read by no claim, when the first instance's
    /// own holds no time-divergent behaviour for the certificate's
    /// `admitted` part to walk.
    Proved(Vec<InstanceProof>, Option<Product>, Option<NonZeno>),
}

/// One instance's product with no fair accepting cycle, as FR-244's
/// component part reads it.
pub(super) struct InstanceProof {
    pub(super) product: Product,
    /// The kernels' components of the product, each with its outcome.
    pub(super) analyses: Vec<Analysis>,
    /// Each kernel fairness constraint as the clause's member it is.
    pub(super) members: Vec<FairnessMember>,
    /// The automaton's acceptance sets: the kernels' sets after them are
    /// divergence, then position.
    pub(super) automaton_sets: usize,
    /// The aM bounds the product's vertices are identified under.
    pub(super) bounds: Vec<Option<BigInt>>,
}

/// The run's view of one instance's product.
struct Live<'p> {
    instance: &'p ModelInstance,
    automaton: &'p mut PositionAutomaton,
    /// Whether the product reads no claim: one automaton state that reads
    /// every letter and accepts every run, for FR-240's vacuity test.
    universal: bool,
    start: StateId,
    capture: CaptureSite,
    /// The cells of the operations the clause's fairness constrains.
    cells: Cells,
    readings: BTreeMap<(Vec<u8>, bool), Reading>,
    /// The zone dimension: the reference clock, the clock places, the
    /// automaton's clocks and, under a dense source, `z`.
    dim: usize,
    lower: Vec<Option<BigInt>>,
    upper: Vec<Option<BigInt>>,
    product: Product,
}

impl Live<'_> {
    /// The atom of a guarded activation's condition.
    fn when(&self) -> Option<Atom> {
        if self.universal {
            None
        } else {
            self.automaton.when()
        }
    }

    /// The `holds` atoms the letter reads.
    fn atoms(&self) -> Vec<filament_checked::model::temporal::FormulaNodeId> {
        if self.universal {
            Vec::new()
        } else {
            self.automaton.atoms().to_vec()
        }
    }

    /// The number of the automaton's acceptance sets.
    fn acceptance_sets(&self) -> usize {
        if self.universal {
            0
        } else {
            self.automaton.acceptance_set_count()
        }
    }
}

/// The view of the subject read by no claim, over `instance`'s cells, for
/// FR-240's vacuity test and FR-244's `admitted` walk.
fn subject_view<'p>(
    instance: &'p ModelInstance,
    automaton: &'p mut PositionAutomaton,
    start: StateId,
    constrained: &BTreeSet<String>,
    dim: usize,
    bounds: &[Option<BigInt>],
) -> Live<'p> {
    Live {
        instance,
        automaton,
        universal: true,
        start,
        capture: CaptureSite::Never,
        cells: Cells::new(constrained.clone()),
        readings: BTreeMap::new(),
        dim,
        lower: bounds.to_vec(),
        upper: bounds.to_vec(),
        product: Product::default(),
    }
}

impl Run<'_, '_, '_, '_> {
    /// FR-240 over every instance of the claim, in order: the first
    /// instance's counterexample, `None` when no fair accepting cycle
    /// exists.
    ///
    /// # Errors
    ///
    /// [`ZoneUndecided::LassoNotConcretized`] when a fair accepting cycle
    /// exists and none concretises.
    pub(super) fn liveness(&mut self, build_certificate: bool) -> Result<Liveness, Halt> {
        let mut automaton = self
            .live
            .take()
            .ok_or(ZoneCheckRefusal::Fault("liveness-automaton"))?;
        let found = self.each_instance(&mut automaton, build_certificate);
        self.live = Some(automaton);
        found
    }

    #[implements("FSpec-FR-161-AC-15")]
    #[implements("FR-1034-AC-3")]
    fn each_instance(
        &mut self,
        automaton: &mut PositionAutomaton,
        build_certificate: bool,
    ) -> Result<Liveness, Halt> {
        let claim = self
            .claim()
            .ok_or(ZoneCheckRefusal::Fault("liveness-claim"))?;
        let instances = claim.instances.clone();
        let capture = claim.clause.capture_site();
        let reports_non_zeno = states_non_zeno(claim.clause);
        let mut constrained = BTreeSet::new();
        for constraint in claim.clause.fairness() {
            let operation = constraint.operation();
            let text = self
                .timed
                .system()
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or(ZoneCheckRefusal::Fault("fairness-operation"))?;
            constrained.insert(text.to_owned());
        }
        let dense = self.timed.tick_period().is_none();
        let dim = self.timed.places().len() + 1 + automaton.clock_count() + usize::from(dense);
        // The aM abstraction: one constant per clock, the greatest it is
        // compared with, which bounds every cell atom too; an automaton
        // clock is compared with its interval's ends, and `z` with its reset bound.
        let mut most: Vec<Option<BigInt>> = self
            .lower
            .iter()
            .zip(&self.upper)
            .map(|(lower, upper)| lower.clone().max(upper.clone()))
            .collect();
        let constants = self.automaton(automaton.constants(self.bounds, &self.builder))?;
        for constant in &constants {
            most.push(Some(self.scaled(constant)?));
        }
        if dense {
            // Every fixed positive reset bound detects time divergence.
            // Use the open interval's scale of time to avoid enumerating
            // one reset per model unit while its clock is below the guard.
            let quantum =
                match self.automaton(automaton.open_upper_maximum(self.bounds, &self.builder))? {
                    Some(bound) => self.scaled(bound)?.max(self.scale.clone()),
                    None => self.scale.clone(),
                };
            most.push(Some(quantum));
        }
        let start = self.automaton(automaton.initial(self.bounds, &self.builder))?;
        // FR-240 "Vacuity" under fairness: a subject with no fair behaviour
        // is classified before any claim product, so no position of it,
        // an undefined one included, refutes (FSpec FR-161 "Vacuity").
        let mut subject = None;
        if let (false, Some(instance)) = (constrained.is_empty(), instances.first()) {
            let mut live = subject_view(instance, &mut *automaton, start, &constrained, dim, &most);
            if !self.admits_fair(&mut live)? {
                return Err(self.undecided(ZoneUndecided::NoAdmittedBehaviour));
            }
            subject = Some(std::mem::take(&mut live.product));
        }
        // FR-621: one verdict for each instance in canonical order, settled
        // by the shared fold.
        let count = NonZeroUsize::new(instances.len())
            .ok_or(Halt::Refusal(ZoneCheckRefusal::Fault("liveness-instances")))?;
        let mut fold = InstanceFold::new(count);
        for instance in &instances {
            let mut live = Live {
                instance,
                automaton: &mut *automaton,
                universal: false,
                start,
                capture,
                cells: Cells::new(constrained.clone()),
                readings: BTreeMap::new(),
                dim,
                lower: most.clone(),
                upper: most.clone(),
                product: Product::default(),
            };
            let verdict = match self.decide(&mut live)? {
                found @ Found::Counterexample(_) => InstanceVerdict::Refuted(found),
                found @ Found::NotConcretised => InstanceVerdict::NotProved(found),
                found @ Found::Nothing(_) => InstanceVerdict::Proved(found),
            };
            if fold.push(verdict) == InstanceRecordStep::Stop {
                break;
            }
        }
        let proofs: Vec<InstanceProof> = match fold.finish() {
            Ok(Combined::Refuted {
                outcome: Found::Counterexample(counterexample),
                ..
            }) => return Ok(Liveness::Violated(counterexample)),
            Ok(Combined::NotProved { .. }) => {
                return Err(self.undecided(ZoneUndecided::LassoNotConcretized));
            }
            Ok(Combined::Proved { proofs }) => proofs
                .into_iter()
                .filter_map(|found| match found {
                    Found::Nothing(proof) => Some(*proof),
                    Found::Counterexample(_) | Found::NotConcretised => None,
                })
                .collect(),
            _ => return Err(Halt::Refusal(ZoneCheckRefusal::Fault("liveness-fold"))),
        };
        // The certificate's `admitted` part walks the first instance's
        // product, which holds only the runs the claim's negation keeps: a
        // claim every run satisfies leaves none that diverges in time. The
        // subject's own product then stands in, read by no claim.
        let identity = |product: &Product| (0..product.edges.len()).collect::<Vec<_>>();
        let needed = build_certificate && match proofs.first() {
            Some(first) => self
                .admitted_in(&first.product, &identity(&first.product))?
                .is_none(),
            None => false,
        };
        // With no constraint, FR-239's test before the search found a
        // time-divergent behaviour, which is fair.
        let admission = match (needed, subject, instances.first()) {
            (false, ..) | (true, None, None) => None,
            (true, Some(product), _) => Some(product),
            (true, None, Some(instance)) => {
                let mut live =
                    subject_view(instance, &mut *automaton, start, &constrained, dim, &most);
                self.build(&mut live)?;
                Some(std::mem::take(&mut live.product))
            }
        };
        let non_zeno = super::live_certificate::non_zeno(&proofs, reports_non_zeno);
        Ok(Liveness::Proved(proofs, admission, non_zeno))
    }

    /// Whether the subject, read by `live`'s universal automaton, reaches a
    /// quiescent state (an idle tail) or a fair time-divergent cycle.
    ///
    /// A reached quiescent state admits the subject even when its idle
    /// tail is unfair: FR-240 "Vacuity" bars a proof only when the initial
    /// state "reaches no fair time-divergent cycle and no quiescent state"
    /// (spec gap STD-493, comment fd83efcd, item 3).
    fn admits_fair(&mut self, live: &mut Live<'_>) -> Result<bool, Halt> {
        self.build(live)?;
        if live.product.vertices.iter().any(|vertex| vertex.tail) {
            return Ok(true);
        }
        let (model, vertices, _) = self.fair_model(live)?;
        let analyses = analyze(&model.graph, &vertices, &model.constraints, self.cancel)
            .map_err(|error| self.fairness(error))?;
        Ok(Analysis::first_fair_in(&analyses).is_some())
    }

    /// An automaton result, a state limit stopping the run.
    fn automaton<T>(&self, result: Result<T, TimedClaimError>) -> Result<T, Halt> {
        result.map_err(|error| match error {
            TimedClaimError::Automaton(AutomatonError::StateLimit { limit }) => self.stop(
                ZoneStop::LimitReached(ZoneCheckLimit::MaxAutomatonStates(limit)),
            ),
            TimedClaimError::Automaton(AutomatonError::Cancelled(_)) => {
                self.stop(ZoneStop::Cancelled)
            }
            TimedClaimError::Stopped(Stop::Cancelled { .. }) => self.stop(ZoneStop::Cancelled),
            other => super::search::timed_claim(other).into(),
        })
    }

    /// One instance: build its product, report the first undefined
    /// position with a time-divergent continuation, then the first fair
    /// accepting cycle that concretises.
    fn decide(&mut self, live: &mut Live<'_>) -> Result<Found, Halt> {
        if let Some(found) = self.build(live)? {
            return Ok(Found::Counterexample(Box::new(found)));
        }
        let (model, vertices, members) = self.fair_model(live)?;
        let analyses = analyze(&model.graph, &vertices, &model.constraints, self.cancel)
            .map_err(|error| self.fairness(error))?;
        let mut passing = false;
        // A component past an undefined reading comes first: that reading
        // ranks ahead of a violating cycle.
        let past_undefined = |vertex: &Vertex| {
            live.product
                .vertices
                .get(vertex.index())
                .is_some_and(|vertex| vertex.undefined.is_some())
        };
        let mut fair: Vec<_> = Analysis::fair_in(&analyses).collect();
        fair.sort_by_key(|component| !component.vertices().first().is_some_and(&past_undefined));
        for component in fair {
            self.poll()?;
            passing = true;
            let Some(&entry) = component.vertices().first() else {
                return Err(ZoneCheckRefusal::Fault("empty-component").into());
            };
            let members: BTreeSet<Vertex> = component.vertices().iter().copied().collect();
            let walk = model
                .greedy_loop(&members, component.removed(), entry)
                .map_err(|_| ZoneCheckRefusal::Fault("component-loop"))?;
            let mut cycle = Vec::with_capacity(walk.len());
            for (from, edge) in &walk {
                let position = model
                    .graph
                    .edges_from(*from)
                    .iter()
                    .position(|held| held == edge)
                    .ok_or(ZoneCheckRefusal::Fault("walk-edge"))?;
                let index = live
                    .product
                    .out
                    .get(from.index())
                    .and_then(|out| out.get(position))
                    .copied()
                    .ok_or(ZoneCheckRefusal::Fault("walk-edge"))?;
                cycle.push(index);
            }
            if let Some(found) = self.lasso(live, entry.index(), &cycle)? {
                let found = if live.product.vertices[entry.index()].undefined.is_some() {
                    self.undefined_prefix(live, entry.index(), found)?
                } else {
                    found
                };
                return Ok(Found::Counterexample(Box::new(found)));
            }
        }
        Ok(if passing {
            Found::NotConcretised
        } else {
            Found::Nothing(Box::new(InstanceProof {
                product: std::mem::take(&mut live.product),
                analyses,
                members,
                automaton_sets: live.acceptance_sets(),
                bounds: live.lower.clone(),
            }))
        })
    }

    /// The undefined-evaluation counterexample of `lasso`, a concrete fair
    /// behaviour through the fair component entered at `entry`, past an
    /// undefined reading: its prefix up to that position, which the rest of
    /// the lasso shows is admitted.
    #[implements("FSpec-FR-161-AC-16")]
    #[implements("FR-230-AC-78")]
    fn undefined_prefix(
        &mut self,
        live: &Live<'_>,
        entry: usize,
        mut lasso: TemporalCounterexample,
    ) -> Result<TemporalCounterexample, Halt> {
        let path = self.path_to(live, entry);
        let passed = |index: usize| live.product.vertices[index].undefined.is_some();
        // The stem's edges up to the first one into the undefined position;
        // none when an initial position is the undefined one.
        let root = path
            .first()
            .map_or(entry, |&edge| live.product.edges[edge].from);
        let reaching = if passed(root) {
            0
        } else {
            path.iter()
                .position(|&edge| passed(live.product.edges[edge].to))
                .ok_or(ZoneCheckRefusal::Fault("undefined-entry"))?
                + 1
        };
        let at = path[..reaching]
            .last()
            .map_or(root, |&edge| live.product.edges[edge].to);
        let vertex = &live.product.vertices[at];
        let (locus, cause) = vertex
            .undefined
            .as_deref()
            .cloned()
            .ok_or(ZoneCheckRefusal::Fault("undefined-entry"))?;
        let mut clocks = self
            .visit_starts(|_, index, state| {
                Ok((index == lasso.initial_state).then(|| state.clocks().clone()))
            })?
            .ok_or(ZoneCheckRefusal::Fault("initial-state"))?;
        let builder = self.builder.clone();
        let num = Numbers::under(self.bounds, &builder);
        let mut stamp = self.kernel(num.zero())?;
        let mut prefix = Vec::new();
        let mut taken_steps = std::mem::take(&mut lasso.prefix).into_iter();
        for &edge in &path[..reaching] {
            let edge = live.product.edges[edge];
            let Via::Step { step, .. } = edge.via else {
                continue;
            };
            let taken = taken_steps
                .next()
                .ok_or(ZoneCheckRefusal::Fault("undefined-prefix"))?;
            if let Some(delay) = &taken.delay {
                stamp = self.kernel(num.add(&stamp, delay))?;
                clocks = self.kernel(clocks.delayed(delay, self.bounds, &self.builder))?;
            }
            let steps = self.steps_for(&live.product.vertices[edge.from].state)?;
            clocks = self.kernel(
                steps
                    .get(step)
                    .ok_or(ZoneCheckRefusal::Fault("edge-step"))?
                    .reset(&clocks, self.bounds, &self.builder),
            )?;
            prefix.push(taken);
        }
        let (state_key, _) = self
            .timed
            .system()
            .state_key(
                &vertex.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &self.ctx(),
            )
            .map_err(|_| ZoneCheckRefusal::Fault("state-key"))?;
        let mut present: Vec<Rational> = Vec::new();
        for (place, value) in self.timed.places().iter().zip(clocks.values()) {
            let live = self.timed.live(place, &vertex.state, &self.ctx())?;
            if live {
                present.push(self.kernel(num.copy(value))?);
            }
        }
        Ok(TemporalCounterexample {
            kind: CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                site: UndefinedSite {
                    position: u64::try_from(prefix.len()).unwrap_or(u64::MAX),
                    state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(state_key),
                    locus,
                    transition: None,
                    time: Some(Box::new(TimedPoint {
                        stamp,
                        clocks: present,
                    })),
                },
                cause,
            }),
            prefix,
            lasso: None,
            ..lasso
        })
    }

    fn fairness(&self, error: FairnessError) -> Halt {
        match error {
            FairnessError::Cancelled => self.stop(ZoneStop::Cancelled),
            _ => ZoneCheckRefusal::Fault("fairness-graph").into(),
        }
    }

    /// The product as the fairness kernels read it, its vertices, and each
    /// kernel constraint as the clause's fairness member it is.
    #[allow(
        clippy::type_complexity,
        reason = "the model, its vertices and members"
    )]
    fn fair_model(
        &mut self,
        live: &Live<'_>,
    ) -> Result<(FairModel, BTreeSet<Vertex>, Vec<FairnessMember>), Halt> {
        let mut transitions: Vec<ModelTransition> = Vec::new();
        let mut number = |transition: &ModelTransition| -> Identity {
            let index = match transitions.iter().position(|held| held == transition) {
                Some(index) => index,
                None => {
                    transitions.push(transition.clone());
                    transitions.len() - 1
                }
            };
            Identity::new(u64::try_from(index).unwrap_or(u64::MAX))
        };
        let mut graph = Graph::new();
        let mut handles = Vec::with_capacity(live.product.vertices.len());
        let mut labels = Vec::with_capacity(live.product.edges.len());
        for vertex in &live.product.vertices {
            let steps = self.steps_for(&vertex.state)?;
            let mut enabled = Vec::new();
            for step in &steps {
                if self.enabled_at(&vertex.zone, step)? {
                    enabled.push(number(step.transition()));
                }
            }
            handles.push(graph.add_vertex(enabled));
        }
        let vertex = |index: usize| -> Result<Vertex, Halt> {
            handles
                .get(index)
                .copied()
                .ok_or_else(|| ZoneCheckRefusal::Fault("fairness-vertex").into())
        };
        for edge in &live.product.edges {
            let label = match edge.via {
                Via::Step { step, .. } => {
                    let state = &live.product.vertices[edge.from].state;
                    let steps = self.steps_for(state)?;
                    let step = steps
                        .get(step)
                        .ok_or(ZoneCheckRefusal::Fault("edge-step"))?;
                    EdgeLabel::Transition(number(step.transition()))
                }
                Via::Wait | Via::Diverge | Via::Stutter => EdgeLabel::Stutter,
            };
            labels.push(label);
        }
        for (from, out) in live.product.out.iter().enumerate() {
            for &index in out {
                let edge = live.product.edges[index];
                graph
                    .add_edge(vertex(from)?, vertex(edge.to)?, labels[index])
                    .map_err(|_| ZoneCheckRefusal::Fault("fairness-edge"))?;
            }
        }
        // The automaton's acceptance sets, then divergence, then positions.
        let vertices = &live.product.vertices;
        let mut sets: Vec<Vec<Vertex>> = (0..live.acceptance_sets())
            .map(|set| {
                handles
                    .iter()
                    .zip(vertices)
                    .filter(|(_, at)| {
                        at.undefined.is_some() || live.automaton.is_accepting_in(set, at.q)
                    })
                    .map(|(handle, _)| *handle)
                    .collect()
            })
            .collect();
        sets.push(
            handles
                .iter()
                .zip(vertices)
                .filter(|(_, at)| at.divergent)
                .map(|(handle, _)| *handle)
                .collect(),
        );
        sets.push(
            handles
                .iter()
                .zip(vertices)
                .filter(|(_, at)| at.positioned)
                .map(|(handle, _)| *handle)
                .collect(),
        );
        for set in sets {
            graph
                .add_acceptance_set(set)
                .map_err(|_| ZoneCheckRefusal::Fault("acceptance-set"))?;
        }
        let all: BTreeSet<Vertex> = handles.iter().copied().collect();
        let claim = self
            .claim()
            .ok_or(ZoneCheckRefusal::Fault("liveness-claim"))?;
        let constraints = fairness_constraints(
            self.timed.system(),
            claim.clause.fairness(),
            &transitions,
            |transition| {
                transitions
                    .iter()
                    .position(|held| held == transition)
                    .map(|index| Identity::new(u64::try_from(index).unwrap_or(u64::MAX)))
                    .ok_or_else(|| {
                        fsl_replay_base::model_check::refusal::ModelCheckRefusal::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "zone-check",
                                "a-constrained-transition-is-numbered",
                            ),
                        )
                    })
            },
        )
        .map_err(|_| ZoneCheckRefusal::Fault("fairness-constraints"))?;
        // `fairness_constraints`' order: each clause constraint in turn, a
        // `whole` one once and an `each` one per numbered transition.
        let mut members = Vec::with_capacity(constraints.len());
        for (index, constraint) in claim.clause.fairness().iter().enumerate() {
            let operation = constraint.operation();
            let text = self
                .timed
                .system()
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or(ZoneCheckRefusal::Fault("fairness-operation"))?;
            match constraint.granularity() {
                FairnessGranularity::Whole => members.push(FairnessMember {
                    constraint: index,
                    transition: None,
                }),
                FairnessGranularity::Each => members.extend(
                    transitions
                        .iter()
                        .filter(|transition| transition.operation() == text)
                        .map(|transition| FairnessMember {
                            constraint: index,
                            transition: Some(transition.clone()),
                        }),
                ),
            }
        }
        if members.len() != constraints.len() {
            return Err(ZoneCheckRefusal::Fault("fairness-members").into());
        }
        Ok((FairModel { graph, constraints }, all, members))
    }

    /// Whether `step` is enabled at the instants of `vertex` (FR-232: a
    /// convex part of its guard holds and its target's time invariants
    /// would): at every one, for a fairness-constrained step, whose
    /// enabledness its cell decides.
    pub(super) fn enabled_at(&mut self, zone: &Dbm, step: &GuardedStep) -> Result<bool, Halt> {
        // An idle-tail vertex reads its zone too: a step the tail does not
        // take may still be enabled there.
        for part in self.enabling_parts(step)? {
            let mut at = zone.clone();
            self.constrain(&mut at, &part)?;
            if !at.is_empty() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `zone` read by the claim-automaton transition `read` at a position:
    /// held to its clock guard, then its clocks reset; `None` when empty.
    fn read_at(&self, zone: &Dbm, read: &ClockedEdge) -> Result<Option<Dbm>, Halt> {
        let base = self.timed.places().len();
        let num = self.num();
        let guard = self.kernel(
            read.guard
                .iter()
                .map(|constraint| copy_constraint(&num, base + constraint.place(), constraint))
                .collect::<Result<Vec<_>, Stop>>(),
        )?;
        let mut zone = zone.clone();
        self.constrain(&mut zone, &guard)?;
        if zone.is_empty() {
            return Ok(None);
        }
        for &clock in &read.resets {
            zone.reset(base + 1 + clock, &BigInt::from(0))?;
        }
        Ok(Some(zone))
    }

    /// How the position at `state` is taken from `q`, `passed` the undefined
    /// reading the behaviour is already past: the transitions, or, with no
    /// fairness declared, the undefined reading, which the caller settles at
    /// once and, if no behaviour diverges from it, enters with [`past`].
    /// Under a fairness an undefined reading is entered here
    /// ([`LiveVertex::undefined`]), since only the finished product says
    /// whether a fair behaviour passes through it.
    fn take(
        &mut self,
        live: &mut Live<'_>,
        q: StateId,
        passed: &Option<Box<(UndefinedLocus, UndefinedCause)>>,
        state: &ModelSimState,
        initial: bool,
    ) -> Result<Result<Vec<Taken>, (UndefinedLocus, UndefinedCause)>, Halt> {
        if passed.is_some() {
            return Ok(Ok(vec![(None, q, passed.clone())]));
        }
        Ok(match self.reading(live, state, initial)? {
            // A universal automaton reads every letter by one transition with
            // no guard and no reset, which is no transition to record.
            Reading::Defined(_) if live.universal => Ok(vec![(None, q, None)]),
            Reading::Defined(letter) => {
                let edges = self.automaton(live.automaton.successors(
                    q,
                    letter,
                    self.bounds,
                    &self.builder,
                ))?;
                Ok(edges
                    .iter()
                    .map(|read| (Some(read.clone()), read.target, None))
                    .collect())
            }
            Reading::Undefined(locus, cause) => {
                if live.universal || live.cells.constrained.is_empty() {
                    Err((locus, cause))
                } else {
                    Ok(past(q, locus, cause))
                }
            }
        })
    }

    /// Explore one instance's product breadth first: with no fairness, the
    /// counterexample of the first undefined position with a time-divergent
    /// continuation.
    #[implements("FR-230-AC-78")]
    #[implements("FR-239-AC-9")]
    fn build(&mut self, live: &mut Live<'_>) -> Result<Option<TemporalCounterexample>, Halt> {
        let mut queue = VecDeque::new();
        let mut deferred = None;
        let found = self.visit_starts(|run, index, initial| {
            // Keep the first witness, but finish nested initial admission
            // before returning it. No more product vertices are needed.
            if deferred.is_some() {
                return Ok(None);
            }
            let state = initial.discrete().clone();
            let zero = Dbm::zero(live.dim);
            let taken = match run.take(live, live.start, &None, &state, true)? {
                Ok(taken) => taken,
                Err((locus, cause)) => {
                    let at = Origin::Initial(index);
                    if let Some(found) =
                        run.undefined(live, at, &state, &zero, locus.clone(), cause.clone())?
                    {
                        if run.timed.has_nested_banks() {
                            deferred = Some(found);
                            return Ok(None);
                        }
                        return Ok(Some(found));
                    }
                    past(live.start, locus, cause)
                }
            };
            for (read, q, undefined) in taken {
                let read_zone = match &read {
                    Some(read) => run.read_at(&zero, read)?,
                    None => Some(zero.clone()),
                };
                let Some(read_zone) = read_zone else {
                    continue;
                };
                for (cell, piece) in run.split(&mut live.cells, &state, &[], &read_zone)? {
                    let Some(zone) = run.close(&mut live.cells, &state, &[], piece, &cell)? else {
                        continue;
                    };
                    let vertex = LiveVertex {
                        state: state.clone(),
                        q,
                        cell: cell.clone(),
                        zone,
                        positioned: true,
                        divergent: false,
                        tail: false,
                        initial: Some(index),
                        undefined: undefined.clone(),
                    };
                    if let Some(new) = run.add_vertex(live, vertex, None, None)? {
                        queue.push_back(new);
                    }
                }
            }
            Ok(None)
        })?;
        if let Some(found) = found.or(deferred) {
            return Ok(Some(found));
        }
        while let Some(at) = queue.pop_front() {
            self.live_work()?;
            match self.expand_vertex(live, at)? {
                Expansion::Created(created) => queue.extend(created),
                Expansion::Found(found) => return Ok(Some(*found)),
            }
        }
        // The idle tails come after every stepping vertex, so a cycle of
        // steps comes first in canonical order.
        for at in 0..live.product.vertices.len() {
            self.live_work()?;
            queue.extend(self.idle(live, at)?);
        }
        while let Some(at) = queue.pop_front() {
            self.live_work()?;
            if let Expansion::Created(created) = self.expand_vertex(live, at)? {
                queue.extend(created);
            }
        }
        Ok(None)
    }

    /// The idle-tail vertices a stepping vertex `at` enters: at a quiescent
    /// state, or under a tick source a terminal one, the behaviour may
    /// stutter forever.
    fn idle(&mut self, live: &mut Live<'_>, at: usize) -> Result<Vec<usize>, Halt> {
        let vertex = live.product.vertices[at].clone();
        let state = vertex.state.clone();
        let mut created = Vec::new();
        let idles = !vertex.tail
            && match self.timed.tick_period() {
                Some(_) => self.steps_for(&state)?.is_empty(),
                None => {
                    let timed = self.timed;
                    let read = timed.is_quiescent(&state, self.ctx_mut());
                    self.timed(read)? && self.elapses(&state)?
                }
            };
        if idles {
            created.extend(self.stutter(live, at)?);
        }
        Ok(created)
    }

    /// The vertices `at`'s edges create, in canonical order, or the
    /// counterexample of an undefined position it reaches.
    #[implements("FR-1034-AC-3")]
    fn expand_vertex(&mut self, live: &mut Live<'_>, at: usize) -> Result<Expansion, Halt> {
        let vertex = live.product.vertices[at].clone();
        let mut created = Vec::new();
        let dense = self.timed.tick_period().is_none();
        let zone = vertex.zone.clone();
        let state = vertex.state.clone();
        if vertex.tail {
            // An idle-tail vertex stutters on.
            created.extend(self.stutter(live, at)?);
        }
        // The steps, each convex part from the cell; none in the idle tail.
        let steps = if vertex.tail {
            Vec::new()
        } else {
            self.steps_for(&state)?
        };
        for (index, step) in steps.iter().enumerate() {
            let timed = self.timed;
            let read = timed.invariants(step.post(), self.ctx_mut());
            let target = self.timed(read)?;
            let tick = self
                .timed
                .tick_of(step.operation())
                .is_some_and(|period| !not_positive(period));
            for (part_index, part) in step.parts().iter().enumerate() {
                self.live_work()?;
                let mut next = zone.clone();
                self.constrain(&mut next, part)?;
                if next.is_empty() {
                    continue;
                }
                self.apply_clocks(&mut next, step)?;
                self.constrain(&mut next, &target)?;
                if next.is_empty() {
                    continue;
                }
                let post = step.post().clone();
                let via = Via::Step {
                    step: index,
                    part: part_index,
                };
                let taken = match self.take(live, vertex.q, &vertex.undefined, &post, false)? {
                    Ok(taken) => taken,
                    Err((locus, cause)) => {
                        let origin = Origin::Edge(at, via);
                        let found = self.undefined(
                            live,
                            origin,
                            &post,
                            &next,
                            locus.clone(),
                            cause.clone(),
                        )?;
                        if let Some(found) = found {
                            return Ok(Expansion::Found(Box::new(found)));
                        }
                        past(vertex.q, locus, cause)
                    }
                };
                for (read, q, undefined) in taken {
                    let read_zone = match &read {
                        Some(read) => self.read_at(&next, read)?,
                        None => Some(next.clone()),
                    };
                    let Some(read_zone) = read_zone else {
                        continue;
                    };
                    let index = read.as_ref().map(|read| live.product.read(read));
                    for (cell, piece) in self.split(&mut live.cells, &post, &[], &read_zone)? {
                        let Some(entered) =
                            self.close(&mut live.cells, &post, &[], piece, &cell)?
                        else {
                            continue;
                        };
                        let next = LiveVertex {
                            state: post.clone(),
                            q,
                            cell: cell.clone(),
                            zone: entered,
                            positioned: true,
                            divergent: !dense && tick,
                            tail: false,
                            initial: None,
                            undefined: undefined.clone(),
                        };
                        created.extend(self.add_vertex(live, next, Some((at, via)), index)?);
                    }
                }
            }
        }
        if dense && self.elapses(&state)? {
            // A delay into each next cell.
            let timed = self.timed;
            let read = timed.invariants(&state, self.ctx_mut());
            let invariants = self.timed(read)?;
            let mut later = zone.clone();
            later.up();
            self.constrain(&mut later, &invariants)?;
            for (cell, piece) in self.split(&mut live.cells, &state, &[], &later)? {
                if !next_cell(&vertex.cell, &cell) {
                    continue;
                }
                let Some(entered) = self.close(&mut live.cells, &state, &[], piece, &cell)? else {
                    continue;
                };
                let next = LiveVertex {
                    cell,
                    zone: entered,
                    positioned: false,
                    divergent: false,
                    initial: None,
                    ..vertex.clone()
                };
                created.extend(self.add_vertex(live, next, Some((at, Via::Wait)), None)?);
            }
        }
        if dense {
            // The divergence clock's reset after the fixed positive delay.
            let z = live.dim - 1;
            let quantum = live
                .lower
                .last()
                .and_then(Option::as_ref)
                .ok_or(ZoneCheckRefusal::Fault("divergence-bound"))?;
            let mut reset = zone.clone();
            reset.constrain(0, z, Bound::le(-quantum))?;
            if !reset.is_empty() {
                reset.reset(z, &BigInt::from(0))?;
                if let Some(entered) =
                    self.close(&mut live.cells, &state, &[], reset, &vertex.cell)?
                {
                    let next = LiveVertex {
                        zone: entered,
                        positioned: false,
                        divergent: true,
                        initial: None,
                        ..vertex.clone()
                    };
                    created.extend(self.add_vertex(live, next, Some((at, Via::Diverge)), None)?);
                }
            }
        }
        Ok(Expansion::Created(created))
    }

    /// The idle-tail stutters from vertex `at`: the state's letter read
    /// again, the zone kept, and the behaviour in the idle tail.
    fn stutter(&mut self, live: &mut Live<'_>, at: usize) -> Result<Vec<usize>, Halt> {
        let vertex = live.product.vertices[at].clone();
        let Ok(taken) = self.take(live, vertex.q, &vertex.undefined, &vertex.state, false)? else {
            return Err(ZoneCheckRefusal::Fault("idle-letter").into());
        };
        let dense = self.timed.tick_period().is_none();
        let mut created = Vec::new();
        for (read, q, undefined) in taken {
            let read_zone = match &read {
                Some(read) => self.read_at(&vertex.zone, read)?,
                None => Some(vertex.zone.clone()),
            };
            let Some(read_zone) = read_zone else {
                continue;
            };
            let Some(zone) =
                self.close(&mut live.cells, &vertex.state, &[], read_zone, &vertex.cell)?
            else {
                continue;
            };
            let index = read.as_ref().map(|read| live.product.read(read));
            let next = LiveVertex {
                q,
                zone,
                positioned: true,
                divergent: !dense,
                tail: true,
                initial: None,
                undefined,
                ..vertex.clone()
            };
            created.extend(self.add_vertex(live, next, Some((at, Via::Stutter)), index)?);
        }
        Ok(created)
    }

    /// Store `vertex` unless one with equal state, automaton state, cell
    /// and flags holds an aM-equivalent zone; the new vertex, or `None`
    /// with the edge recorded to the equivalent one.
    #[implements("FR-239-AC-9")]
    fn add_vertex(
        &mut self,
        live: &mut Live<'_>,
        vertex: LiveVertex,
        from: Option<(usize, Via)>,
        read: Option<usize>,
    ) -> Result<Option<usize>, Halt> {
        self.live_work()?;
        let mut key = self.key(&vertex.state)?;
        key.extend_from_slice(
            &u64::try_from(vertex.q.index())
                .unwrap_or(u64::MAX)
                .to_be_bytes(),
        );
        key.extend(vertex.cell.iter().map(|sign| *sign as u8));
        key.push(u8::from(vertex.undefined.is_some()));
        key.push(u8::from(vertex.positioned));
        key.push(u8::from(vertex.divergent));
        key.push(u8::from(vertex.tail));
        if let Some(stored) = live.product.passed.get(&key) {
            for &candidate in stored {
                self.live_work()?;
                let held = &live.product.vertices[candidate].zone;
                let same = vertex.zone.alu_covered_by(held, &live.lower, &live.upper)?
                    && held.alu_covered_by(&vertex.zone, &live.lower, &live.upper)?;
                if same {
                    if let Some((from, via)) = from {
                        self.add_edge(live, from, candidate, via, read)?;
                    }
                    return Ok(None);
                }
            }
        }
        let bytes = super::search::zone_bytes(&vertex.zone);
        self.charge_vertex(bytes)?;
        self.escape_state();
        let index = live.product.vertices.len();
        live.product.vertices.push(vertex);
        live.product.out.push(Vec::new());
        live.product.parent.push(None);
        live.product.passed.entry(key).or_default().push(index);
        if let Some((from, via)) = from {
            self.add_edge(live, from, index, via, read)?;
            live.product.parent[index] = Some(live.product.edges.len() - 1);
        }
        Ok(Some(index))
    }

    fn add_edge(
        &mut self,
        live: &mut Live<'_>,
        from: usize,
        to: usize,
        via: Via,
        read: Option<usize>,
    ) -> Result<(), Halt> {
        self.charge_edge()?;
        self.escape_edge();
        live.product.out[from].push(live.product.edges.len());
        live.product.edges.push(LiveEdge {
            from,
            to,
            via,
            read,
        });
        Ok(())
    }

    /// The cell atoms of `state`: each clock constraint of a
    /// fairness-constrained step's enabledness there (FR-232: its guard and
    /// its target's time invariants on the clocks it does not reset),
    /// computed once.
    fn atoms_of(
        &mut self,
        cells: &mut Cells,
        state: &ModelSimState,
    ) -> Result<Vec<CellAtom>, Halt> {
        let key = self.key(state)?;
        if let Some(atoms) = cells.atoms.get(&key) {
            return Ok(atoms.clone());
        }
        let mut atoms = BTreeSet::new();
        for step in self.steps_for(state)? {
            if !cells.constrained.contains(step.operation()) {
                continue;
            }
            for part in self.enabling_parts(&step)? {
                for constraint in &part {
                    atoms.insert((constraint.place() + 1, self.scaled(constraint.bound())?));
                }
            }
        }
        let atoms: Vec<CellAtom> = atoms.into_iter().collect();
        cells.atoms.insert(key, atoms.clone());
        Ok(atoms)
    }

    /// `zone` split into its cells at `state`, in sign order: by the cell
    /// atoms of `state`, then by `extra` (a timed abstract side's guard
    /// constants at the position).
    pub(super) fn split(
        &mut self,
        cells: &mut Cells,
        state: &ModelSimState,
        extra: &[CellAtom],
        zone: &Dbm,
    ) -> Result<Vec<(Vec<Sign>, Dbm)>, Halt> {
        let mut atoms = self.atoms_of(cells, state)?;
        atoms.extend_from_slice(extra);
        let mut pieces = vec![(Vec::new(), zone.clone())];
        for atom in &atoms {
            let mut split = Vec::with_capacity(pieces.len() * 3);
            for (signs, piece) in pieces {
                for sign in [Sign::Below, Sign::At, Sign::Above] {
                    let mut part = piece.clone();
                    within(&mut part, atom, sign)?;
                    if !part.is_empty() {
                        let mut signs = signs.clone();
                        signs.push(sign);
                        split.push((signs, part));
                    }
                }
            }
            pieces = split;
        }
        Ok(pieces)
    }

    /// `piece` held to `state`'s invariants and to `cell`, and let time
    /// elapse within them; `None` when empty.
    #[implements("FR-230-AC-78")]
    pub(super) fn close(
        &mut self,
        cells: &mut Cells,
        state: &ModelSimState,
        extra: &[CellAtom],
        mut piece: Dbm,
        cell: &[Sign],
    ) -> Result<Option<Dbm>, Halt> {
        let mut atoms = self.atoms_of(cells, state)?;
        atoms.extend_from_slice(extra);
        let timed = self.timed;
        let read = timed.invariants(state, self.ctx_mut());
        let invariants = self.timed(read)?;
        self.hold_cell(&mut piece, &invariants, &atoms, cell)?;
        if !piece.is_empty() && self.elapses(state)? {
            piece.up();
            self.hold_cell(&mut piece, &invariants, &atoms, cell)?;
        }
        self.free_inactive_banks(state, &mut piece)?;
        Ok((!piece.is_empty()).then_some(piece))
    }

    /// Hold `zone` to the same invariant and cell constraints at one point in
    /// the delay search. The borrow ends before the caller checks for elapse.
    fn hold_cell(
        &self,
        zone: &mut Dbm,
        invariants: &[PlaceConstraint],
        atoms: &[CellAtom],
        cell: &[Sign],
    ) -> Result<(), Halt> {
        self.constrain(zone, invariants)?;
        for (atom, sign) in atoms.iter().zip(cell) {
            within(zone, atom, *sign)?;
        }
        Ok(())
    }

    /// An atom stop as the run's halt: a kernel stop stays a stop.
    fn atom_halt(&self, stop: fsl_eval::model_subject::AtomStop) -> Halt {
        match stop {
            fsl_eval::model_subject::AtomStop::Stopped(stop) => stop.into(),
            stop => ZoneCheckRefusal::Atom(format!("{stop:?}")).into(),
        }
    }

    /// The letter of `state` for the instance, `initial` at position 0.
    fn reading(
        &mut self,
        live: &mut Live<'_>,
        state: &ModelSimState,
        initial: bool,
    ) -> Result<Reading, Halt> {
        let key = (
            self.key(state)?,
            initial && live.capture == CaptureSite::Origin,
        );
        if let Some(known) = live.readings.get(&key) {
            return Ok(known.clone());
        }
        let claim = self
            .claim()
            .ok_or(ZoneCheckRefusal::Fault("liveness-claim"))?;
        let letters = claim.letters;
        let mut letter = Letter::default();
        let mut reading = None;
        let when = live.when();
        if let Some(when) = when {
            let read = letters.activation(live.instance, state, self.ctx_mut());
            match read.map_err(|stop| self.atom_halt(stop))? {
                AtomReading::True => letter = letter.with(when),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    reading = Some(Reading::Undefined(UndefinedLocus::Activation, cause));
                }
            }
        }
        let capturing = match live.capture {
            CaptureSite::Never => false,
            CaptureSite::Origin => initial,
            CaptureSite::Activations => when.is_none_or(|when| letter.holds(when)),
        };
        if capturing && reading.is_none() {
            let read = letters.captures(live.instance, state, self.ctx_mut());
            if let CaptureReading::Undefined { capture, cause } =
                read.map_err(|stop| self.atom_halt(stop))?
            {
                reading = Some(Reading::Undefined(UndefinedLocus::Capture(capture), cause));
            }
        }
        for (index, atom) in live.atoms().into_iter().enumerate() {
            if reading.is_some() {
                break;
            }
            self.poll()?;
            let read = letters.atom(atom, live.instance, state, self.ctx_mut());
            match read.map_err(|stop| self.atom_halt(stop))? {
                AtomReading::True => {
                    let atom =
                        Atom::new(index).map_err(|_| ZoneCheckRefusal::Fault("atom-in-range"))?;
                    letter = letter.with(atom);
                }
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    reading = Some(Reading::Undefined(
                        UndefinedLocus::Atom(
                            filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                atom.index(),
                            ),
                        ),
                        cause,
                    ));
                }
            }
        }
        // ADR-018 UE-6: a step guard with no value at the state is an
        // undefined position like an undefined letter. Under a fairness the
        // route stays undecided there (`steps_for`).
        if reading.is_none() && self.refutes_undefined_guards() {
            if let Some((locus, cause)) = self.undefined_of(state)? {
                reading = Some(Reading::Undefined(locus, cause));
            }
        }
        let reading = reading.unwrap_or(Reading::Defined(letter));
        live.readings.insert(key, reading.clone());
        Ok(reading)
    }

    /// The counterexample of an undefined position at `state`, reached at
    /// `origin` with the valuations `zone`, when one of them has a
    /// time-divergent continuation (FR-241).
    fn undefined(
        &mut self,
        live: &mut Live<'_>,
        origin: Origin,
        state: &ModelSimState,
        zone: &Dbm,
        locus: UndefinedLocus,
        cause: UndefinedCause,
    ) -> Result<Option<TemporalCounterexample>, Halt> {
        let mut entered = zone.clone();
        self.settle_at(state, &mut entered, &self.scale.clone())?;
        if entered.is_empty() {
            return Ok(None);
        }
        // The undefined reading refutes whatever the claim automaton reads:
        // its clocks and `z` are projected away.
        while entered.dim() > self.timed.places().len() + 1 {
            entered = entered.without_last_clock();
        }
        let (scale, lower, upper) = (self.scale.clone(), self.lower.clone(), self.upper.clone());
        let escape = self.escape(state, &entered, &scale, &lower, &upper)?;
        if !escape.diverges {
            return Ok(None);
        }
        let (initial, stages) = match origin {
            Origin::Initial(index) => (index, Vec::new()),
            Origin::Edge(from, via) => {
                let path = self.path_to(live, from);
                let (initial, mut stages) = self.stages_along(live, &path)?;
                stages.push(self.stage(
                    live,
                    LiveEdge {
                        from,
                        to: from,
                        via,
                        read: None,
                    },
                    None,
                )?);
                // The automaton's reads are not the undefined position's.
                for stage in &mut stages {
                    stage.position.clear();
                    stage.position_resets.clear();
                }
                (initial, stages)
            }
        };
        let badness = Badness::Undefined(Some(live.instance.clone()), cause, locus);
        self.finite_counterexample(
            (initial, stages, 0),
            state.clone(),
            badness,
            escape,
            &Permutation::identity(),
        )
        .map(Some)
    }

    /// The edges from an initial vertex to `vertex`, by index.
    fn path_to(&self, live: &Live<'_>, vertex: usize) -> Vec<usize> {
        let mut path = Vec::new();
        let mut at = vertex;
        while let Some(edge) = live.product.parent[at] {
            path.push(edge);
            at = live.product.edges[edge].from;
        }
        path.reverse();
        path
    }

    /// The initial state's index and the stages of the edges `path`, which
    /// starts at an initial vertex; divergence resets take no stage.
    fn stages_along(
        &mut self,
        live: &mut Live<'_>,
        path: &[usize],
    ) -> Result<(usize, Vec<Stage>), Halt> {
        let root = path
            .first()
            .map_or(Ok(0), |&edge| Ok::<_, Halt>(live.product.edges[edge].from))?;
        let initial = live.product.vertices[root]
            .initial
            .ok_or(ZoneCheckRefusal::Fault("path-root"))?;
        let mut stages = Vec::with_capacity(path.len());
        for &edge in path {
            let edge = live.product.edges[edge];
            if matches!(edge.via, Via::Diverge) {
                continue;
            }
            stages.push(self.stage(live, edge, None)?);
        }
        Ok((initial, stages))
    }

    /// The stage of `edge`, its delay `fixed` when given (in units of the
    /// concretisation's scale); the cells are in the run's scale.
    fn stage(
        &mut self,
        live: &mut Live<'_>,
        edge: LiveEdge,
        fixed: Option<BigInt>,
    ) -> Result<Stage, Halt> {
        let source = live.product.vertices[edge.from].clone();
        let target = live.product.vertices[edge.to].clone();
        let timed = self.timed;
        let read = timed.invariants(&source.state, self.ctx_mut());
        let invariants = self.timed(read)?;
        let elapses = self.elapses(&source.state)?;
        Ok(match edge.via {
            Via::Step { step, part } => {
                let steps = self.steps_for(&source.state)?;
                let step = steps
                    .get(step)
                    .cloned()
                    .ok_or(ZoneCheckRefusal::Fault("edge-step"))?;
                let post = step.post().clone();
                let (position, position_resets) = self.position_read(live, edge.read)?;
                let timed = self.timed;
                let read = timed.invariants(&post, self.ctx_mut());
                let post_invariants = self.timed(read)?;
                Stage {
                    invariants,
                    elapses,
                    target: post_invariants,
                    before: self.cell_zone(&mut live.cells, &source.state, &[], &source.cell)?,
                    after: None,
                    auxiliary_carries: Vec::new(),
                    auxiliary_resets: Vec::new(),
                    auxiliary_advances: Vec::new(),
                    piece: if edge.to == edge.from {
                        // An undefined position's own: its cell is not
                        // known.
                        None
                    } else {
                        self.cell_zone(&mut live.cells, &post, &[], &target.cell)?
                    },
                    step: Some((step, part)),
                    position,
                    position_resets,
                    silent: false,
                    fixed,
                }
            }
            Via::Wait => Stage {
                invariants: self.copy_constraints(&invariants)?,
                elapses,
                target: invariants,
                before: None,
                after: None,
                auxiliary_carries: Vec::new(),
                auxiliary_resets: Vec::new(),
                auxiliary_advances: Vec::new(),
                piece: self.cell_zone(&mut live.cells, &target.state, &[], &target.cell)?,
                step: None,
                position: Vec::new(),
                position_resets: Vec::new(),
                silent: true,
                fixed,
            },
            Via::Diverge | Via::Stutter => {
                return Err(ZoneCheckRefusal::Fault("stage-edge").into());
            }
        })
    }

    /// The claim-automaton guard and resets a position's `read` takes, over
    /// the concretisation's clocks: the clock places, then the automaton's.
    fn position_read(
        &self,
        live: &Live<'_>,
        read: Option<usize>,
    ) -> Result<(Vec<PlaceConstraint>, Vec<usize>), Halt> {
        let base = self.timed.places().len();
        let Some(read) = read.and_then(|read| live.product.reads.get(read)) else {
            return Ok((Vec::new(), Vec::new()));
        };
        let num = self.num();
        let guard = self.kernel(
            read.guard
                .iter()
                .map(|constraint| copy_constraint(&num, base + constraint.place(), constraint))
                .collect::<Result<Vec<_>, Stop>>(),
        )?;
        Ok((
            guard,
            read.resets.iter().map(|clock| base + clock).collect(),
        ))
    }

    /// The number of clocks a concretisation of `live`'s paths reads: the
    /// clock places, then the automaton's.
    fn path_clocks(&self, live: &Live<'_>) -> usize {
        self.timed.places().len() + live.automaton.clock_count() * usize::from(!live.universal)
    }

    /// The zone over clock places, in the run's scale, of `cell` at
    /// `state`; `None` with no cell atom.
    pub(super) fn cell_zone(
        &mut self,
        cells: &mut Cells,
        state: &ModelSimState,
        extra: &[CellAtom],
        cell: &[Sign],
    ) -> Result<Option<Dbm>, Halt> {
        let mut atoms = self.atoms_of(cells, state)?;
        atoms.extend_from_slice(extra);
        if atoms.is_empty() {
            return Ok(None);
        }
        let width = atoms
            .iter()
            .map(|(clock, _)| *clock + 1)
            .fold(self.timed.places().len() + 1, usize::max);
        let mut zone = Dbm::universe(width);
        for (atom, sign) in atoms.iter().zip(cell) {
            within(&mut zone, atom, *sign)?;
        }
        Ok(Some(zone))
    }

    /// FR-241: the timed lasso of the stem to `entry` and the loop `cycle`
    /// of edges from it, or `None` when it does not concretise.
    fn lasso(
        &mut self,
        live: &mut Live<'_>,
        entry: usize,
        cycle: &[usize],
    ) -> Result<Option<TemporalCounterexample>, Halt> {
        let stem = self.path_to(live, entry);
        let claim = self
            .claim()
            .ok_or(ZoneCheckRefusal::Fault("liveness-claim"))?;
        let fairness = claim.clause.fairness().to_vec();
        let counterexample = |initial, prefix, lasso| TemporalCounterexample {
            initial_state: initial,
            prefix,
            over_binding: Some(live.instance.clone()),
            fairness: fairness.clone(),
            kind: CounterexampleKind::Formula,
            lasso: Some(lasso),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        if live.product.vertices[entry].tail {
            // The idle tail: the stem to the quiescent state, then its
            // stutter forever (FR-236).
            let tail = stem
                .iter()
                .position(|&edge| matches!(live.product.edges[edge].via, Via::Stutter))
                .ok_or(ZoneCheckRefusal::Fault("idle-entry"))?;
            let (initial, stages) = self.stages_along(live, &stem[..tail])?;
            let dim = self.path_clocks(live);
            let Some(concrete) = self.concrete(dim, &stages, &Target::Any, &self.scale)? else {
                return Ok(None);
            };
            let entry = concrete.prefix.len();
            return Ok(Some(counterexample(
                initial,
                concrete.prefix,
                Lasso {
                    entry,
                    terminal_stutter: true,
                    terminal_stutter_delay: None,
                },
            )));
        }
        // Start the loop just after a step, so its entry is a position.
        let first = cycle
            .iter()
            .position(|&edge| matches!(live.product.edges[edge].via, Via::Step { .. }))
            .ok_or(ZoneCheckRefusal::Fault("loop-position"))?;
        let mut stem = stem;
        stem.extend_from_slice(&cycle[..=first]);
        let rotated: Vec<usize> = cycle[first + 1..]
            .iter()
            .chain(&cycle[..=first])
            .copied()
            .filter(|&edge| !matches!(live.product.edges[edge].via, Via::Diverge))
            .collect();
        let (initial, stem) = self.stages_along(live, &stem)?;
        let mut cycle = Vec::with_capacity(rotated.len());
        for &edge in &rotated {
            cycle.push(self.stage(live, live.product.edges[edge], None)?);
        }
        let places = self.path_clocks(live);
        let num = self.num();
        let mut ceiling = self.timed(self.timed.max_constant(&self.ctx()))?;
        for constant in self.automaton(live.automaton.all_constants(self.bounds, &self.builder))? {
            if self.kernel(num.greater(&constant, &ceiling))? {
                ceiling = constant;
            }
        }
        Ok(self
            .timed_lasso(places, &ceiling, stem, &cycle)?
            .map(|(prefix, entry)| {
                counterexample(
                    initial,
                    prefix,
                    Lasso {
                        entry,
                        terminal_stutter: false,
                        terminal_stutter_delay: None,
                    },
                )
            }))
    }

    /// FR-241: the timed lasso of the stem `stem` and the loop `cycle`, the
    /// stages over `places` clocks, each clock the loop never resets past
    /// `ceiling` at its entry: its prefix and the entry's position, or
    /// `None` when it does not concretise. The loop's first stage follows
    /// a position; with an empty stem, the initial position.
    pub(super) fn timed_lasso(
        &mut self,
        places: usize,
        ceiling: &Rational,
        mut stem_stages: Vec<Stage>,
        cycle: &[Stage],
    ) -> Result<Option<(Vec<ModelStep>, usize)>, Halt> {
        let builder = self.builder.clone();
        let num = Numbers::under(self.bounds, &builder);
        let dense = self.timed.tick_period().is_none();
        let mut loop_stages = Vec::with_capacity(cycle.len());
        for stage in cycle {
            let (part, mut resets) = match &stage.step {
                Some((step, part)) => (
                    self.copy_constraints(
                        step.parts()
                            .get(*part)
                            .ok_or(ZoneCheckRefusal::Fault("edge-part"))?,
                    )?,
                    num.copy_indexed(step.resets())?,
                ),
                None => (Vec::new(), Vec::new()),
            };
            let carries = stage
                .step
                .as_ref()
                .map(|(step, _)| step.carries().to_vec())
                .unwrap_or_default();
            resets.extend(num.copy_indexed(&stage.auxiliary_resets)?);
            for &clock in &stage.position_resets {
                resets.push((clock, num.zero()?));
            }
            let carries = carries
                .into_iter()
                .chain(stage.auxiliary_carries.iter().copied())
                .collect();
            loop_stages.push(LoopStage {
                elapses: stage.elapses,
                invariants: self.copy_constraints(&stage.invariants)?,
                part,
                resets,
                carries,
                target: self.copy_constraints(&stage.target)?,
                position: self.copy_constraints(&stage.position)?,
                before: stage.before.clone(),
                piece: stage.piece.clone(),
            });
        }
        let delays = match solve_loop(
            &num,
            &loop_stages,
            &self.scale,
            dense,
            self.transitions_left(),
        ) {
            Ok(delays) => delays,
            Err(NotConcretised::Exhausted) => {
                return Err(self.stop(ZoneStop::LimitReached(
                    ZoneCheckLimit::MaxSymbolicTransitions(self.limits.max_symbolic_transitions),
                )))
            }
            Err(NotConcretised::Stopped(stop)) => return Err(self.stopped(stop)),
            Err(_) => return Ok(None),
        };
        // A scale at which every loop delay is whole.
        let mut factor = BigInt::from(1);
        for delay in &delays {
            factor = factor.lcm(&num.to_big(delay.denominator())?);
        }
        let fine = &self.scale * &factor;
        let mut copy = Vec::with_capacity(cycle.len());
        for (stage, delay) in cycle.iter().zip(&delays) {
            copy.push(Stage {
                fixed: Some(scaled(&num, delay, &fine)?),
                ..stage.copied(&num)?
            });
        }
        for stage in stem_stages.iter_mut().chain(copy.iter_mut()) {
            for zone in [&mut stage.before, &mut stage.piece].into_iter().flatten() {
                zone.scale_by(&factor);
            }
        }
        // The loop's entry: each clock it resets at the value the loop gives
        // it, each other clock past every constant (FR-236).
        let mut values: Vec<Option<Rational>> = (0..places).map(|_| None).collect();
        for (stage, delay) in loop_stages.iter().zip(&delays) {
            for value in values.iter_mut().flatten() {
                *value = num.add(value, delay)?;
            }
            let before = values
                .iter()
                .map(|value| value.as_ref().map(|value| num.copy(value)).transpose())
                .collect::<Result<Vec<_>, _>>()?;
            for &(target, source) in &stage.carries {
                if let (Some(value), Some(source_value)) = (
                    values.get_mut(target).and_then(Option::as_mut),
                    before.get(source).and_then(Option::as_ref),
                ) {
                    *value = num.copy(source_value)?;
                }
            }
            for (place, value) in &stage.resets {
                if let Some(slot) = values.get_mut(*place) {
                    *slot = Some(num.copy(value)?);
                }
            }
        }
        let mut at_entry = Dbm::universe(places + 1);
        for (place, value) in values.iter().enumerate() {
            match value {
                Some(value) => {
                    let value = scaled(&num, value, &fine)?;
                    at_entry.constrain(place + 1, 0, Bound::le(value.clone()))?;
                    at_entry.constrain(0, place + 1, Bound::le(-value))?;
                }
                None => {
                    at_entry.constrain(0, place + 1, Bound::lt(-scaled(&num, ceiling, &fine)?))?
                }
            }
        }
        let mut total = num.zero()?;
        for delay in &delays {
            total = num.add(&total, delay)?;
        }
        // Copies of the loop until the clocks it never resets pass the
        // ceiling: one more than the ceiling over the loop's delay.
        let rounds = if dense {
            num.div(ceiling, &total)?
        } else {
            None
        };
        let copies = match rounds {
            Some(rounds) => {
                let rounds = num.to_big(rounds.numerator())? / num.to_big(rounds.denominator())?;
                usize::try_from(rounds)
                    .unwrap_or(usize::MAX)
                    .saturating_add(2)
            }
            None => 2,
        };
        let zero = num.zero()?;
        let mut at_zero = true;
        for value in &values {
            at_zero &= match value {
                Some(value) => num.order(value, &zero)? == Ordering::Equal,
                None => false,
            };
        }
        for count in 1..=copies {
            self.poll()?;
            let mut stages = Vec::new();
            for stage in &stem_stages {
                stages.push(stage.copied(&num)?);
            }
            for _ in 1..count {
                for stage in &copy {
                    stages.push(stage.copied(&num)?);
                }
            }
            let positions = stages.iter().filter(|stage| stage.step.is_some()).count();
            let Some(last) = stages.last_mut() else {
                // An empty stem: the loop enters at the initial state, whose
                // clocks are 0, so every clock is one the loop resets to 0.
                if at_zero {
                    if let Some(concrete) = self.concrete(places, &copy, &Target::Any, &fine)? {
                        return Ok(Some((concrete.prefix, 0)));
                    }
                }
                continue;
            };
            let mut entering = at_entry.clone();
            if let Some(piece) = &last.piece {
                super::search::intersect(&mut entering, &piece.widened(places + 1))?;
            }
            last.piece = Some(entering);
            for stage in &copy {
                stages.push(stage.copied(&num)?);
            }
            let Some(concrete) = self.concrete(places, &stages, &Target::Any, &fine)? else {
                continue;
            };
            return Ok(Some((concrete.prefix, positions)));
        }
        Ok(None)
    }

    /// The concretisation of `stages` over `places` clocks into `target`, or
    /// `None` when the path has none; a kernel stop is a halt, never an
    /// absent path.
    pub(super) fn concrete(
        &self,
        places: usize,
        stages: &[Stage],
        target: &Target,
        scale: &BigInt,
    ) -> Result<Option<Concrete>, Halt> {
        match concretise(self.timed, places, stages, target, scale, &self.ctx()) {
            Ok(concrete) => Ok(Some(concrete)),
            Err(NotConcretised::Stopped(stop)) => Err(self.stopped(stop)),
            Err(_) => Ok(None),
        }
    }
}

/// Hold `zone` to `atom`'s side `sign`.
pub(super) fn within(zone: &mut Dbm, (clock, value): &CellAtom, sign: Sign) -> Result<(), Halt> {
    match sign {
        Sign::Below => zone.constrain(*clock, 0, Bound::lt(value.clone()))?,
        Sign::At => {
            zone.constrain(*clock, 0, Bound::le(value.clone()))?;
            zone.constrain(0, *clock, Bound::le(-value.clone()))?;
        }
        Sign::Above => zone.constrain(0, *clock, Bound::lt(-value.clone()))?,
    }
    Ok(())
}

/// Whether a delay from cell `from` enters cell `to` with no cell between:
/// from a cell with clocks at their constants, those clocks pass them and
/// no other changes; from one with none, some clocks reach their next
/// constants and no other changes.
pub(super) fn next_cell(from: &[Sign], to: &[Sign]) -> bool {
    let at = from.contains(&Sign::At);
    let mut changed = false;
    for (before, after) in from.iter().zip(to) {
        match (before, after) {
            (Sign::At, Sign::Above) => changed = true,
            (Sign::At, _) => return false,
            (Sign::Below, Sign::At) if !at => changed = true,
            (before, after) if before == after => {}
            _ => return false,
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::automaton::position_automaton;
    use fsl_eval::simulation::model::TimedSystem;
    use ix_trace_rs::trace;

    use super::super::search::{Judged, Searched};
    use super::super::ZoneCheckLimits;
    use super::*;

    /// Cancellation arrives after the proposal's charge, while it is
    /// checking the retained candidate. The existing vertex stays intact.
    #[trace("FR-239-AC-9", "FR-239-AC-14")]
    #[test]
    fn the_request_budget_and_cancellation_stop_the_inner_liveness_coverage_check() {
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[]),
            "profile tt = \"filament.temporal.timed/v1\";\n",
            &format!(
                "{}temporal Open using tt over (c: M::Call) clock \"model-time\" on origin \
                 {{ eventually[200 ms, *] holds(c.phase = 0) }}\n",
                crate::timed_world::DENSE,
            ),
        );
        let system = world.system();
        let setup = crate::zone_check::test_exec::bounds(Cancel::new());
        let setup_ctx = crate::zone_check::test_exec::context(&setup);
        let timed = TimedSystem::new(&system, "M", &setup_ctx).expect("a timed subject");
        let clause = world.package.checked().temporal_clauses()[0].clause();
        let instances = system
            .claim_instances(&clause.over().1, &setup, setup_ctx.builder())
            .expect("claim instances");
        let instance = instances.first();
        for cause in [
            Some(CancelCause::Requested),
            Some(CancelCause::Deadline),
            None,
        ] {
            let limits = ZoneCheckLimits {
                max_check_work: Some(if cause.is_some() { 4 } else { 2 }),
                ..ZoneCheckLimits::default()
            };
            let bounds = crate::zone_check::test_exec::bounds(Cancel::new());
            let mut ctx = crate::zone_check::test_exec::context(&bounds);
            let builder = ctx.builder().clone();
            let mut automaton =
                position_automaton(clause, limits.max_automaton_states, &bounds, &builder)
                    .expect("clocked automaton");
            let q = automaton
                .initial(&bounds, &builder)
                .expect("initial claim state");
            let mut run = Run::new(&timed, Judged::StateGraph, None, &[], limits, true, &mut ctx)
                .unwrap_or_else(|_| panic!("a run"));
            let Ok(Some(state)) =
                run.visit_starts(|_, _, state| Ok(Some(state.discrete().clone())))
            else {
                panic!("one initial state")
            };
            let dim = timed.places().len() + automaton.clock_count() + 2;
            let widths = vec![Some(BigInt::from(200)); dim - 1];
            let mut live =
                subject_view(instance, &mut automaton, q, &BTreeSet::new(), dim, &widths);
            let vertex = LiveVertex {
                state,
                q,
                cell: Vec::new(),
                zone: Dbm::zero(dim),
                positioned: true,
                divergent: false,
                tail: false,
                initial: Some(0),
                undefined: None,
            };
            assert!(matches!(
                run.add_vertex(&mut live, vertex.clone(), None, None),
                Ok(Some(0))
            ));
            if let Some(cause) = cause {
                bounds.cancel().cancel(cause);
            }
            let result = run.add_vertex(&mut live, vertex, None, None);
            let Err(Halt::Outcome(outcome)) = result else {
                panic!("coverage must stop")
            };
            let Searched::Stopped { cause: stopped, .. } = *outcome else {
                panic!("coverage must stop without a verdict")
            };
            assert_eq!(
                stopped,
                cause.map_or(
                    ZoneStop::LimitReached(ZoneCheckLimit::MaxCheckWork(2)),
                    |_| ZoneStop::Cancelled,
                )
            );
            assert_eq!(bounds.cancel().tripped(), cause);
            assert_eq!(live.product.vertices.len(), 1);
            assert!(live.product.edges.is_empty());
        }
    }
}
