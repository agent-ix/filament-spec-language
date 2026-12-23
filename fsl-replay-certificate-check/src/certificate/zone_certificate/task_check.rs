// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418's check of a fixed-work task-product certificate.
//!
//! The checker independently selects and lowers the checked task declarations,
//! then explores them with its own difference-bound matrices into the closed
//! refined-region quotient (the private quotient explorer), and matches the
//! certificate against that quotient. It reads nothing from the certificate
//! but its nodes, edges, `initials` and `admitted`; every number the
//! exploration uses is recomputed, and the `task_product` member is only
//! compared with the recomputation.
//!
//! The quotient's vertices are (task product key, refined region). A
//! vertex's time successors are its explicit positive-delay edges, so a
//! certificate node's zone is held to be closed under time by checking each
//! vertex it holds against those edges. The admitted witness's cycle must
//! advance time by a fixed positive amount each round (a clock guarded
//! above the value its last in-cycle reset gave it, the ordinary checker's
//! `advancing_cycle` rule), so a Zeno region cycle is not accepted. A
//! `locked` node is rejected on the weaker over-approximation, any
//! quotient cycle through a positive delay reachable from it, which can
//! only reject more.
//!
//! A source operation that releases several tasks at once is one source
//! edge of the lowering with all its activations, so its certificate edge
//! keeps the source identity; an operation releasing one task is the
//! `activate` template edge (the published ZC-19 shape). This is v1,
//! pending arch's ruling on splitting a multi-release operation into one
//! source edge plus a template edge per activation in every interleaving:
//! S3's `EdgeKind::Source` is one atomic edge whose target already holds
//! every activated job, so (a) needs S3 to expose the intermediate
//! locations, and would be a follow-up here.

mod semantic;
pub use semantic::replay_resources::{TaskReplayResourceRefusal, TaskReplayResources};

use semantic::{Funding, Stop as SemanticStop, TaskKernel};

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use crate::certificate::exact_ops::{self, LentRoute, Settle};
use filament_checked::model::task::CheckedScheduleClaim;
use filament_exact::{Integer, IntegerArithmetic, Rational, StorageLease};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ClockAtom, ClockRole, EdgeKind, LocationInfo, ModelKeyError, Successors, TaskAutomatonRefusal,
    TaskEdge, TaskLocation, TaskTemplate, TimedSystem,
};
use fsl_eval::simulation::StateKey;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

use super::super::task_product::{
    same_source_transition, TaskClockCeiling, TaskClosureEvidence, TaskClosureMethod,
    TaskDiagonalConstraint, TaskDiagonalOperator, TaskProductCertificate, TaskSubtraction,
    TaskTransitionTemplate, TaskTransitionTemplateWire,
};
use super::super::zone::{Coverage, DiagonalPredicate, TargetShape, Zone, ZoneError};
use super::{
    at_edge, at_node, fault, malformed, reject, scaled, CertEdge, CertificateCheckLimits,
    CertificateLocus, CertificateMember, CertificateRule, CheckerFault, DivergentTarget, Halt,
    IncompleteCause, ModelCheckLimit, Step, ZoneCertificate, ZoneCertificateRefusal,
    ZoneCertificateVerdict,
};

/// The caller's route as the check's work reads it: its bounds, storage and
/// stop records, and one model evaluation at a time over its context.
trait Lent: Settle {
    /// Run `body` over the lent context.
    fn with_context(&self, body: &mut dyn FnMut(&mut EvalContext<'_>));
}

impl Lent for LentRoute<'_, '_> {
    fn with_context(&self, body: &mut dyn FnMut(&mut EvalContext<'_>)) {
        self.eval(|ctx| body(ctx));
    }
}

/// The check's own work count: one unit per elementary step, observing the
/// route's cancellation and deadline through its context. Retained bytes are
/// reserved against the route's storage owner and released when the check's
/// work ends.
struct Work<'c> {
    used: Cell<u64>,
    limit: u64,
    exec: &'c (dyn Lent + 'c),
    stopped: RefCell<Option<Box<StopRecord>>>,
    /// A refused reservation's stop when the route has no record of it.
    refused: RefCell<Option<filament_exact::Stop>>,
    retained: RefCell<Option<StorageLease>>,
}

impl<'c> Work<'c> {
    fn new(limit: u64, exec: &'c (dyn Lent + 'c)) -> Self {
        Self {
            used: Cell::new(0),
            limit,
            exec,
            stopped: RefCell::new(None),
            refused: RefCell::new(None),
            retained: RefCell::new(None),
        }
    }

    /// Keep the first stop the context reports; `false` when there is one.
    fn observe(&self) -> bool {
        match self.exec.poll_route() {
            Ok(()) => true,
            Err(record) => {
                self.stopped.borrow_mut().get_or_insert(record);
                false
            }
        }
    }

    /// Counts one unit; `false` when the limit or a stop ended the check.
    fn visit(&self) -> bool {
        if !self.observe() {
            return false;
        }
        let used = self.used.get().saturating_add(1);
        self.used.set(used);
        used <= self.limit
    }

    /// Reserve `bytes` against the storage owner; `false` when it refuses.
    fn retain(&self, bytes: usize) -> bool {
        if !self.observe() {
            return false;
        }
        let Ok(bytes) = u64::try_from(bytes) else {
            return false;
        };
        match self.exec.storage().reserve(bytes) {
            Ok(lease) => {
                let mut held = self.retained.borrow_mut();
                match held.as_mut() {
                    None => *held = Some(lease),
                    // Every lease of this check comes from the one storage
                    // owner, so the merge cannot be refused.
                    Some(held) => drop(held.merge(lease)),
                }
                true
            }
            Err(stop) => {
                match self.exec.record(stop) {
                    Ok(record) => {
                        self.stopped.borrow_mut().get_or_insert(record);
                    }
                    Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                        self.refused.borrow_mut().get_or_insert(stop);
                    }
                }
                false
            }
        }
    }

    /// The check's end after a refused count or reservation: the observed
    /// stop, the exhausted work bound, or a refused physical allocation.
    fn stop<O>(&self) -> Halt<O> {
        if let Some(record) = self.stopped.borrow().as_ref() {
            return Halt::Verdict(ZoneCertificateVerdict::Stopped(
                crate::certificate::exact_ops::stopped_cause(record.clone()),
            ));
        }
        if let Some(stop) = self.refused.borrow().as_ref() {
            return Halt::Kernel(stop.clone());
        }
        if self.used.get() > self.limit {
            return Halt::Verdict(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
                stop: Box::new(ModelCheckLimit::ZoneMaxCheckWork.stop_record(
                    self.limit,
                    Some(fsl_foundation::stop_record::StopNeeded {
                        amount: filament_exact::Needed::Exact(self.used.get()),
                        unit: fsl_foundation::stop_record::StopUnit::Count,
                    }),
                )),
            }));
        }
        Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::ResourceExhausted,
        ))
    }
}

impl Funding for Work<'_> {
    fn visit(&self) -> bool {
        Work::visit(self)
    }

    fn retain(&self, bytes: usize) -> bool {
        Work::retain(self, bytes)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn poll(&self) -> bool {
        self.observe() && self.used.get() <= self.limit
    }

    fn route(&self) -> &dyn crate::certificate::exact_ops::Route {
        self.exec
    }

    fn with_context(&self, body: &mut dyn FnMut(&mut EvalContext<'_>)) {
        self.exec.with_context(body);
    }
}

#[implements("FR-249-AC-1")]
fn source_halt<O>(error: ModelKeyError, work: &Work<'_>) -> Halt<O> {
    match error {
        ModelKeyError::Stopped(stop) => {
            Halt::from(fsl_eval::simulation::ExpansionFailure::Stopped(stop))
        }
        ModelKeyError::KernelFailure(failure) => Halt::from(crate::state_key_failure(failure)),
        ModelKeyError::Encoding(_)
        | ModelKeyError::Unsupported(_)
        | ModelKeyError::SizeOverflow => {
            if work.observe() {
                Halt::Verdict(ZoneCertificateVerdict::Stopped(
                    IncompleteCause::ResourceExhausted,
                ))
            } else {
                work.stop()
            }
        }
        error @ (ModelKeyError::Origins(_)
        | ModelKeyError::Transition(_)
        | ModelKeyError::TransitionIdentity(_)
        | ModelKeyError::Fault(_)) => Halt::Refusal(ZoneCertificateRefusal::SourceKey(error)),
    }
}

fn semantic_halt<O>(stop: SemanticStop, work: &Work<'_>) -> Halt<O> {
    match stop {
        SemanticStop::Work => work.stop(),
        SemanticStop::Kernel(stop) => Halt::Kernel(stop),
        SemanticStop::Stopped(record) => {
            Halt::from(fsl_eval::simulation::ExpansionFailure::Stopped(record))
        }
        SemanticStop::SourceKey(error) => source_halt(error, work),
        SemanticStop::Allocation => Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::ResourceExhausted,
        )),
        SemanticStop::Plan(refusal) => {
            Halt::Refusal(ZoneCertificateRefusal::TaskProductPlan(Box::new(refusal)))
        }
        SemanticStop::Automaton(refusal) => quotient_halt(refusal.into(), work),
        SemanticStop::Key(_) => Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::CertificateUnchecked,
        )),
    }
}

/// Why the exploration stopped.
#[derive(Debug)]
pub enum QuotientStop {
    /// The work limit or a cancel stopped it.
    Work,
    /// An allocator refused the bounded working storage.
    Resource,
    /// A constant of the model is not an integer at the certificate's scale.
    Scale,
    /// The lowering cannot certify the set, or an allocation past a task's
    /// slot bound is reachable.
    Uncertified,
    /// The lowering refused for another reason.
    Refused(TaskAutomatonRefusal),
    /// The checker broke an invariant of its own.
    Fault(CheckerFault),
    /// The route stopped the exploration.
    Stopped(filament_exact::Stop),
    /// A canonical stop record stopped the exploration.
    Record(StopRecord),
}

impl From<ZoneError> for QuotientStop {
    fn from(error: ZoneError) -> Self {
        match error {
            ZoneError::Stopped(stop) => Self::Stopped(stop),
            _ => Self::Fault(CheckerFault::ZoneShape),
        }
    }
}

impl From<filament_exact::Stop> for QuotientStop {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<TaskAutomatonRefusal> for QuotientStop {
    fn from(refusal: TaskAutomatonRefusal) -> Self {
        match refusal {
            TaskAutomatonRefusal::Uncertified(_) => Self::Uncertified,
            other => Self::Refused(other),
        }
    }
}

impl From<SemanticStop> for QuotientStop {
    fn from(stop: SemanticStop) -> Self {
        match stop {
            SemanticStop::Work => Self::Work,
            SemanticStop::Allocation => Self::Resource,
            SemanticStop::Kernel(stop) => Self::Stopped(stop),
            SemanticStop::Stopped(record) => Self::Record(record),
            SemanticStop::SourceKey(_) => Self::Fault(CheckerFault::Automaton),
            SemanticStop::Automaton(refusal) => refusal.into(),
            SemanticStop::Plan(_) | SemanticStop::Key(_) => Self::Fault(CheckerFault::Automaton),
        }
    }
}

/// The identity of a recomputed edge: a source transition, or a finite
/// task-transition template.
#[derive(Clone, Debug)]
pub enum QuotientIdentity {
    /// A source transition that activates at most several tasks at once.
    Source(ModelTransition),
    /// A task-scheduler action or the activation of one task.
    Template(TaskTransitionTemplate),
}

impl QuotientIdentity {
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Source(left), Self::Source(right)) => same_source_transition(left, right),
            (Self::Template(left), Self::Template(right)) => left.same_identity(right),
            _ => false,
        }
    }

    /// Whether the certificate edge carries this identity.
    pub fn labels(&self, edge: &CertEdge) -> bool {
        match self {
            Self::Source(transition) => {
                edge.task_transition.is_none()
                    && edge
                        .transition
                        .as_ref()
                        .is_some_and(|own| same_source_transition(own, transition))
            }
            Self::Template(template) => {
                edge.transition.is_none()
                    && edge
                        .task_transition
                        .as_ref()
                        .is_some_and(|own| own.same_identity(template))
            }
        }
    }
}

/// One vertex of the closed quotient: a task product key and a refined
/// region.
#[derive(Debug)]
pub struct QuotientVertex {
    /// The task product state key octets.
    pub key: StateKey,
    /// The refined region, in FR-418's clock order.
    pub zone: Zone,
    /// Whether the control has taken a deadline miss.
    pub missed: bool,
}

/// A discrete edge of the quotient, by identity index.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct QuotientEdge {
    /// The source vertex.
    pub from: usize,
    /// The index of the edge's identity in [`TaskProductQuotient::identities`].
    pub identity: usize,
    /// The target vertex.
    pub to: usize,
    /// The index of the edge's clock effect in `TaskProductQuotient::effects`.
    pub effect: usize,
}

/// What one enabled alternative of an edge does to the clocks: the lower
/// bounds its guard imposes, the clocks it resets to a constant and the
/// clocks it assigns from another clock. A cycle advances time when a clock
/// is guarded above the value its last reset in the cycle gave it.
#[derive(Debug, Eq, PartialEq)]
pub struct EdgeEffect {
    /// `(clock, bound, strict)`: the guard requires `clock > bound` when
    /// strict, else `clock >= bound`.
    pub lowers: Vec<(usize, Integer, bool)>,
    /// `(clock, value)`: reset to a constant.
    pub resets: Vec<(usize, Integer)>,
    /// Clocks assigned from another clock, whose value the cycle test does
    /// not know.
    pub assigned: Vec<usize>,
}

/// One initial symbolic state and the regions it meets.
#[derive(Debug)]
pub struct QuotientInitial {
    /// The task product key.
    pub key: StateKey,
    /// The zone of the zero valuation held to its invariants.
    pub zone: Zone,
    /// The vertices of the regions the zone meets.
    pub vertices: Vec<usize>,
}

/// The checker's own closed refined-region quotient of a task automaton.
#[derive(Debug)]
pub struct TaskProductQuotient {
    /// The vertices, in discovery order.
    pub vertices: Vec<QuotientVertex>,
    /// The distinct edge identities.
    pub identities: Vec<QuotientIdentity>,
    /// The distinct clock effects of the discrete edges.
    pub effects: Vec<EdgeEffect>,
    /// The zero-delay edges.
    pub discrete: Vec<QuotientEdge>,
    /// The positive-delay edges, a vertex to a vertex of the same location.
    pub time: Vec<(usize, usize)>,
    /// The initial symbolic states that admit a valuation.
    pub initials: Vec<QuotientInitial>,
    /// The bounded subtractions of every reachable edge, once each.
    pub subtractions: Vec<TaskSubtraction>,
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

fn identity_of(edge: &TaskEdge) -> QuotientIdentity {
    match &edge.kind {
        EdgeKind::Source {
            transition,
            activations,
        } => match activations.as_slice() {
            [one] => QuotientIdentity::Template(template_of(one)),
            _ => QuotientIdentity::Source(transition.clone()),
        },
        EdgeKind::Scheduler(template) => QuotientIdentity::Template(template_of(template)),
    }
}

/// A location's time behaviour and edges, by key.
struct LocationData {
    info: LocationInfo,
    successors: Option<Successors>,
    /// Each immutable successor has one checker-derived discrete key,
    /// shared by all clock regions of this location.
    target_keys: RefCell<Vec<Option<StateKey>>>,
}

struct Explorer<'t, 's, 'a, 'c> {
    automaton: &'t TaskKernel<'t, 's, 'a>,
    scale: &'c Integer,
    work: &'c Work<'c>,
    dim: usize,
    ceilings: Vec<Integer>,
    diagonals: Vec<DiagonalPredicate>,
    cache: BTreeMap<StateKey, Rc<LocationData>>,
    locations: Vec<TaskLocation>,
    index: BTreeMap<(StateKey, Zone), usize>,
    quotient: TaskProductQuotient,
}

type Explored<T> = Result<T, QuotientStop>;

/// The scaled ceilings and refined-region diagonals of `automaton`.
fn region_parameters(
    automaton: &TaskKernel<'_, '_, '_>,
    scale: &Integer,
) -> Explored<(Vec<Integer>, Vec<DiagonalPredicate>)> {
    let mut ceilings = Vec::new();
    for clock in automaton.clocks() {
        automaton.spend(clock.name.len().saturating_add(1))?;
        ceilings
            .push(scaled(&clock.ceiling, scale, automaton.route())?.ok_or(QuotientStop::Scale)?);
    }
    let mut diagonals = Vec::new();
    for diagonal in automaton.diagonals()? {
        automaton.spend(1)?;
        diagonals.push(DiagonalPredicate {
            left: diagonal.left,
            right: diagonal.right,
            value: scaled(&diagonal.constant, scale, automaton.route())?
                .ok_or(QuotientStop::Scale)?,
            // `x - y > c` is the negation of `x - y <= c`, and `>=` of `<`.
            strict: !diagonal.strict,
        });
    }
    Ok((ceilings, diagonals))
}

/// Select the DBM operation from the admitted clock indices in checker code.
fn task_atom_is_diagonal(atom: &ClockAtom) -> bool {
    atom.left != 0 && atom.right != 0
}

/// Apply the checker-selected operation without changing the native DBM refusal.
fn constrain_task_atom(
    zone: &mut Zone,
    atom: &ClockAtom,
    bound: &Integer,
    exec: &(impl exact_ops::Route + ?Sized),
) -> Result<(), ZoneError> {
    if task_atom_is_diagonal(atom) {
        zone.constrain_diagonal(atom.left, atom.right, bound, atom.strict, exec)
    } else {
        zone.constrain(atom.left, atom.right, bound, atom.strict, exec)
    }
}

impl Explorer<'_, '_, '_, '_> {
    fn sc(&self, value: &Rational) -> Explored<Integer> {
        scaled(value, self.scale, self.work.exec)?.ok_or(QuotientStop::Scale)
    }

    fn atoms(&self, zone: &mut Zone, atoms: &[ClockAtom]) -> Explored<()> {
        for atom in atoms {
            let bound = self.sc(&atom.bound)?;
            constrain_task_atom(zone, atom, &bound, self.work.exec)?;
        }
        Ok(())
    }

    fn regions(&self, zone: &Zone) -> Explored<Vec<Zone>> {
        if zone.is_empty() {
            return Ok(Vec::new());
        }
        zone.region_normalize_stepped(
            &self.ceilings,
            &self.diagonals,
            &mut || self.work.visit(),
            self.work.exec,
        )?
        .ok_or(QuotientStop::Work)
    }

    #[implements("FR-249-AC-3")]
    fn data(&mut self, location: &TaskLocation) -> Explored<(StateKey, Rc<LocationData>)> {
        let key = self.automaton.cached_product_key(location)?;
        let data = self.data_with_key(location, &key)?;
        Ok((key, data))
    }

    #[implements("FR-249-AC-3")]
    fn data_with_key(
        &mut self,
        location: &TaskLocation,
        key: &StateKey,
    ) -> Explored<Rc<LocationData>> {
        if let Some(data) = self.cache.get(key) {
            return Ok(Rc::clone(data));
        }
        let (info, successors) = self.automaton.location_data(location)?;
        let target_keys = semantic::funding::filled_with(
            self.work,
            successors.as_ref().map_or(0, |next| next.edges.len()),
            || None,
        )?;
        let data = Rc::new(LocationData {
            info,
            successors,
            target_keys: RefCell::new(target_keys),
        });
        self.cache.insert(key.clone(), Rc::clone(&data));
        Ok(data)
    }

    fn vertex(
        &mut self,
        location: &TaskLocation,
        key: &StateKey,
        zone: Zone,
    ) -> Explored<(usize, bool)> {
        let entry = (key.clone(), zone);
        if let Some(&found) = self.index.get(&entry) {
            return Ok((found, false));
        }
        let id = self.quotient.vertices.len();
        self.quotient.vertices.push(QuotientVertex {
            key: key.clone(),
            zone: entry.1.copy(self.work.exec)?,
            missed: location.control().missed,
        });
        self.locations.push(location.clone());
        self.index.insert(entry, id);
        Ok((id, true))
    }

    fn identity(&mut self, identity: QuotientIdentity) -> usize {
        match self
            .quotient
            .identities
            .iter()
            .position(|known| known.same(&identity))
        {
            Some(found) => found,
            None => {
                self.quotient.identities.push(identity);
                self.quotient.identities.len() - 1
            }
        }
    }

    fn pin_dead(&self, zone: &mut Zone, info: &LocationInfo) -> Explored<()> {
        let zero = Integer::zero();
        for (clock, live) in info.live[..self.dim].iter().enumerate().skip(1) {
            if !live {
                zone.reset(clock, &zero, self.work.exec)?;
            }
        }
        Ok(())
    }

    fn initial(&mut self) -> Explored<VecDeque<usize>> {
        let mut queue = VecDeque::new();
        for (location, valuation) in self.automaton.initial()? {
            if !self.work.visit() {
                return Err(QuotientStop::Work);
            }
            let (key, data) = self.data(&location)?;
            let mut zone = Zone::zero(self.dim, self.work.exec)?;
            for (clock, entry) in valuation.iter().enumerate().skip(1) {
                let value = self.sc(entry)?;
                if !value.is_zero() {
                    zone.reset(clock, &value, self.work.exec)?;
                }
            }
            self.atoms(&mut zone, &data.info.invariant)?;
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
            self.quotient.initials.push(QuotientInitial {
                key,
                zone,
                vertices,
            });
        }
        Ok(queue)
    }

    fn expand(&mut self, at: usize, queue: &mut VecDeque<usize>) -> Explored<()> {
        if !self.work.visit() {
            return Err(QuotientStop::Work);
        }
        let location = self.locations[at].clone();
        let zone = self.quotient.vertices[at].zone.copy(self.work.exec)?;
        let key = self.quotient.vertices[at].key.clone();
        let data = self.data_with_key(&location, &key)?;
        let Some(successors) = &data.successors else {
            return Ok(());
        };
        self.delays(at, &location, &key, &zone, &data.info, queue)?;
        for (edge_position, edge) in successors.edges.iter().enumerate() {
            let identity = self.identity(identity_of(edge));
            for alternative in edge.guard.alternatives() {
                if !self.work.visit() {
                    return Err(QuotientStop::Work);
                }
                let mut post = zone.copy(self.work.exec)?;
                self.atoms(&mut post, alternative)?;
                for subtraction in &edge.subtractions {
                    if post.is_empty() {
                        break;
                    }
                    let amount = self.sc(&subtraction.amount)?;
                    let ceiling = self.sc(&subtraction.ceiling)?;
                    // FR-418: the subtraction of `c` from `x` is proved
                    // guarded by `c <= x <= M_x`; a valuation outside that
                    // range has no completion successor, which the
                    // exploration would otherwise drop silently.
                    if !within_range(&post, subtraction.clock, &amount, &ceiling, self.work.exec)? {
                        return Err(QuotientStop::Uncertified);
                    }
                    post.subtract_bounded(subtraction.clock, &amount, &ceiling, self.work.exec)?;
                }
                if post.is_empty() {
                    continue;
                }
                self.rows(edge)?;
                let carries: Vec<(usize, usize)> = edge
                    .carries
                    .iter()
                    .map(|carry| (carry.to, carry.from))
                    .collect();
                let mut resets = Vec::new();
                for reset in &edge.resets {
                    resets.push((reset.clock, self.sc(&reset.value)?));
                }
                let effect = self.effect(alternative, &carries, &resets)?;
                post.assign_clocks(&carries, &resets, self.work.exec)?;
                let known_key = data.target_keys.borrow()[edge_position].clone();
                let target_key = match known_key {
                    Some(key) => key,
                    None => {
                        let key = self.automaton.cached_product_key(&edge.target)?;
                        data.target_keys.borrow_mut()[edge_position] = Some(key.clone());
                        key
                    }
                };
                let target = self.data_with_key(&edge.target, &target_key)?;
                let zero = Integer::zero();
                for (clock, live) in target.info.live[..self.dim].iter().enumerate().skip(1) {
                    if !live {
                        post.reset(clock, &zero, self.work.exec)?;
                    }
                }
                self.atoms(&mut post, &target.info.invariant)?;
                for region in self.regions(&post)? {
                    let (to, new) = self.vertex(&edge.target, &target_key, region)?;
                    if new {
                        queue.push_back(to);
                    }
                    self.quotient.discrete.push(QuotientEdge {
                        from: at,
                        identity,
                        to,
                        effect,
                    });
                }
            }
        }
        for overflow in &successors.overflows {
            for alternative in overflow.guard.alternatives() {
                let mut post = zone.copy(self.work.exec)?;
                self.atoms(&mut post, alternative)?;
                if !post.is_empty() {
                    return Err(QuotientStop::Uncertified);
                }
            }
        }
        Ok(())
    }

    /// The index of the clock effect of one enabled alternative.
    fn effect(
        &mut self,
        alternative: &[ClockAtom],
        carries: &[(usize, usize)],
        resets: &[(usize, Integer)],
    ) -> Explored<usize> {
        let mut lowers = Vec::new();
        for atom in alternative {
            // `x >= c` is `0 - x <= -c`.
            if atom.left == 0 && atom.right != 0 {
                lowers.push((
                    atom.right,
                    crate::certificate::exact_ops::integer(
                        IntegerArithmetic::Negate(&self.sc(&atom.bound)?),
                        self.work.exec,
                    )?,
                    atom.strict,
                ));
            }
        }
        let effect = EdgeEffect {
            lowers,
            resets: {
                let mut copied = Vec::new();
                exact_ops::growth(&mut copied, resets.len(), self.work.exec)?;
                for (clock, value) in resets {
                    copied.push((*clock, exact_ops::copy_integer(value, self.work.exec)?));
                }
                copied
            },
            assigned: carries.iter().map(|(to, _)| *to).collect(),
        };
        if let Some(found) = self.quotient.effects.iter().position(|own| own == &effect) {
            return Ok(found);
        }
        self.quotient.effects.push(effect);
        Ok(self.quotient.effects.len() - 1)
    }

    /// The bounded subtractions of an enabled edge, once each.
    fn rows(&mut self, edge: &TaskEdge) -> Explored<()> {
        for subtraction in &edge.subtractions {
            if !self.work.visit() {
                return Err(QuotientStop::Work);
            }
            let row = TaskSubtraction {
                transition: template_of(&subtraction.template),
                clock: self.automaton.clocks()[subtraction.clock - 1].name.clone(),
                constant: self.sc(&subtraction.amount)?,
            };
            let known = self.quotient.subtractions.iter().any(|own| {
                own.clock == row.clock
                    && own.constant == row.constant
                    && own.transition.same_identity(&row.transition)
            });
            if !known {
                self.quotient.subtractions.push(row);
            }
        }
        Ok(())
    }

    /// The positive-delay edges of the region at `at`: no delay from the part
    /// of it where a scheduler action is enabled or the source blocks time.
    fn delays(
        &mut self,
        at: usize,
        location: &TaskLocation,
        key: &StateKey,
        zone: &Zone,
        info: &LocationInfo,
        queue: &mut VecDeque<usize>,
    ) -> Explored<()> {
        if info.time_stopped {
            return Ok(());
        }
        let mut free = Vec::new();
        exact_ops::growth(&mut free, 1, self.work.exec)?;
        free.push(zone.copy(self.work.exec)?);
        for alternative in info.urgent.alternatives() {
            let mut urgent = Zone::universe(self.dim, self.work.exec)?;
            self.atoms(&mut urgent, alternative)?;
            if urgent.is_empty() {
                continue;
            }
            let mut rest = Vec::new();
            for piece in &free {
                if !self.work.visit() {
                    return Err(QuotientStop::Work);
                }
                rest.extend(piece.minus(&urgent, self.work.exec)?);
            }
            free = rest;
        }
        free.retain(|piece| !piece.is_empty());
        if free.is_empty() {
            return Ok(());
        }
        for piece in &free {
            let mut later = piece.copy(self.work.exec)?;
            later.up();
            self.pin_dead(&mut later, info)?;
            self.atoms(&mut later, &info.invariant)?;
            for region in self.regions(&later)? {
                if &region == zone {
                    continue;
                }
                let (to, new) = self.vertex(location, key, region)?;
                if new {
                    queue.push_back(to);
                }
                self.quotient.time.push((at, to));
            }
        }
        // A region whose every live clock is saturated lets time pass
        // without leaving it.
        let mut saturated = true;
        for clock in 1..self.dim {
            if !info.live[clock] {
                continue;
            }
            let mut within = zone.copy(self.work.exec)?;
            within.constrain(clock, 0, &self.ceilings[clock - 1], false, self.work.exec)?;
            if !within.is_empty() {
                saturated = false;
                break;
            }
        }
        if saturated {
            self.quotient.time.push((at, at));
        }
        Ok(())
    }
}

/// Explores `automaton` into its closed refined-region quotient under the
/// caller's existing work count. Constants are read at `scale`.
///
/// # Errors
///
/// [`QuotientStop`] when the work limit or a cancel stops it, a constant is
/// not exact at `scale`, the set cannot be certified, or a lowering step is
/// refused.
fn explore(
    automaton: &TaskKernel<'_, '_, '_>,
    scale: &Integer,
    work: &Work<'_>,
) -> Explored<TaskProductQuotient> {
    automaton.certification()?;
    let (ceilings, diagonals) = region_parameters(automaton, scale)?;
    let mut explorer = Explorer {
        automaton,
        scale,
        work,
        dim: automaton.clocks().len() + 1,
        ceilings,
        diagonals,
        cache: BTreeMap::new(),
        locations: Vec::new(),
        index: BTreeMap::new(),
        quotient: TaskProductQuotient {
            vertices: Vec::new(),
            identities: Vec::new(),
            effects: Vec::new(),
            discrete: Vec::new(),
            time: Vec::new(),
            initials: Vec::new(),
            subtractions: Vec::new(),
        },
    };
    let mut queue = explorer.initial()?;
    while let Some(at) = queue.pop_front() {
        explorer.expand(at, &mut queue)?;
    }
    let mut quotient = explorer.quotient;
    semantic::funding::sort(work, &mut quotient.discrete, Ord::cmp)?;
    semantic::funding::spend(work, quotient.discrete.len())?;
    quotient.discrete.dedup();
    semantic::funding::sort(work, &mut quotient.time, Ord::cmp)?;
    semantic::funding::spend(work, quotient.time.len())?;
    quotient.time.dedup();
    Ok(quotient)
}

fn unchecked<T, O>() -> Step<T, O> {
    Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
        IncompleteCause::CertificateUnchecked,
    )))
}

/// The ceilings and diagonals the checker recompiles for `automaton`.
fn expected_clock_metadata(
    automaton: &TaskKernel<'_, '_, '_>,
    scale: &Integer,
) -> Explored<(Vec<TaskClockCeiling>, Vec<TaskDiagonalConstraint>)> {
    let mut ceilings = Vec::new();
    for clock in automaton.clocks() {
        automaton.spend(clock.name.len().saturating_add(1))?;
        if matches!(clock.role, ClockRole::Task(_)) {
            ceilings.push(TaskClockCeiling {
                clock: clock.name.clone(),
                maximum: scaled(&clock.ceiling, scale, automaton.route())?
                    .ok_or(QuotientStop::Scale)?,
            });
        }
    }
    let name = |index: usize| automaton.clocks()[index - 1].name.clone();
    let mut diagonals = Vec::new();
    for diagonal in automaton.diagonals()? {
        automaton.spend(1)?;
        diagonals.push(TaskDiagonalConstraint {
            left: name(diagonal.left),
            operator: if diagonal.strict {
                TaskDiagonalOperator::Greater
            } else {
                TaskDiagonalOperator::GreaterOrEqual
            },
            right: name(diagonal.right),
            constant: scaled(&diagonal.constant, scale, automaton.route())?
                .ok_or(QuotientStop::Scale)?,
        });
    }
    Ok((ceilings, diagonals))
}

fn quotient_halt<O>(stop: QuotientStop, work: &Work<'_>) -> Halt<O> {
    match stop {
        QuotientStop::Work => work.stop(),
        QuotientStop::Resource => Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::ResourceExhausted,
        )),
        QuotientStop::Scale => Halt::Verdict(ZoneCertificateVerdict::Rejected(
            super::CertificateRejection {
                rule: CertificateRule::Malformed,
                at: CertificateLocus::CertificateMember(CertificateMember::Scale),
            },
        )),
        QuotientStop::Uncertified => Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::CertificateUnchecked,
        )),
        QuotientStop::Refused(_) => super::fault(CheckerFault::Automaton),
        QuotientStop::Fault(kind) => super::fault(kind),
        QuotientStop::Stopped(stop) => Halt::Kernel(stop),
        QuotientStop::Record(record) => {
            Halt::from(fsl_eval::simulation::ExpansionFailure::Stopped(record))
        }
    }
}

/// Whether every valuation of `zone` has `amount <= clock <= ceiling`, the
/// range a bounded subtraction is proved over; `subtract_bounded` would
/// otherwise clip a valuation outside it away without a successor.
fn within_range(
    zone: &Zone,
    clock: usize,
    amount: &Integer,
    ceiling: &Integer,
    exec: &(impl exact_ops::Route + ?Sized),
) -> Result<bool, ZoneError> {
    let mut range = zone.copy(exec)?;
    let below = crate::certificate::exact_ops::integer(IntegerArithmetic::Negate(amount), exec)?;
    range.constrain(0, clock, &below, false, exec)?;
    range.constrain(clock, 0, ceiling, false, exec)?;
    range.includes(zone)
}

/// `max_certificate_edges` and `max_certificate_bytes`, as the ordinary reader
/// applies them before it reads anything.
fn budgets<O>(
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    exec: &(impl exact_ops::Route + ?Sized),
) -> Step<(), O> {
    let stop = |limit: ModelCheckLimit, value: u64| -> Step<(), O> {
        Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::Stopped {
                stop: Box::new(limit.stop_record(value, None)),
            },
        )))
    };
    let edges = u64::try_from(certificate.edges.len()).unwrap_or(u64::MAX);
    if edges > limits.max_certificate_edges {
        return stop(
            ModelCheckLimit::CertificateMaxEdges,
            limits.max_certificate_edges,
        );
    }
    if super::certificate_bytes(certificate, exec)? > limits.max_certificate_bytes {
        return stop(
            ModelCheckLimit::CertificateMaxBytes,
            limits.max_certificate_bytes,
        );
    }
    Ok(())
}

/// The certificate's own shape: members the task-product form carries, and
/// indices within them.
fn shape<O>(certificate: &ZoneCertificate<O>, dim: usize) -> Step<(), O> {
    if certificate.scale <= Integer::zero() {
        return malformed(CertificateMember::Scale);
    }
    if !certificate.lu_bounds.lower.is_empty() || !certificate.lu_bounds.upper.is_empty() {
        return malformed(CertificateMember::Bounds);
    }
    if certificate.initials.is_empty() {
        return malformed(CertificateMember::Initials);
    }
    let nodes = certificate.nodes.len();
    let edges = certificate.edges.len();
    if certificate.initials.iter().any(|&node| node >= nodes)
        || certificate.state_graph.is_some()
        || certificate.refinement.is_some()
        || certificate.nodes.iter().any(|node| {
            node.zone.dim() != dim || node.automaton_state != 0 || node.product.is_some()
        })
    {
        return malformed(CertificateMember::Nodes);
    }
    if certificate.components.is_some() {
        return malformed(CertificateMember::Components);
    }
    if certificate.divergence.is_some() {
        return malformed(CertificateMember::Divergence);
    }
    if certificate.non_zeno.is_some() {
        return reject(
            CertificateRule::NonZenoMismatch,
            CertificateLocus::NonZenoMember,
        );
    }
    if certificate.edges.iter().any(|edge| {
        edge.from >= nodes
            || edge.to >= nodes
            || edge.transition.is_some() == edge.task_transition.is_some()
            || edge.part.is_some()
            || edge.horizon.is_some()
            || edge.silent.is_some()
    }) {
        return malformed(CertificateMember::Edges);
    }
    let Some(admitted) = &certificate.admitted else {
        return malformed(CertificateMember::Admitted);
    };
    let target_ok = match &admitted.target {
        DivergentTarget::Quiescent(node) | DivergentTarget::Terminal(node) => *node < nodes,
        DivergentTarget::Cycle(cycle) => cycle.iter().all(|&edge| edge < edges),
    };
    if admitted.start >= nodes || admitted.path.iter().any(|&edge| edge >= edges) || !target_ok {
        return malformed(CertificateMember::Edges);
    }
    Ok(())
}

/// The static part of the `task_product` member against its recompilation.
#[ix_trace_rs::string_edge]
fn compare_member<O>(
    automaton: &TaskKernel<'_, '_, '_>,
    certificate: &ZoneCertificate<O>,
    work: &Work<'_>,
) -> Step<(), O> {
    let Some(member) = &certificate.task_product else {
        return malformed(CertificateMember::TaskProduct);
    };
    let plan = automaton.plan();
    let rows = semantic::queue_bounds(plan, work).map_err(|stop| semantic_halt(stop, work))?;
    let cap = rows
        .iter()
        .try_fold(0_u64, |sum, row| sum.checked_add(row.max_jobs));
    let (ceilings, diagonals) = expected_clock_metadata(automaton, &certificate.scale)
        .map_err(|stop| quotient_halt(stop, work))?;
    semantic::funding::spend(work, rows.len()).map_err(|stop| semantic_halt(stop, work))?;
    let fixed = rows.iter().all(|row| row.work_lower == row.work_upper);
    let matches = member.abstraction == TaskProductCertificate::ABSTRACTION
        && rows == member.queue_bounds
        && fixed
        && member.time_progress.method == TaskClosureMethod::ClosedFiniteProduct
        && member.time_progress.closure == TaskClosureEvidence::RecomputeAllReachableSuccessors
        && Some(member.time_progress.live_job_cap) == cap
        && member.clock_ceilings == ceilings
        && member.diagonal_constraints == diagonals;
    if matches {
        Ok(())
    } else {
        malformed(CertificateMember::TaskProduct)
    }
}

/// The certificate's own subtraction table against the reachable one.
fn compare_subtractions<O>(
    certificate: &ZoneCertificate<O>,
    quotient: &TaskProductQuotient,
    work: &Work<'_>,
) -> Step<(), O> {
    let Some(member) = &certificate.task_product else {
        return malformed(CertificateMember::TaskProduct);
    };
    let listed = &member.subtractions;
    let same = |left: &TaskSubtraction, right: &TaskSubtraction| {
        left.clock == right.clock
            && left.constant == right.constant
            && left.transition.same_identity(&right.transition)
    };
    let covered = |from: &[TaskSubtraction], other: &[TaskSubtraction]| -> Step<bool, O> {
        for row in from {
            if !work.visit() {
                return Err(work.stop());
            }
            if !other.iter().any(|own| same(row, own)) {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let equal = listed.len() == quotient.subtractions.len()
        && covered(listed, &quotient.subtractions)?
        && covered(&quotient.subtractions, listed)?;
    if equal {
        Ok(())
    } else {
        malformed(CertificateMember::TaskProduct)
    }
}

/// FSpec FR-418: checks a fixed-work task-product certificate over
/// `automaton`, the checker's own lowering of the claim `identity` named.
#[implements("FR-249-AC-1")]
fn check<O: Clone + Eq>(
    automaton: &TaskKernel<'_, '_, '_>,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    work: &Work<'_>,
    snapshot: &mut Option<TaskProductQuotient>,
) -> Step<(), O> {
    automaton
        .certification()
        .map_err(|stop| semantic_halt(stop, work))?;
    budgets(certificate, limits, work.exec)?;
    let dim = automaton.clocks().len() + 1;
    shape(certificate, dim)?;
    compare_member(automaton, certificate, work)?;
    let quotient =
        explore(automaton, &certificate.scale, work).map_err(|stop| quotient_halt(stop, work))?;
    compare_subtractions(certificate, &quotient, work)?;
    let (ceilings, diagonals) = region_parameters(automaton, &certificate.scale)
        .map_err(|stop| quotient_halt(stop, work))?;
    let mut matcher = Matcher {
        certificate,
        quotient: &quotient,
        work,
        ceilings,
        diagonals,
        shapes: semantic::funding::filled(work, certificate.nodes.len(), None)
            .map_err(|stop| semantic_halt(stop, work))?,
        leaving: semantic::funding::filled(work, certificate.nodes.len(), Vec::new())
            .map_err(|stop| semantic_halt(stop, work))?,
        used: semantic::funding::filled(work, certificate.edges.len(), false)
            .map_err(|stop| semantic_halt(stop, work))?,
        pairs: BTreeSet::new(),
        initial_nodes: Vec::new(),
    };
    for (index, edge) in certificate.edges.iter().enumerate() {
        semantic::funding::push(work, &mut matcher.leaving[edge.from], index)
            .map_err(|stop| semantic_halt(stop, work))?;
    }
    matcher.assign()?;
    matcher.canonical()?;
    let into = quotient_graph(&quotient, work)?;
    matcher.locked(&into)?;
    matcher.admitted(&into)?;
    drop(matcher);
    *snapshot = Some(quotient);
    Ok(())
}

struct Matcher<'q, 'c, O> {
    certificate: &'c ZoneCertificate<O>,
    quotient: &'q TaskProductQuotient,
    work: &'q Work<'q>,
    ceilings: Vec<Integer>,
    diagonals: Vec<DiagonalPredicate>,
    /// Whether the node's zone is established as a union of whole regions.
    shapes: Vec<Option<TargetShape>>,
    leaving: Vec<Vec<usize>>,
    used: Vec<bool>,
    /// The `(node, vertex)` pairs the certificate's edges assign.
    pairs: BTreeSet<(usize, usize)>,
    /// The node and vertices of each initial state's regions.
    initial_nodes: Vec<(usize, Vec<usize>)>,
}

impl<O: Clone + Eq> Matcher<'_, '_, O> {
    fn spend(&self) -> Step<(), O> {
        if self.work.visit() {
            Ok(())
        } else {
            Err(self.work.stop())
        }
    }

    /// Whether `node`'s zone is a union of whole refined regions, which the
    /// checker establishes by walking the regions it meets; a node that is
    /// not one is malformed.
    fn shape_of(&mut self, node: usize) -> Step<TargetShape, O> {
        if let Some(shape) = self.shapes[node] {
            return Ok(shape);
        }
        let zone = &self.certificate.nodes[node].zone;
        let coverage = zone.region_covers(
            zone,
            &self.ceilings,
            &self.diagonals,
            TargetShape::Arbitrary,
            &mut || self.work.visit(),
            self.work.exec,
        )?;
        match coverage {
            Coverage::Covered => {
                self.shapes[node] = Some(TargetShape::UnionOfRegions);
                Ok(TargetShape::UnionOfRegions)
            }
            Coverage::NotCovered => malformed(CertificateMember::Nodes),
            Coverage::Exhausted => Err(self.work.stop()),
        }
    }

    /// Whether `zone` closed under the refined-region relation lies in
    /// `node`'s zone.
    fn covers(&mut self, zone: &Zone, node: usize) -> Step<bool, O> {
        let shape = self.shape_of(node)?;
        let coverage = zone.region_covers(
            &self.certificate.nodes[node].zone,
            &self.ceilings,
            &self.diagonals,
            shape,
            &mut || self.work.visit(),
            self.work.exec,
        )?;
        match coverage {
            Coverage::Covered => Ok(true),
            Coverage::NotCovered => Ok(false),
            Coverage::Exhausted => Err(self.work.stop()),
        }
    }

    fn missing<T>(&self, node: usize) -> Step<T, O> {
        reject(CertificateRule::SuccessorMissing, at_node(node))
    }

    /// Initial coverage, then the fixpoint of `(node, vertex)` pairs along
    /// the certificate's edges.
    fn assign(&mut self) -> Step<(), O> {
        let mut out: Vec<Vec<(usize, usize)>> = vec![Vec::new(); self.quotient.vertices.len()];
        for edge in &self.quotient.discrete {
            out[edge.from].push((edge.identity, edge.to));
        }
        let mut delay: Vec<Vec<usize>> = vec![Vec::new(); self.quotient.vertices.len()];
        for &(from, to) in &self.quotient.time {
            delay[from].push(to);
        }
        let initials = &self.quotient.initials;
        if self.certificate.initials.len() > initials.len() {
            return malformed(CertificateMember::Initials);
        }
        let mut queue = VecDeque::new();
        for (position, initial) in initials.iter().enumerate() {
            self.spend()?;
            let missing = || {
                reject(
                    CertificateRule::InitialMissing,
                    CertificateLocus::ModelState(initial.key.clone()),
                )
            };
            let Some(&node) = self.certificate.initials.get(position) else {
                return missing();
            };
            if self.certificate.nodes[node].state_key != initial.key
                || !self.covers(&initial.zone, node)?
            {
                return missing();
            }
            self.initial_nodes.push((node, initial.vertices.clone()));
            for &vertex in &initial.vertices {
                if self.pairs.insert((node, vertex)) {
                    queue.push_back((node, vertex));
                }
            }
        }
        while let Some((node, vertex)) = queue.pop_front() {
            self.spend()?;
            let here = &self.quotient.vertices[vertex];
            if here.missed {
                if self.certificate.nodes[node].locked {
                    return unchecked();
                }
                return reject(CertificateRule::BadState, at_node(node));
            }
            for &next in &delay[vertex] {
                self.spend()?;
                let zone = &self.quotient.vertices[next].zone;
                if !self.covers(zone, node)? {
                    return self.missing(node);
                }
                if self.pairs.insert((node, next)) {
                    queue.push_back((node, next));
                }
            }
            for &(identity, next) in &out[vertex] {
                self.spend()?;
                let successor = &self.quotient.vertices[next];
                let mut hit = None;
                for position in 0..self.leaving[node].len() {
                    self.spend()?;
                    let index = self.leaving[node][position];
                    let edge = &self.certificate.edges[index];
                    let target = edge.to;
                    if self.quotient.identities[identity].labels(edge)
                        && self.certificate.nodes[target].state_key == successor.key
                        && self.covers(&successor.zone, target)?
                    {
                        hit = Some((index, target));
                        break;
                    }
                }
                let Some((edge, target)) = hit else {
                    return self.missing(node);
                };
                self.used[edge] = true;
                if self.pairs.insert((target, next)) {
                    queue.push_back((target, next));
                }
            }
        }
        Ok(())
    }

    /// The certificate holds exactly the reachable closure.
    fn canonical(&self) -> Step<(), O> {
        let reached: BTreeSet<usize> = self.pairs.iter().map(|&(node, _)| node).collect();
        if let Some(node) = (0..self.certificate.nodes.len()).find(|node| !reached.contains(node)) {
            return reject(CertificateRule::UnreachedNode, at_node(node));
        }
        if let Some(edge) = self.used.iter().position(|used| !used) {
            return reject(CertificateRule::ExtraEdge, at_edge(edge));
        }
        Ok(())
    }

    /// A `locked` node must have no time-divergent continuation. Divergence
    /// here is over-approximated by a quotient cycle through a positive
    /// delay (a Zeno cycle counts), which can only reject more: it is sound
    /// for this direction and never decides an acceptance.
    fn locked(&self, into: &Divergence) -> Step<(), O> {
        for &(node, vertex) in &self.pairs {
            self.spend()?;
            if self.certificate.nodes[node].locked && into.reaches[vertex] {
                return reject(CertificateRule::BadState, at_node(node));
            }
        }
        Ok(())
    }

    /// The vertices of `now` and every vertex a run of delays reaches.
    fn close(&self, into: &Divergence, now: &BTreeSet<usize>) -> Step<BTreeSet<usize>, O> {
        let mut all = now.clone();
        let mut stack: Vec<usize> = now.iter().copied().collect();
        while let Some(vertex) = stack.pop() {
            for &next in &into.delay[vertex] {
                self.spend()?;
                if all.insert(next) {
                    stack.push(next);
                }
            }
        }
        Ok(all)
    }

    /// The quotient edges out of `vertex` that the certificate edge `index`
    /// labels and whose pair the certificate holds.
    fn taken<'s>(
        &'s self,
        into: &'s Divergence,
        vertex: usize,
        index: usize,
    ) -> impl Iterator<Item = &'s QuotientEdge> + 's {
        let edge = &self.certificate.edges[index];
        into.by_from[vertex]
            .iter()
            .map(|&position| &self.quotient.discrete[position])
            .filter(move |step| {
                self.quotient.identities[step.identity].labels(edge)
                    && self.pairs.contains(&(edge.to, step.to))
            })
    }

    /// The TD-6 witness, replayed on the quotient.
    fn admitted(&self, into: &Divergence) -> Step<(), O> {
        let Some(witness) = &self.certificate.admitted else {
            return malformed(CertificateMember::Admitted);
        };
        let fails = |node: usize| reject(CertificateRule::WitnessFails, at_node(node));
        let mut at = witness.start;
        let mut now: BTreeSet<usize> = self
            .initial_nodes
            .iter()
            .filter(|(node, _)| *node == at)
            .flat_map(|(_, vertices)| vertices.iter().copied())
            .collect();
        if now.is_empty() {
            return fails(at);
        }
        for &index in &witness.path {
            let edge = &self.certificate.edges[index];
            if edge.from != at || !self.used[index] {
                return fails(at);
            }
            now = self.step(into, &now, index)?;
            at = edge.to;
            if now.is_empty() {
                return fails(at);
            }
        }
        let holds = match &witness.target {
            DivergentTarget::Quiescent(node) => {
                *node == at
                    && self
                        .close(into, &now)?
                        .iter()
                        .any(|&vertex| into.idles[vertex])
            }
            DivergentTarget::Terminal(_) => false,
            DivergentTarget::Cycle(cycle) => self.repeats(into, at, cycle, &now)?,
        };
        if holds {
            Ok(())
        } else {
            fails(at)
        }
    }

    /// The vertices after delay and then the certificate edge `index`.
    fn step(
        &self,
        into: &Divergence,
        now: &BTreeSet<usize>,
        index: usize,
    ) -> Step<BTreeSet<usize>, O> {
        let mut next = BTreeSet::new();
        for vertex in self.close(into, now)? {
            for step in self.taken(into, vertex, index) {
                self.spend()?;
                next.insert(step.to);
            }
        }
        Ok(next)
    }

    /// Whether `cycle` is a closed walk of the quotient through a vertex of
    /// `start` along which time advances by a fixed positive amount each
    /// round: a clock guarded above the value its last reset in the cycle
    /// gave it, so no Zeno cycle (a never-reset clock held open by an
    /// invariant while another is reset every round) passes.
    fn repeats(
        &self,
        into: &Divergence,
        at: usize,
        cycle: &[usize],
        start: &BTreeSet<usize>,
    ) -> Step<bool, O> {
        let edges = &self.certificate.edges;
        let chained = !cycle.is_empty()
            && edges[cycle[0]].from == at
            && cycle
                .windows(2)
                .all(|pair| edges[pair[0]].to == edges[pair[1]].from)
            && edges[cycle[cycle.len() - 1]].to == at
            && cycle.iter().all(|&index| self.used[index]);
        if !chained {
            return Ok(false);
        }
        for &vertex in &self.close(into, start)? {
            let mut effects = Vec::new();
            if self.walk(into, cycle, 0, vertex, vertex, &mut effects)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the rest of `cycle` from `position` closes at `origin` with an
    /// advancing sequence of clock effects.
    fn walk(
        &self,
        into: &Divergence,
        cycle: &[usize],
        position: usize,
        current: usize,
        origin: usize,
        effects: &mut Vec<usize>,
    ) -> Step<bool, O> {
        let along = AlongCycle {
            matcher: self,
            into,
            cycle,
        };
        walk_cycle(&along, cycle.len(), position, current, origin, effects)
    }

    /// Whether some edge of the cycle guards a clock `x >= b` (or `x > b`)
    /// with `b` above the value `r` of the last reset of `x` before it,
    /// going back around the cycle; an assignment from another clock, or no
    /// reset at all, proves nothing.
    fn advances(&self, effects: &[usize]) -> bool {
        let length = effects.len();
        let data = &self.quotient.effects;
        for (position, &effect) in effects.iter().enumerate() {
            for (clock, bound, _) in &data[effect].lowers {
                for back in 1..=length {
                    let earlier = &data[effects[(position + length - back) % length]];
                    if earlier.assigned.contains(clock) {
                        break;
                    }
                    if let Some((_, value)) = earlier
                        .resets
                        .iter()
                        .rev()
                        .find(|(reset, _)| reset == clock)
                    {
                        if bound > value {
                            return true;
                        }
                        break;
                    }
                }
            }
        }
        false
    }
}

/// What a walk around a cycle asks of the quotient it walks.
trait CycleSteps {
    /// Why the walk stopped early.
    type Halt;

    /// The vertices reached from `current` by delay.
    fn close(&self, current: usize) -> Result<BTreeSet<usize>, Self::Halt>;

    /// Count one step of work.
    fn spend(&self) -> Result<(), Self::Halt>;

    /// The `(effect, target)` of each step from `vertex` that takes the
    /// certificate edge at `position` of the cycle.
    fn steps(&self, vertex: usize, position: usize) -> Vec<(usize, usize)>;

    /// Whether the clock effects advance time round the cycle.
    fn advances(&self, effects: &[usize]) -> bool;
}

/// The cycle of a certificate walked over the quotient.
struct AlongCycle<'a, 'q, 'c, O> {
    matcher: &'a Matcher<'q, 'c, O>,
    into: &'a Divergence,
    cycle: &'a [usize],
}

impl<O: Clone + Eq> CycleSteps for AlongCycle<'_, '_, '_, O> {
    type Halt = Halt<O>;

    fn close(&self, current: usize) -> Result<BTreeSet<usize>, Halt<O>> {
        self.matcher.close(self.into, &BTreeSet::from([current]))
    }

    fn spend(&self) -> Result<(), Halt<O>> {
        self.matcher.spend()
    }

    fn steps(&self, vertex: usize, position: usize) -> Vec<(usize, usize)> {
        self.matcher
            .taken(self.into, vertex, self.cycle[position])
            .map(|step| (step.effect, step.to))
            .collect()
    }

    fn advances(&self, effects: &[usize]) -> bool {
        self.matcher.advances(effects)
    }
}

/// Whether the rest of a cycle of `length` edges from `position` closes at
/// `origin` with an advancing sequence of clock effects, found depth first
/// from a heap stack so a long cycle does not nest the native stack
/// (FR-356-AC-5).
#[implements("FR-356-AC-5")]
fn walk_cycle<S: CycleSteps>(
    quotient: &S,
    length: usize,
    position: usize,
    current: usize,
    origin: usize,
    effects: &mut Vec<usize>,
) -> Result<bool, S::Halt> {
    /// The vertices reached at one position of the cycle and the steps
    /// still to try from the vertex being taken.
    struct Level {
        position: usize,
        reached: std::collections::btree_set::IntoIter<usize>,
        steps: std::vec::IntoIter<(usize, usize)>,
    }
    let base = effects.len();
    let mut stack: Vec<Level> = Vec::new();
    let mut entering = Some((position, current));
    let found = loop {
        if let Some((position, current)) = entering.take() {
            let reached = quotient.close(current)?;
            if position == length {
                if reached.contains(&origin) && quotient.advances(effects) {
                    break true;
                }
                if stack.is_empty() {
                    break false;
                }
                effects.pop();
            } else {
                stack.push(Level {
                    position,
                    reached: reached.into_iter(),
                    steps: Vec::new().into_iter(),
                });
            }
        }
        let Some(level) = stack.last_mut() else {
            break false;
        };
        if let Some((effect, to)) = level.steps.next() {
            quotient.spend()?;
            effects.push(effect);
            entering = Some((level.position + 1, to));
        } else if let Some(vertex) = level.reached.next() {
            level.steps = quotient.steps(vertex, level.position).into_iter();
        } else {
            stack.pop();
            if stack.is_empty() {
                break false;
            }
            effects.pop();
        }
    };
    effects.truncate(base);
    Ok(found)
}

/// The quotient's time-divergence facts.
struct Divergence {
    /// Whether a vertex on a cycle through a positive delay is reachable
    /// from the vertex.
    reaches: Vec<bool>,
    /// Whether time can pass at the vertex forever without leaving it.
    idles: Vec<bool>,
    delay: Vec<Vec<usize>>,
    /// The positions in `TaskProductQuotient::discrete` of each vertex's
    /// outgoing edges.
    by_from: Vec<Vec<usize>>,
}

/// The strongly connected components of the quotient, and with them the
/// vertices from which a cycle through a positive delay is reachable.
#[implements("FR-249-AC-1")]
fn quotient_graph<O>(quotient: &TaskProductQuotient, work: &Work<'_>) -> Step<Divergence, O> {
    let spend = || {
        if work.visit() {
            Ok(())
        } else {
            Err(work.stop())
        }
    };
    let count = quotient.vertices.len();
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut from: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut delay: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut by_from: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (position, edge) in quotient.discrete.iter().enumerate() {
        spend()?;
        if edge.to >= count || edge.from >= count {
            return Err(fault(CheckerFault::Graph));
        }
        edges[edge.from].push(edge.to);
        from[edge.to].push(edge.from);
        by_from[edge.from].push(position);
    }
    for &(source, target) in &quotient.time {
        spend()?;
        if target >= count || source >= count {
            return Err(fault(CheckerFault::Graph));
        }
        edges[source].push(target);
        from[target].push(source);
        delay[source].push(target);
    }
    let found =
        crate::certificate::scc::ordered_components(&edges, &from, None, &mut |_| spend(), || {
            fault(CheckerFault::Graph)
        })?;
    let mut component = vec![usize::MAX; count];
    for (number, members) in found.iter().enumerate() {
        for &vertex in members {
            spend()?;
            component[vertex] = number;
        }
    }
    let mut cyclic = vec![false; found.len()];
    for &(source, target) in &quotient.time {
        spend()?;
        if component[source] == component[target] {
            cyclic[component[source]] = true;
        }
    }
    let mut reaches: Vec<bool> = component.iter().map(|&own| cyclic[own]).collect();
    let mut stack: Vec<usize> = (0..count).filter(|&vertex| reaches[vertex]).collect();
    while let Some(vertex) = stack.pop() {
        for &before in &from[vertex] {
            spend()?;
            if !reaches[before] {
                reaches[before] = true;
                stack.push(before);
            }
        }
    }
    let idles = (0..count)
        .map(|vertex| delay[vertex].contains(&vertex))
        .collect();
    Ok(Divergence {
        reaches,
        idles,
        delay,
        by_from,
    })
}

/// FSpec FR-418: the verdict for the schedulability claim `claim`, whose
/// task product is lowered over `timed` by the checker itself.
#[implements("FR-249-AC-1")]
pub(super) fn schedulability<'s, 'a, O: Clone + Eq>(
    timed: TimedSystem<'s, 'a>,
    claim: &CheckedScheduleClaim,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
    snapshot: &mut Option<TaskProductQuotient>,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<O>> {
    let lent = LentRoute::new(exec);
    let work = Work::new(limits.max_check_work, &lent);
    let checked = (|| -> Step<(), O> {
        budgets(certificate, limits, &lent)?;
        let plan =
            semantic::select(&timed, claim, &work).map_err(|stop| semantic_halt(stop, &work))?;
        let compared = lent
            .read(|ctx| timed.compared_constraints_with_budget(ctx))
            .map_err(|error| source_halt(error, &work))?;
        let maxima = semantic::source_maxima(&timed, &compared, &work)
            .map_err(|stop| semantic_halt(stop, &work))?;
        let automaton = TaskKernel::new(&timed, plan, &maxima, &work)
            .map_err(|stop| semantic_halt(stop, &work))?;
        check(&automaton, certificate, limits, &work, snapshot)
    })();
    match checked {
        Ok(()) => Ok(ZoneCertificateVerdict::Accepted),
        Err(halt) => super::settled(halt, &lent),
    }
}

/// Which check a schedulability certificate takes.
pub(super) enum Route {
    /// `closed-finite-product/v1`: [`schedulability`].
    FiniteProduct,
    /// `closed-no-release-product/v1`: the ordinary source check, with the
    /// release bindings (source operation names) none of which may be
    /// enabled at a reached node.
    NoRelease(Vec<String>),
    /// The member alone settles it.
    Verdict(ZoneCertificateVerdict),
}

/// FR-418: reads the `task_product` member's method and, for the no-release
/// closure, compares the member with its recomputation (ZC-27, ZC-29).
#[ix_trace_rs::string_edge]
pub(super) fn route<O>(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedScheduleClaim,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<Route, ZoneCertificateRefusal<O>> {
    let broken = || {
        Route::Verdict(ZoneCertificateVerdict::Rejected(
            super::CertificateRejection {
                rule: CertificateRule::Malformed,
                at: CertificateLocus::CertificateMember(CertificateMember::TaskProduct),
            },
        ))
    };
    let Some(member) = &certificate.task_product else {
        return Ok(broken());
    };
    match member.time_progress.method {
        TaskClosureMethod::ClosedFiniteProduct => Ok(Route::FiniteProduct),
        TaskClosureMethod::ClosedNoReleaseProduct => {
            let lent = LentRoute::new(exec);
            let work = Work::new(limits.max_check_work, &lent);
            let routed = (|| -> Step<Route, O> {
                budgets(certificate, limits, &lent)?;
                let plan = semantic::select(timed, claim, &work)
                    .map_err(|stop| semantic_halt(stop, &work))?;
                let rows = semantic::queue_bounds(&plan, &work)
                    .map_err(|stop| semantic_halt(stop, &work))?;
                let matches = member.abstraction == TaskProductCertificate::ABSTRACTION
                    && rows == member.queue_bounds
                    && !member.queue_bounds.is_empty()
                    && member.time_progress.live_job_cap == 0
                    && member.time_progress.closure
                        == TaskClosureEvidence::RecomputeAllSourceSuccessorsNoTaskRelease
                    && member.clock_ceilings.is_empty()
                    && member.diagonal_constraints.is_empty()
                    && member.subtractions.is_empty();
                if !matches {
                    return Ok(broken());
                }
                let mut operations = Vec::new();
                for release in &plan.releases {
                    semantic::funding::spend(&work, release.operation.len().saturating_add(1))
                        .map_err(|stop| semantic_halt(stop, &work))?;
                    semantic::funding::push(&work, &mut operations, release.operation.clone())
                        .map_err(|stop| semantic_halt(stop, &work))?;
                }
                Ok(Route::NoRelease(operations))
            })();
            match routed {
                Ok(route) => Ok(route),
                Err(halt) => super::settled(halt, &lent).map(Route::Verdict),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exec_fixture::Root;
    use fsl_foundation::stop_record::StopCause;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    #[trace("FR-249-AC-1")]
    #[test]
    fn a_storage_stop_ends_the_task_check_as_stopped_and_never_as_a_verdict() {
        let root = Root::new().with_retained_bytes(64);
        let mut context = root.ctx();
        let lent = LentRoute::new(&mut context);
        let work = Work::new(1_000, &lent);
        let mut values = Vec::<u64>::new();
        let refused = semantic::funding::reserve(&work, &mut values, 100);
        assert!(matches!(refused, Err(SemanticStop::Work)), "{refused:?}");
        let Halt::Verdict(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
            stop: record,
        })) = semantic_halt::<()>(SemanticStop::Work, &work)
        else {
            panic!("a storage stop is a stop, not a rejection or an acceptance");
        };
        assert_eq!(record.cause, StopCause::StorageLimit);
        assert_eq!(record.bound, Some(64));
    }

    #[test]
    #[trace("FR-249-AC-1", "FR-245-AC-4")]
    fn task_atom_reference_indices_choose_the_general_zone_operation() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        for (left, right) in [(0, 0), (0, 1), (1, 0)] {
            let bound = fixture_integer_value(2);
            let atom = ClockAtom {
                left,
                right,
                strict: false,
                bound: fsl_replay_base::test_support::fixture_boxed_rational(2, 1),
            };
            let mut actual = Zone::universe(3, &ctx).expect("fixture zone fits its context");
            assert!(!task_atom_is_diagonal(&atom));
            let mut expected = actual.copy(&ctx).expect("fixture zone can be copied");
            expected
                .constrain(left, right, &bound, false, &ctx)
                .unwrap();
            constrain_task_atom(&mut actual, &atom, &bound, &ctx)
                .expect("reference indices use constrain, not the diagonal-only operation");
            assert_eq!(actual, expected);
            assert!(matches!(
                Zone::universe(3, &ctx)
                    .expect("fixture zone fits its context")
                    .constrain_diagonal(left, right, &bound, false, &ctx),
                Err(ZoneError::NotDiagonal { .. })
            ));
        }
    }

    #[test]
    #[trace("FR-249-AC-1", "FR-245-AC-4")]
    fn task_atom_two_real_clocks_choose_the_diagonal_zone_operation() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        for (left, right) in [(1, 2), (2, 1)] {
            let bound = fixture_integer_value(2);
            let atom = ClockAtom {
                left,
                right,
                strict: true,
                bound: fsl_replay_base::test_support::fixture_boxed_rational(2, 1),
            };
            let mut actual = Zone::universe(3, &ctx).expect("fixture zone fits its context");
            assert!(task_atom_is_diagonal(&atom));
            let mut expected = actual.copy(&ctx).expect("fixture zone can be copied");
            expected
                .constrain_diagonal(left, right, &bound, true, &ctx)
                .unwrap();
            constrain_task_atom(&mut actual, &atom, &bound, &ctx)
                .expect("two distinct real clocks");
            assert_eq!(actual, expected);
        }
    }

    #[test]
    #[trace("FR-249-AC-1", "FR-245-AC-4")]
    fn task_atom_same_real_clock_keeps_the_diagonal_shape_refusal() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let bound = fixture_integer_value(2);
        let atom = ClockAtom {
            left: 1,
            right: 1,
            strict: false,
            bound: fsl_replay_base::test_support::fixture_boxed_rational(2, 1),
        };
        let mut zone = Zone::universe(3, &ctx).expect("fixture zone fits its context");
        assert!(task_atom_is_diagonal(&atom));
        let original = zone.copy(&ctx).expect("fixture zone can be copied");
        assert_eq!(
            constrain_task_atom(&mut zone, &atom, &bound, &ctx),
            Err(ZoneError::NotDiagonal { left: 1, right: 1 })
        );
        assert_eq!(zone, original);
        zone.constrain(1, 1, &bound, false, &ctx)
            .expect("general constraint would accept this different operation");
    }

    #[trace("FR-249-AC-1")]
    #[test]
    fn source_identity_allocation_retains_its_original_requested_bytes() {
        let root = crate::exec_fixture::Root::new();
        let mut context = root.ctx();
        let lent = LentRoute::new(&mut context);
        let work = Work::new(8, &lent);
        let stop: Halt<()> = source_halt(
            ModelKeyError::TransitionIdentity(
                filament_semantic_value::semantic_node::IdentityRefusal::Allocation {
                    requested: 43,
                },
            ),
            &work,
        );
        let Halt::Refusal(refusal) = stop else {
            panic!("native construction failure must remain a typed refusal");
        };
        assert_eq!(refusal.code(), fsl_foundation::Code::ResourceExhausted);
        assert!(matches!(
            refusal,
            ZoneCertificateRefusal::SourceKey(ModelKeyError::TransitionIdentity(
                filament_semantic_value::semantic_node::IdentityRefusal::Allocation {
                    requested: 43
                }
            ))
        ));
    }

    /// A one-clock zone `low <= x <= high`.
    fn between(low: i64, high: i64) -> Zone {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let mut zone = Zone::universe(2, &ctx).expect("fixture zone fits its context");
        zone.constrain(0, 1, &fixture_integer_value(i128::from(-low)), false, &ctx)
            .expect("lower");
        zone.constrain(1, 0, &fixture_integer_value(i128::from(high)), false, &ctx)
            .expect("upper");
        zone
    }

    /// FR-418: a bounded subtraction is proved over `c <= x <= M_x`; a zone
    /// reaching outside that range is not within it, so the exploration
    /// settles `Uncertified` instead of clipping the valuation away.
    /// A cycle of 100,000 edges walks on a 512 KiB stack, where the walk once
    /// recursed once per edge.
    #[trace("FR-356-AC-5", "TC-902")]
    #[test]
    fn a_long_cycle_walks_on_a_small_stack() {
        /// A chain: each step moves to the next vertex.
        struct Chain;
        impl CycleSteps for Chain {
            type Halt = ();
            fn close(&self, current: usize) -> Result<BTreeSet<usize>, ()> {
                Ok(BTreeSet::from([current]))
            }
            fn spend(&self) -> Result<(), ()> {
                Ok(())
            }
            fn steps(&self, vertex: usize, _position: usize) -> Vec<(usize, usize)> {
                vec![(0, vertex + 1)]
            }
            fn advances(&self, _effects: &[usize]) -> bool {
                true
            }
        }
        const LENGTH: usize = 100_000;
        let (closed, open) = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                (
                    walk_cycle(&Chain, LENGTH, 0, 0, LENGTH, &mut Vec::new()),
                    walk_cycle(&Chain, LENGTH, 0, 0, 0, &mut Vec::new()),
                )
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
        assert_eq!(closed, Ok(true));
        assert_eq!(open, Ok(false));
    }

    #[test]
    fn a_zone_outside_the_subtraction_range_is_not_within_it() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let (amount, ceiling) = (fixture_integer_value(2), fixture_integer_value(5));
        assert!(within_range(&between(2, 5), 1, &amount, &ceiling, &ctx).unwrap());
        assert!(within_range(&between(3, 4), 1, &amount, &ceiling, &ctx).unwrap());
        assert!(!within_range(&between(1, 4), 1, &amount, &ceiling, &ctx).unwrap());
        assert!(!within_range(&between(3, 6), 1, &amount, &ceiling, &ctx).unwrap());
        assert!(!within_range(
            &Zone::universe(2, &ctx).expect("fixture zone fits its context"),
            1,
            &amount,
            &ceiling,
            &ctx,
        )
        .unwrap());
    }
}
