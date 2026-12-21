// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer expansion of original region-corner positions and workload laws.
//!
//! The graph keeps actual source regions, observations and current draws.
//! Its construction grants neither a numerical envelope nor a source lock.

use crate::exact_probabilistic::item::{is_positive, ItemExec, Rewards, Sid};
use crate::exact_probabilistic::Q;
use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;

use ix_trace_rs::implements;

use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::{Cancel, Integer, ObjectReference, Rational, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    ClockValuation, ModelKeyError, ModelSimState, ModelSystem, PredicateReading, TimedState,
    TimedStop, TimedSystem,
};
use fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl;
use fsl_replay_base::probability_certificate::document::vocabulary::{
    ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
};
use fsl_replay_base::probability_certificate::vocabulary::{ActivationPhase, DigitalTail};
use fsl_replay_base::product_action::{ProbabilityProductKey, Schedule};

use super::super::super::super::{
    ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction, ProductKind, ProductRefusal,
};
#[cfg(feature = "test-support")]
use super::super::super::reserve_source_queue_capacity_with;
use super::super::super::source_collections::{SourceMap, SourceSet};
use super::{grid::Grid, Geometry};
use crate::exact_probabilistic::route::{FundedProbability, ProbabilityFunding};

#[path = "source/key.rs"]
mod key;

#[path = "source/law_cell.rs"]
mod law_cell;

#[path = "source/planner.rs"]
mod planner;

#[path = "source/given.rs"]
mod given;

#[path = "source/workload.rs"]
mod workload;

#[path = "source/free.rs"]
mod free;
pub use free::support_predecessors;
pub(in crate::exact_probabilistic) use workload::original_ready_probabilities;

#[path = "source/locks.rs"]
mod locks;

#[path = "source/continuation.rs"]
mod continuation;

#[path = "source/persistent.rs"]
mod persistent;

#[implements("FR-204-AC-45")]
fn admitted_invariants<'fund>(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Vec<fsl_eval::simulation::model::PlaceConstraint>, Error> {
    let result = {
        let item = admission.item_mut();
        timed.invariants_with_budget(state, IdentityLimits::default(), item.ctx_mut())
    };
    Ok(result.map_err(|error| Error::Document(admission.refusal(error)))??)
}

#[implements("FR-204-AC-45")]
fn admitted_urgent<'fund>(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<bool, Error> {
    let result = {
        let item = admission.item_mut();
        timed.is_urgent_with_budget(state, IdentityLimits::default(), item.ctx_mut())
    };
    Ok(result.map_err(|error| Error::Document(admission.refusal(error)))??)
}

#[implements("FR-204-AC-45")]
fn admitted_quiescent<'fund>(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<bool, Error> {
    let result = {
        let item = admission.item_mut();
        timed.is_quiescent_with_budget(state, IdentityLimits::default(), item.ctx_mut())
    };
    Ok(result.map_err(|error| Error::Document(admission.refusal(error)))??)
}

#[implements("FR-204-AC-45")]
fn admitted_live<'fund>(
    timed: &TimedSystem<'_, '_>,
    place: &fsl_eval::simulation::model::ClockPlace,
    state: &ModelSimState,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<bool, Error> {
    let item = admission.item();
    let result = timed.live_with_budget(place, state, IdentityLimits::default(), &item.ctx());
    result.map_err(|error| Error::Document(admission.refusal(error)))
}

/// Why a requested-layout growth was not granted.
enum Capacity {
    /// The caller's view denied it and recorded the cause.
    Denied,
    /// The size or allocation failed on its own terms.
    Key(ModelKeyError),
}

#[implements("FR-204-AC-45")]
fn capacity_request<'fund>(
    admission: &mut impl ProbabilityFunding<'fund>,
    bytes: Option<usize>,
) -> Result<(), Capacity> {
    let bytes = bytes.ok_or(Capacity::Key(ModelKeyError::SizeOverflow))?;
    let bytes = u64::try_from(bytes).map_err(|_| Capacity::Key(ModelKeyError::SizeOverflow))?;
    admission.poll().map_err(|_| Capacity::Denied)?;
    admission
        .reserve_storage(bytes)
        .map_err(|_| Capacity::Denied)
}

#[implements("FR-204-AC-45")]
pub fn reserve_capacity<'fund, T>(
    admission: &mut impl ProbabilityFunding<'fund>,
    values: &mut Vec<T>,
    additional: usize,
) -> Result<(), ProbabilityDocumentError> {
    admission.poll().map_err(|_| admission.denied())?;
    let mut reserve = |bytes| capacity_request(admission, bytes);
    let result = super::super::super::reserve_source_capacity_with(
        values,
        additional,
        &mut Some((&mut reserve, &mut Capacity::Key)),
    );
    result.map_err(|error| match error {
        Capacity::Denied => admission.denied(),
        Capacity::Key(error) => admission.refusal(error),
    })
}

#[implements("FR-204-AC-45")]
pub fn collection_work<'fund>(
    admission: &mut impl ProbabilityFunding<'fund>,
    units: Option<usize>,
) -> Result<(), ProbabilityDocumentError> {
    units.ok_or_else(|| admission.refusal(ModelKeyError::SizeOverflow))?;
    admission.poll().map_err(|_| admission.denied())
}

/// Original timed subject and its already-derived source grid.
pub struct Subject<'b, 's, 'm> {
    pub timed: &'b TimedSystem<'s, 'm>,
    pub claim: fsl_semantics::source::ClaimRef<'b>,
    pub instance: Option<ModelInstance>,
    pub binding: Option<&'b ObjectReference>,
    pub activation: Option<&'b ObjectReference>,
    pub grid: &'b Grid,
}

/// A physical source frame and its complete declared General stage.
pub(super) struct Position {
    pub(super) model: Rc<ModelSimState>,
    pub(super) geometry: Geometry,
    pub(super) phase: Option<ActivationPhase>,
    pub(super) control: GeneralLongRunControl,
    pub(super) tail: DigitalTail,
    pub(super) selected: Option<ModelTransition>,
    pub(super) pending: Option<(Vec<Value>, Vec<u8>)>,
}

/// The whole source graph, before accepting-component or numerical reduction.
pub struct Source {
    pub product: ProbProduct,
    pub(super) positions: Vec<Position>,
    /// One full scheduled identity per current physical enabledness label.
    pub(super) enabled: Vec<Vec<ModelTransition>>,
    /// Actual post/qualified-idle observations only, indexed by product edge.
    pub(super) observations: SourceSet<usize>,
    /// Source dead ends, awaiting original physical continuation classification.
    pub dead: Vec<ProbStateId>,
    /// Original scheduler freedom, independent of abstract corner choices.
    pub residual_choice: bool,
    /// Independently proved physical source locks, distinct from numeric zero suffixes.
    physical_locks: Vec<ProbStateId>,
    /// The separately reconstructed model-only continuation, built on demand.
    continuation: Option<super::super::SourceGraph>,
}

impl Source {
    #[implements("FR-196-AC-15", "FSpec-FR-725-AC-15")]
    pub fn active(&self, state: ProbStateId) -> bool {
        self.positions
            .get(state.index())
            .is_some_and(|position| position.phase == Some(ActivationPhase::Active))
    }

    /// A proved source lock may end a Waiting run at its original initial or
    /// actual observed position. Virtual stages and a pending argument draw
    /// never supply another opportunity to discard the run.
    #[implements("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-44", "FSpec-FR-725-AC-15")]
    #[implements("FSpec-FR-421-AC-19")]
    pub fn waiting_physical_end<'fund>(
        &self,
        state: ProbStateId,
        admission: &mut impl ProbabilityFunding<'fund>,
    ) -> Result<bool, Error> {
        admission
            .poll()
            .map_err(|_| Error::Document(admission.denied()))?;
        Ok(self.physical_locks.contains(&state) && self.waiting_end_position(state, admission)?)
    }

    #[implements("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-44", "FSpec-FR-725-AC-15")]
    #[implements("FR-204-AC-45")]
    pub fn waiting_end_position<'fund>(
        &self,
        state: ProbStateId,
        admission: &mut impl ProbabilityFunding<'fund>,
    ) -> Result<bool, Error> {
        let mut visit = || {
            admission
                .poll()
                .map_err(|_| Error::Document(admission.denied()))
        };
        visit()?;
        let position = self
            .positions
            .get(state.index())
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        if position.phase != Some(ActivationPhase::Waiting)
            || position.tail != DigitalTail::Running
            || position.pending.is_some()
            || position.selected.is_some()
            || !matches!(
                position.control,
                GeneralLongRunControl::Ready { .. } | GeneralLongRunControl::Tied { .. }
            )
        {
            return Ok(false);
        }
        for (_, _, root) in &self.product.initial {
            visit()?;
            if *root == state {
                return Ok(true);
            }
        }
        for index in self.observations.keys() {
            visit()?;
            let edge = self
                .product
                .edges
                .get(*index)
                .ok_or(ProbabilityDocumentError::MalformedMember("edge"))?;
            if edge.to == state
                && !edge.probability.is_zero()
                && !edge.probability.numerator().is_negative()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
    #[implements("FR-921-AC-33")]
    pub fn model_at(&self, state: ProbStateId) -> Option<&ModelSimState> {
        self.positions
            .get(state.index())
            .map(|position| position.model.as_ref())
    }

    #[implements("FR-196-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    pub fn schedule_for(&self, state: ProbStateId, choice: &ProductAction) -> Option<&Schedule> {
        let mut selected = None;
        for edge in self.product.edges.iter().filter(|edge| {
            edge.from == state
                && super::super::super::super::unbounded::same_action(&edge.choice, choice)
                && is_positive(&edge.probability)
        }) {
            let identity = match &self.positions.get(edge.to.index())?.control {
                GeneralLongRunControl::Operation { identity, .. } => identity.as_ref(),
                GeneralLongRunControl::Given { given, .. } => &given.first()?.0,
                _ => return None,
            };
            if selected.is_none_or(|previous| identity < previous) {
                selected = Some(identity);
            }
        }
        selected
    }
    /// Original enabledness is read before component restriction. An actual
    /// post fires its full selected identity; draw and dispatch markers do not.
    #[implements("FR-924-AC-10", "FR-204-AC-45", "FSpec-FR-725-AC-16")]
    pub fn accepting_components(
        &self,
        item: &crate::exact_probabilistic::item::ItemExec<'_>,
    ) -> Result<Vec<Vec<usize>>, crate::exact_probabilistic::FairProductError> {
        use crate::exact_probabilistic::fair::{source_fair_components, SourceFairObligation};
        use crate::exact_probabilistic::unbounded::{charge_refinement_work, Graph};
        let graph = Graph::new(&self.product, item)?;
        let actual_observation = |edge: &ProbEdge| {
            matches!(
                self.positions[edge.from.index()].control,
                GeneralLongRunControl::Operation { .. }
            ) || matches!(edge.choice, ProductAction::IdleObserve)
        };
        for (index, edge) in self.product.edges.iter().enumerate() {
            charge_refinement_work(item)?;
            if self
                .observations
                .get_by(&index, &mut |left, right| {
                    charge_refinement_work(item)?;
                    Ok::<_, crate::exact_probabilistic::unbounded::UnboundedError>(left.cmp(right))
                })?
                .is_some()
                != actual_observation(edge)
            {
                return Err(crate::exact_probabilistic::FairProductError::InvalidForm);
            }
        }
        let mut obligations = Vec::new();
        for constraint in &self.product.fairness {
            charge_refinement_work(item)?;
            let operation = self
                .product
                .fairness_operations
                .iter()
                .find(|mapping| &mapping.operation == constraint.operation())
                .ok_or(crate::exact_probabilistic::FairProductError::MissingOperation)?;
            let mut identities = BTreeSet::new();
            let whole = constraint.granularity()
                == filament_semantic_value::fairness::FairnessGranularity::Whole;
            if !whole {
                for enabled in &self.enabled {
                    for identity in enabled {
                        charge_refinement_work(item)?;
                        if identity.operation() == operation.text {
                            identities.insert(identity);
                        }
                    }
                }
            }
            let targets: Vec<Option<&ModelTransition>> = if whole {
                vec![None]
            } else {
                identities.into_iter().map(Some).collect()
            };
            for target in targets {
                let matches = |identity: &ModelTransition| {
                    identity.operation() == operation.text
                        && target.is_none_or(|target| target == identity)
                };
                let mut enabled = Vec::new();
                let mut fired = Vec::new();
                for state in self.product.ids() {
                    charge_refinement_work(item)?;
                    let mut active = false;
                    for identity in &self.enabled[state.index()] {
                        charge_refinement_work(item)?;
                        active |= matches(identity);
                    }
                    enabled.push(Some(active));
                    let selected = self.positions[state.index()]
                        .selected
                        .as_ref()
                        .is_some_and(matches);
                    let mut actions = Vec::new();
                    for choice in &graph.choices[state.index()] {
                        let mut observed = false;
                        for edge in &choice.edges {
                            charge_refinement_work(item)?;
                            observed |= actual_observation(edge);
                        }
                        actions.push(selected && observed);
                    }
                    fired.push(actions);
                }
                obligations.push(SourceFairObligation {
                    kind: constraint.kind(),
                    enabled,
                    fired,
                });
            }
        }
        let components = source_fair_components(&self.product, &obligations, item)?;
        let mut accepting = Vec::new();
        for component in components {
            let members: BTreeSet<_> = component.iter().copied().collect();
            let mut elapsed = false;
            let mut observed = false;
            for state in &component {
                for choice in &graph.choices[*state] {
                    let mut internal = true;
                    for edge in &choice.edges {
                        charge_refinement_work(item)?;
                        internal &= members.contains(&edge.to.index());
                    }
                    if !internal {
                        continue;
                    }
                    for edge in &choice.edges {
                        charge_refinement_work(item)?;
                        elapsed |= is_positive(&edge.elapsed);
                        observed |= actual_observation(edge);
                    }
                }
            }
            if elapsed && observed {
                accepting.push(component);
            }
        }
        Ok(accepting)
    }
}

#[derive(Debug)]
pub enum Error {
    Document(ProbabilityDocumentError),
    Timed(TimedStop),
    Product(Box<ProductRefusal>),
    Kernel(Box<super::super::super::super::reset_long_run::BuildError>),
}

impl From<super::super::super::super::reset_long_run::BuildError> for Error {
    fn from(value: super::super::super::super::reset_long_run::BuildError) -> Self {
        Self::Kernel(Box::new(value))
    }
}

impl From<ProbabilityDocumentError> for Error {
    fn from(value: ProbabilityDocumentError) -> Self {
        Self::Document(value)
    }
}
impl From<TimedStop> for Error {
    fn from(value: TimedStop) -> Self {
        Self::Timed(value)
    }
}

impl From<fsl_eval::simulation::ExpansionStop> for Error {
    fn from(value: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::Timed(TimedStop::Expansion(value))
    }
}

#[derive(Clone, Copy)]
enum LawUse {
    Current,
    WindowInventory,
    Potential,
}

struct Law<E = ()> {
    identity: fsl_eval::simulation::model::ScheduledIdentity,
    selected: ModelTransition,
    schedule: Schedule,
    draws: Vec<Draw<E>>,
}

struct Draw<E = ()> {
    transition: ModelTransition,
    random: Vec<Value>,
    probability: Q,
    posts: Vec<Position>,
    effect: E,
}

struct Builder<'b, 's, 'm, A, K> {
    system: &'s ModelSystem<'m>,
    timed: &'b TimedSystem<'s, 'm>,
    predicate: &'b CheckedPredicate,
    claim: fsl_semantics::source::ClaimRef<'b>,
    activation: Option<&'b ObjectReference>,
    binding: Option<&'b ObjectReference>,
    instance: Option<ModelInstance>,
    caps: &'b [u64],
    scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &'b Cancel,
    admission: A,
    key: K,
    /// The item's retained constants: `1`, `0` and an empty reward row.
    one: Q,
    zero: Q,
    no_rewards: Rewards,
    source: Source,
    known: SourceMap<Vec<u8>, usize>,
    pending: VecDeque<usize>,
    // An original Ready fixes the whole current race inventory. Given draws
    // and virtual waits consult it without rebuilding its lawful windows.
    windows: Vec<Option<Rc<Vec<planner::Window>>>>,
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    #[implements("FR-196-AC-30", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    fn expand_pending(&mut self) -> Result<(), Error> {
        while let Some(at) = self.pending.pop_front() {
            self.visit()?;
            let start = self.source.product.edges.len();
            match &self.source.positions[at].control {
                GeneralLongRunControl::Ready { .. } => self.expand_ready(at)?,
                GeneralLongRunControl::Free { .. } => self.expand_free(at)?,
                GeneralLongRunControl::Fire { .. } | GeneralLongRunControl::Tied { .. } => {
                    self.expand_fire(at)?
                }
                GeneralLongRunControl::Operation { .. } => self.expand_operation(at)?,
                GeneralLongRunControl::Given { .. } => self.commit_given(at)?,
                GeneralLongRunControl::Wait { .. } => self.wait_given(at)?,
            }
            if self.source.product.edges.len() == start {
                if self.physical_lock(at)? {
                    Self::reserve_capacity(
                        &mut self.admission,
                        &mut self.source.product.decided,
                        1,
                    )?;
                    self.source.product.decided.push((
                        ProbStateId(at),
                        fsl_eval::probabilistic::MonitorVerdict::Reject,
                    ));
                } else {
                    Self::reserve_capacity(&mut self.admission, &mut self.source.dead, 1)?;
                    self.source.dead.push(ProbStateId(at));
                }
            }
        }
        Ok(())
    }

    /// The item every exact operation of this builder runs under.
    fn item(&self) -> &ItemExec<'a> {
        self.admission.item()
    }

    fn item_mut(&mut self) -> &mut ItemExec<'a> {
        self.admission.item_mut()
    }

    /// Run a key-owner operation under the item's context; the funded view
    /// owns the refusal.
    fn keyed<T>(
        &mut self,
        run: impl FnOnce(&fsl_eval::context::EvalContext<'_>) -> Result<T, ModelKeyError>,
    ) -> Result<T, Error> {
        let item = self.item();
        let result = run(&item.ctx());
        result.map_err(|error| Error::Document(self.admission.refusal(error)))
    }

    /// The owned `one`, `zero` and an empty reward row of a fresh edge.
    fn constants(&self) -> (Q, Q, Rewards) {
        (self.one.clone(), self.zero.clone(), self.no_rewards.clone())
    }

    /// Whether the physical state breaks an invariant.
    fn broken_invariant(&mut self, state: &TimedState) -> Result<bool, Error> {
        let result = {
            let item = self.admission.item_mut();
            self.timed.broken_invariant(state, item.ctx_mut())
        };
        Ok(result?.is_some())
    }

    /// A budgeted copy of `identity`, retained against the item's storage.
    fn identity_box(
        &mut self,
        identity: &fsl_eval::simulation::model::ScheduledIdentity,
    ) -> Result<Sid, Error> {
        let copy = self.identity(identity)?;
        Ok(self.item().boxed(copy)?)
    }

    #[implements("FR-203-AC-29", "FR-204-AC-45")]
    fn poll(&mut self) -> Result<(), Error> {
        self.admission
            .poll()
            .map_err(|_| Error::Document(self.admission.denied()))
    }

    /// Admit one state or edge against the item-wide visit count.
    #[implements("FR-203-AC-13", "FR-204-AC-45")]
    fn visit(&mut self) -> Result<(), Error> {
        self.admission
            .visit()
            .map_err(|_| Error::Document(self.admission.denied()))
    }

    #[implements("FR-203-AC-29", "FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), Error> {
        self.admission
            .reserve_storage(super::super::storage_bytes(bytes))
            .map_err(|_| Error::Document(self.admission.denied()))
    }

    #[implements("FR-204-AC-45")]
    fn reserve_capacity<T>(
        admission: &mut A,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), Error> {
        reserve_capacity(admission, values, additional).map_err(Error::Document)
    }

    #[implements("FR-204-AC-45")]
    fn reserve_queue_capacity<T>(
        admission: &mut A,
        values: &mut VecDeque<T>,
        additional: usize,
    ) -> Result<(), Error> {
        admission
            .poll()
            .map_err(|_| Error::Document(admission.denied()))?;
        let mut reserve = |bytes| capacity_request(admission, bytes);
        let result = super::super::super::reserve_source_queue_capacity_with(
            values,
            additional,
            &mut Some((&mut reserve, &mut Capacity::Key)),
        );
        result.map_err(|error| match error {
            Capacity::Denied => Error::Document(admission.denied()),
            Capacity::Key(error) => Error::Document(admission.refusal(error)),
        })
    }

    #[implements("FR-204-AC-45")]
    fn retained_buffer<T>(admission: &mut A, count: usize) -> Result<Vec<T>, Error> {
        let mut values = Vec::new();
        Self::reserve_capacity(admission, &mut values, count)?;
        Ok(values)
    }

    #[implements("FR-204-AC-45")]
    fn copied_scalars<T: Copy>(admission: &mut A, original: &[T]) -> Result<Vec<T>, Error> {
        let mut values = Self::retained_buffer(admission, original.len())?;
        Self::collection_work(admission, Some(original.len()))?;
        values.extend_from_slice(original);
        Ok(values)
    }

    #[implements("FR-204-AC-45")]
    fn collection_work(admission: &mut A, units: Option<usize>) -> Result<(), Error> {
        collection_work(admission, units).map_err(Error::Document)
    }

    #[implements("FR-204-AC-45")]
    fn compare_key_bytes(
        admission: &mut A,
        left: &[u8],
        right: &[u8],
    ) -> Result<std::cmp::Ordering, Error> {
        Self::collection_work(admission, left.len().min(right.len()).checked_add(1))?;
        Ok(left.cmp(right))
    }

    #[implements("FR-204-AC-45")]
    fn known_id(
        known: &SourceMap<Vec<u8>, usize>,
        admission: &mut A,
        key: &[u8],
    ) -> Result<Option<usize>, Error> {
        Ok(known
            .get_borrowed_by(key, &mut |left, right| {
                Self::compare_key_bytes(admission, left, right)
            })?
            .copied())
    }

    #[implements("FR-204-AC-45")]
    fn copy_schedule(schedule: &Schedule, admission: &mut A) -> Result<Schedule, Error> {
        let item = admission.item();
        Schedule::read_canonical_with_budget(
            schedule.as_bytes(),
            IdentityLimits::default(),
            item.bounds(),
            item.storage(),
        )
        .map_err(|error| Error::Document(admission.refusal(error)))
    }

    #[implements("FR-204-AC-45")]
    fn copy_key_bytes(admission: &mut A, bytes: &[u8]) -> Result<Vec<u8>, Error> {
        Self::collection_work(admission, Some(bytes.len()))?;
        let mut copied = Vec::new();
        Self::reserve_capacity(admission, &mut copied, bytes.len())?;
        copied.extend_from_slice(bytes);
        Ok(copied)
    }

    #[implements("FR-204-AC-45")]
    fn retain_distinct_key(
        admission: &mut A,
        distinct: &mut SourceSet<Vec<u8>>,
        key: &ProbabilityProductKey,
    ) -> Result<bool, Error> {
        let copied = Self::copy_key_bytes(admission, key.as_bytes())?;
        Ok(distinct
            .insert_by_with(
                copied,
                (),
                admission,
                Self::collection_work,
                Self::reserve_capacity,
                |admission, left, right| Self::compare_key_bytes(admission, left, right),
            )?
            .is_none())
    }

    /// Copy only the strings of an already selected native instance.
    #[implements("FR-204-AC-45")]
    fn copy_owned_instance(
        instance: &ModelInstance,
        admission: &mut A,
    ) -> Result<ModelInstance, Error> {
        super::super::super::copy_source_instance_with(instance, |text| {
            String::from_utf8(Self::copy_key_bytes(admission, text.as_bytes())?)
                .map_err(|_| Error::Document(ProbabilityDocumentError::MalformedMember("binding")))
        })
    }

    #[implements("FR-196-AC-30", "FR-204-AC-45")]
    fn copy_post_key(
        instance: Option<&ModelInstance>,
        key: ProbabilityProductKey,
        admission: &mut A,
    ) -> Result<Box<ProbKey>, Error> {
        let copied = ProbKey {
            binding: instance
                .map(|instance| Self::copy_owned_instance(instance, admission))
                .transpose()?,
            model: Self::copy_key_bytes(admission, key.as_bytes())?,
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: Some(key),
            activation_binding: None,
        };
        Self::collection_work(admission, Some(1))?;
        admission
            .reserve_storage(super::super::storage_bytes(std::mem::size_of::<ProbKey>()))
            .map_err(|_| Error::Document(admission.denied()))?;
        // The native Box allocator is unchanged; this grants its known layout
        // after the original field construction, without allocator recovery.
        Ok(Box::new(copied))
    }

    #[implements("FR-204-AC-45")]
    fn ceiling(&self, limit: ProbabilityDocumentLimit, bound: usize, actual: usize) -> Error {
        ProbabilityDocumentError::Limit {
            limit,
            bound: u64::try_from(bound).unwrap_or(u64::MAX),
            actual: u64::try_from(actual).unwrap_or(u64::MAX),
        }
        .into()
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn intern(&mut self, position: Position) -> Result<usize, Error> {
        self.poll()?;
        let key = (self.key)(&position, &mut self.admission)?;
        if let Some(id) = Self::known_id(&self.known, &mut self.admission, key.as_bytes())? {
            return Ok(id);
        }
        let id = self.source.positions.len();
        if id >= self.limits.states {
            return Err(self.ceiling(
                ProbabilityDocumentLimit::States,
                self.limits.states,
                id.saturating_add(1),
            ));
        }
        Self::reserve_capacity(&mut self.admission, &mut self.source.product.states, 1)?;
        Self::reserve_capacity(&mut self.admission, &mut self.source.product.labels, 1)?;
        Self::reserve_capacity(&mut self.admission, &mut self.source.positions, 1)?;
        Self::reserve_capacity(&mut self.admission, &mut self.source.enabled, 1)?;
        Self::reserve_capacity(&mut self.admission, &mut self.windows, 1)?;
        Self::reserve_queue_capacity(&mut self.admission, &mut self.pending, 1)?;
        let mut held = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut held, 1)?;
        held.push(position.control.held());
        let retained_key = Self::copy_key_bytes(&mut self.admission, key.as_bytes())?;
        self.known.insert_by_with(
            retained_key,
            id,
            &mut self.admission,
            Self::collection_work,
            Self::reserve_capacity,
            |admission, left, right| Self::compare_key_bytes(admission, left, right),
        )?;
        self.source.product.states.push(ProbKey {
            binding: self
                .instance
                .as_ref()
                .map(|instance| Self::copy_owned_instance(instance, &mut self.admission))
                .transpose()?,
            model: Self::copy_key_bytes(&mut self.admission, key.as_bytes())?,
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: Some(key),
            activation_binding: None,
        });
        self.source.product.labels.push(held);
        self.source.positions.push(position);
        self.source.enabled.push(Vec::new());
        self.windows.push(None);
        self.pending.push_back(id);
        Ok(id)
    }

    #[implements("FR-196-AC-30", "FR-204-AC-45")]
    fn edge(
        &mut self,
        target: Position,
        actual: bool,
        row: impl FnOnce(ProbStateId) -> ProbEdge,
    ) -> Result<(), Error> {
        let next = self.source.product.edges.len().saturating_add(1);
        if next > self.limits.edges {
            return Err(self.ceiling(ProbabilityDocumentLimit::Edges, self.limits.edges, next));
        }
        self.visit()?;
        Self::reserve_capacity(&mut self.admission, &mut self.source.product.edges, 1)?;
        let to = self.intern(target)?;
        let index = self.source.product.edges.len();
        if actual {
            self.source.observations.insert_by_with(
                index,
                (),
                &mut self.admission,
                Self::collection_work,
                Self::reserve_capacity,
                |admission, left, right| {
                    Self::collection_work(admission, Some(1))?;
                    Ok::<_, Error>(left.cmp(right))
                },
            )?;
        }
        self.source.product.edges.push(row(ProbStateId(to)));
        Ok(())
    }

    #[implements("FR-203-AC-29", "FR-204-AC-45")]
    fn key_at(&mut self, at: usize) -> Result<ProbabilityProductKey, Error> {
        let key = self.source.product.states[at]
            .certificate_state
            .as_ref()
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        Ok(ProbabilityProductKey::from_canonical_bytes(
            Self::copy_key_bytes(&mut self.admission, key.as_bytes())?,
        ))
    }

    /// The arguments an observation reads with: the activation's instance for
    /// an `on each` claim, none otherwise.
    fn observe_arguments(&mut self, phase: Option<ActivationPhase>) -> Result<Vec<Value>, Error> {
        match (self.claim.activation().is_each(), self.activation, phase) {
            (false, None, None) => Ok(Vec::new()),
            (true, Some(instance), Some(_)) => {
                self.reserve(std::mem::size_of::<Value>())?;
                Ok(vec![Value::Reference(instance.clone())])
            }
            _ => Err(ProbabilityDocumentError::ObjectiveMismatch.into()),
        }
    }

    #[implements(
        "FR-196-AC-15",
        "FR-196-AC-30",
        "FR-875-AC-9",
        "FR-875-AC-10",
        "FSpec-FR-725-AC-16"
    )]
    fn observe(
        &mut self,
        state: &TimedState,
        phase: Option<ActivationPhase>,
    ) -> Result<(Option<ActivationPhase>, bool), Error> {
        self.poll()?;
        let arguments = self.observe_arguments(phase)?;
        let mut next = phase;
        if phase == Some(ActivationPhase::Waiting) {
            let active = match self.claim.claim().activation().guard() {
                None => true,
                Some(guard) => {
                    self.poll()?;
                    let guard_arguments = self.observe_arguments(phase)?;
                    let readings = {
                        let item = self.admission.item_mut();
                        self.system.state_predicates_bound(
                            state.discrete(),
                            &[(guard, self.binding, guard_arguments)],
                            item.ctx_mut(),
                        )
                    };
                    let mut readings = readings?;
                    match readings
                        .pop()
                        .ok_or(ProbabilityDocumentError::MalformedMember(
                            "predicate_states",
                        ))? {
                        PredicateReading::True => true,
                        PredicateReading::False => false,
                        PredicateReading::Undefined { cause, .. } => {
                            return Err(ProbabilityDocumentError::UndefinedPredicate(cause).into())
                        }
                        PredicateReading::Refused(cause) => {
                            return Err(Error::Product(Box::new(ProductRefusal::PredicateShared(
                                cause,
                            ))))
                        }
                    }
                }
            };
            if !active {
                return Ok((next, false));
            }
            next = Some(ActivationPhase::Active);
        }
        let readings = {
            let item = self.admission.item_mut();
            self.timed.claim_readings_bound(
                state,
                &[(self.predicate, self.binding, arguments)],
                item.ctx_mut(),
            )
        };
        let readings = readings?;
        let item = self.item();
        let reading = match readings.first() {
            Some(reading) => reading.at(state.clocks(), &item.ctx()),
            None => {
                return Err(ProbabilityDocumentError::MalformedMember("predicate_states").into())
            }
        };
        match self.item().kernel(reading)? {
            PredicateReading::True => Ok((next, true)),
            PredicateReading::False => Ok((next, false)),
            PredicateReading::Undefined { cause, .. } => {
                Err(ProbabilityDocumentError::UndefinedPredicate(cause).into())
            }
            PredicateReading::Refused(outcome) => Err(Error::Product(Box::new(
                ProductRefusal::PredicateShared(outcome),
            ))),
        }
    }

    #[implements("FR-196-AC-28", "FR-196-AC-30")]
    fn post_action(
        &mut self,
        from: usize,
        target: Position,
        elapsed: Q,
        actual: bool,
        identity: Option<Sid>,
    ) -> Result<(), Error> {
        let key = (self.key)(&target, &mut self.admission)?;
        let action = ProductAction::PostState(Self::copy_post_key(
            self.instance.as_ref(),
            key,
            &mut self.admission,
        )?);
        let (one, _, rewards) = self.constants();
        self.edge(target, actual, |to| ProbEdge {
            from: ProbStateId(from),
            to,
            choice: action,
            action: identity,
            draw: None,
            probability: one,
            elapsed,
            rewards,
        })
    }

    /// An edge of probability one with no operation, draw or reward.
    fn certain_edge(
        &mut self,
        at: usize,
        target: Position,
        actual: bool,
        choice: ProductAction,
        elapsed: Q,
    ) -> Result<(), Error> {
        let (one, _, rewards) = self.constants();
        self.edge(target, actual, |to| ProbEdge {
            from: ProbStateId(at),
            to,
            choice,
            action: None,
            draw: None,
            probability: one,
            elapsed,
            rewards,
        })
    }
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn record_enabled(&mut self, at: usize) -> Result<(), Error> {
        if matches!(self.claim.scheduler(), ProbScheduler::Workload(_)) {
            let model = Rc::clone(&self.source.positions[at].model);
            let geometry = self.cloned_geometry(at)?;
            self.potential_laws_in(
                &model,
                &geometry,
                self.source.positions[at].phase,
                |builder, _, laws| builder.enabled_with(at, &laws, true),
            )
        } else {
            let laws = self.laws(at)?;
            self.enabled(at, &laws)
        }
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn enabled<E>(&mut self, at: usize, laws: &[Law<E>]) -> Result<(), Error> {
        self.enabled_with(at, laws, false)
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn enabled_with<E>(
        &mut self,
        at: usize,
        laws: &[Law<E>],
        complete_only: bool,
    ) -> Result<(), Error> {
        let system = self.system;
        for law in laws {
            if complete_only && !self.has_complete_draws(law)? {
                continue;
            }
            let selected = self.keyed(|ctx| {
                system.clone_transition_with_budget(&law.selected, IdentityLimits::default(), ctx)
            })?;
            Self::reserve_capacity(&mut self.admission, &mut self.source.enabled[at], 1)?;
            self.source.enabled[at].push(selected);
        }
        Ok(())
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn has_complete_draws<E>(&mut self, law: &Law<E>) -> Result<bool, Error> {
        for draw in &law.draws {
            self.poll()?;
            if draw.posts.is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[implements("FR-196-AC-25", "FR-204-AC-43", "FR-204-AC-45")]
    fn first_complete_due<E>(
        &mut self,
        remaining: &[Schedule],
        laws: &[Law<E>],
    ) -> Result<Option<usize>, Error> {
        for due in remaining {
            for (index, law) in laws.iter().enumerate() {
                self.poll()?;
                if due == &law.schedule && self.has_complete_draws(law)? {
                    return Ok(Some(index));
                }
            }
        }
        Ok(None)
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn selected(&mut self, at: usize) -> Result<ModelTransition, Error> {
        let system = self.system;
        let selected = self.source.positions[at]
            .selected
            .as_ref()
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        let item = self.admission.item();
        let copied =
            system.clone_transition_with_budget(selected, IdentityLimits::default(), &item.ctx());
        copied.map_err(|error| Error::Document(self.admission.refusal(error)))
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn identity(
        &mut self,
        identity: &fsl_eval::simulation::model::ScheduledIdentity,
    ) -> Result<fsl_eval::simulation::model::ScheduledIdentity, Error> {
        let system = self.system;
        self.keyed(|ctx| {
            system.clone_scheduled_identity_with_budget(identity, IdentityLimits::default(), ctx)
        })
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn copied_values(&mut self, values: &[Value]) -> Result<Vec<Value>, Error> {
        self.poll()?;
        let bytes = values
            .len()
            .checked_mul(std::mem::size_of::<Value>())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        self.reserve(bytes)?;
        let mut copied = Vec::new();
        copied.try_reserve_exact(values.len()).map_err(|_| {
            ProbabilityDocumentError::KeyEncoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
            )
        })?;
        let item = self.item();
        for value in values {
            copied.push(item.kernel(value.checked_copy(item.bounds(), item.storage()))?);
        }
        Ok(copied)
    }

    /// The drawn values retained once, shared by every edge that carries them.
    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn copied_values_box(
        &mut self,
        values: &[Value],
    ) -> Result<crate::exact_probabilistic::Values, Error> {
        let copied = self.copied_values(values)?;
        Ok(self.item().boxed(copied)?)
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn copied_probability(&mut self, value: &Rational) -> Result<Q, Error> {
        self.poll()?;
        Ok(self.item().copy(value)?)
    }

    #[implements("FR-196-AC-30", "FR-196-AC-31", "FR-204-AC-10", "FR-204-AC-11")]
    fn expand_ready(&mut self, at: usize) -> Result<(), Error> {
        self.record_enabled(at)?;
        if self.source.positions[at].tail == DigitalTail::Running {
            let given = self.draw_given(at)?;
            self.note_workload_delays(at, given)?;
            if given {
                return Ok(());
            }
        }
        if self.source.positions[at].tail == DigitalTail::Running {
            self.start_free(at, DigitalTail::Running, None)?;
            if admitted_quiescent(
                self.timed,
                &self.source.positions[at].model,
                &mut self.admission,
            )? {
                let geometry = self.cloned_geometry(at)?;
                let held = self.source.positions[at].control.held();
                let zero = self.zero.clone();
                self.certain_edge(
                    at,
                    Position {
                        model: Rc::clone(&self.source.positions[at].model),
                        geometry,
                        phase: self.source.positions[at].phase,
                        control: GeneralLongRunControl::Ready { held },
                        tail: DigitalTail::IdleReady,
                        selected: None,
                        pending: None,
                    },
                    false,
                    ProductAction::EnterIdleTail,
                    zero,
                )?;
            }
        } else {
            self.start_free(at, DigitalTail::IdleReady, None)?;
        }
        Ok(())
    }

    #[implements("FR-196-AC-29", "FR-196-AC-30")]
    fn expand_free(&mut self, at: usize) -> Result<(), Error> {
        self.record_enabled(at)?;
        if self.source.positions[at].tail == DigitalTail::Running {
            if admitted_quiescent(
                self.timed,
                &self.source.positions[at].model,
                &mut self.admission,
            )? {
                let geometry = self.cloned_geometry(at)?;
                let ready = self.ready_reference(at)?;
                let held = self.source.positions[at].control.held();
                let target = Position {
                    model: Rc::clone(&self.source.positions[at].model),
                    geometry,
                    phase: self.source.positions[at].phase,
                    control: GeneralLongRunControl::Free { held, ready },
                    tail: DigitalTail::IdleDelayed,
                    selected: None,
                    pending: None,
                };
                let zero = self.zero.clone();
                self.certain_edge(at, target, false, ProductAction::EnterIdleTail, zero)?;
            }
            for tie in self.complete_free_ties(at)? {
                let geometry = self.cloned_geometry(at)?;
                let ready = self.ready_reference(at)?;
                let held = self.source.positions[at].control.held();
                let target = Position {
                    model: Rc::clone(&self.source.positions[at].model),
                    geometry,
                    phase: self.source.positions[at].phase,
                    control: GeneralLongRunControl::Fire {
                        held,
                        ready,
                        given: Vec::new(),
                        tie,
                    },
                    tail: DigitalTail::Running,
                    selected: None,
                    pending: None,
                };
                let zero = self.zero.clone();
                self.post_action(at, target, zero, false, None)?;
            }
        } else if self.source.positions[at].tail == DigitalTail::IdleDelayed {
            self.idle_observe(at)?;
        }
        self.free_waits(at)
    }

    #[implements(
        "FR-196-AC-25",
        "FR-196-AC-28",
        "FR-204-AC-43",
        "FR-204-AC-20",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-20"
    )]
    fn expand_fire(&mut self, at: usize) -> Result<(), Error> {
        if matches!(self.claim.scheduler(), ProbScheduler::Workload(_)) {
            let model = Rc::clone(&self.source.positions[at].model);
            let geometry = self.cloned_geometry(at)?;
            self.potential_laws_in(
                &model,
                &geometry,
                self.source.positions[at].phase,
                |builder, physical, laws| {
                    builder.emit_fire_laws(at, laws, true, |builder, law| {
                        builder.validate_current_law(physical, &geometry, law)
                    })
                },
            )
        } else {
            let laws = self.laws(at)?;
            self.emit_fire_laws(at, laws, false, |_, _| Ok(()))
        }
    }

    #[implements(
        "FR-196-AC-25",
        "FR-196-AC-28",
        "FR-204-AC-20",
        "FR-204-AC-43",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-20"
    )]
    fn emit_fire_laws<E>(
        &mut self,
        at: usize,
        mut laws: Vec<Law<E>>,
        complete_only: bool,
        mut prepare: impl FnMut(&mut Self, &mut Law<E>) -> Result<(), Error>,
    ) -> Result<(), Error> {
        if !complete_only {
            self.enabled(at, &laws)?;
        }
        let (fire, remaining) = self.due(at)?;
        let weights = self.workload_weights(&fire, &remaining, &laws)?;
        if complete_only {
            let weights = weights
                .as_ref()
                .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
            for (index, due) in remaining.iter().enumerate() {
                if weights[index].is_zero() {
                    continue;
                }
                let law = laws
                    .iter_mut()
                    .find(|law| &law.schedule == due)
                    .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
                prepare(self, law)?;
            }
            self.enabled_with(at, &laws, true)?;
        }
        let representative = if complete_only {
            self.first_complete_due(&remaining, &laws)?
        } else if weights.is_some() {
            remaining
                .iter()
                .find_map(|schedule| laws.iter().position(|law| &law.schedule == schedule))
        } else {
            None
        };
        if weights.is_some() && representative.is_none() {
            if weights
                .as_ref()
                .is_some_and(|weights| weights.iter().any(|weight| !weight.is_zero()))
            {
                return Err(ProbabilityDocumentError::ObjectiveMismatch.into());
            }
            if let Some(first) = remaining.first() {
                self.skip_due(at, &fire, &remaining, first)?;
            }
            return Ok(());
        }
        for (index, due) in remaining.iter().enumerate() {
            if let Some(weights) = &weights {
                let probability = weights
                    .get(index)
                    .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
                if probability.is_zero() {
                    continue;
                }
            }
            let Some(law_index) = laws.iter().position(|law| &law.schedule == due) else {
                if weights.is_none() {
                    self.skip_due(at, &fire, &remaining, due)?;
                }
                continue;
            };
            let law = &laws[law_index];
            let representative = representative.map(|index| &laws[index]);
            for draw in &law.draws {
                let geometry = self.cloned_geometry(at)?;
                let physical_pre = self.key_at(at)?;
                let identity = Self::copy_schedule(&law.schedule, &mut self.admission)?;
                let system = self.system;
                let pending = self.keyed(|ctx| {
                    system.pending_schedule_key_bytes_with_budget(
                        law.schedule.as_bytes(),
                        &draw.random,
                        IdentityLimits::default(),
                        ctx,
                    )
                })?;
                let selected = self.keyed(|ctx| {
                    system.clone_transition_with_budget(
                        &law.selected,
                        IdentityLimits::default(),
                        ctx,
                    )
                })?;
                let target = Position {
                    model: Rc::clone(&self.source.positions[at].model),
                    geometry,
                    phase: self.source.positions[at].phase,
                    control: GeneralLongRunControl::Operation {
                        held: self.source.positions[at].control.held(),
                        physical_pre,
                        identity: Box::new(identity),
                    },
                    tail: DigitalTail::Running,
                    selected: Some(selected),
                    pending: Some((self.copied_values(&draw.random)?, pending)),
                };
                let choice = ProductAction::Identity(
                    self.identity_box(&representative.unwrap_or(law).identity)?,
                );
                let probability = if let Some(weights) = &weights {
                    self.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        &draw.probability,
                        &weights[index],
                    ))?
                } else {
                    self.copied_probability(&draw.probability)?
                };
                let random = self.copied_values_box(&draw.random)?;
                let (_, zero, rewards) = self.constants();
                self.edge(target, false, |to| ProbEdge {
                    from: ProbStateId(at),
                    to,
                    choice,
                    action: None,
                    draw: Some(random),
                    probability,
                    elapsed: zero,
                    rewards,
                })?;
            }
        }
        Ok(())
    }

    #[implements(
        "FR-196-AC-25",
        "FR-196-AC-28",
        "FR-196-AC-30",
        "FR-204-AC-43",
        "FSpec-FR-725-AC-16"
    )]
    fn expand_operation(&mut self, at: usize) -> Result<(), Error> {
        let selected = self.selected(at)?;
        let pending_length = self.source.positions[at]
            .pending
            .as_ref()
            .ok_or(ProbabilityDocumentError::MalformedMember("pending"))?
            .1
            .len();
        self.reserve(pending_length)?;
        let expected = self.source.positions[at]
            .pending
            .as_ref()
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?
            .1
            .clone();
        if matches!(self.claim.scheduler(), ProbScheduler::Workload(_)) {
            let model = Rc::clone(&self.source.positions[at].model);
            let geometry = self.cloned_geometry(at)?;
            self.potential_laws_in(
                &model,
                &geometry,
                self.source.positions[at].phase,
                |builder, physical, laws| {
                    builder.emit_operation_laws(
                        at,
                        selected,
                        expected,
                        laws,
                        true,
                        |builder, law| builder.validate_current_law(physical, &geometry, law),
                    )
                },
            )
        } else {
            let laws = self.laws(at)?;
            self.emit_operation_laws(at, selected, expected, laws, false, |_, _| Ok(()))
        }
    }

    #[implements(
        "FR-196-AC-25",
        "FR-196-AC-28",
        "FR-196-AC-30",
        "FR-204-AC-43",
        "FSpec-FR-725-AC-16"
    )]
    #[implements("FR-204-AC-45")]
    fn emit_operation_laws<E>(
        &mut self,
        at: usize,
        selected: ModelTransition,
        expected: Vec<u8>,
        mut laws: Vec<Law<E>>,
        complete_only: bool,
        mut prepare: impl FnMut(&mut Self, &mut Law<E>) -> Result<(), Error>,
    ) -> Result<(), Error> {
        if complete_only {
            let law = laws
                .iter_mut()
                .find(|law| law.selected == selected)
                .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
            prepare(self, law)?;
            self.enabled_with(at, &laws, true)?;
        } else {
            self.enabled(at, &laws)?;
        }
        let mut law = laws
            .into_iter()
            .find(|law| law.selected == selected)
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        for draw in std::mem::take(&mut law.draws) {
            let system = self.system;
            let pending = self.keyed(|ctx| {
                system.pending_schedule_key_bytes_with_budget(
                    law.schedule.as_bytes(),
                    &draw.random,
                    IdentityLimits::default(),
                    ctx,
                )
            })?;
            if pending != expected {
                continue;
            }
            let (fire, mut remaining) = self.due(at)?;
            remaining.retain(|schedule| schedule != &law.schedule);
            for mut post in draw.posts {
                let point = self.representative_of(&post.model, &post.geometry)?;
                let (phase, held) = self.observe(&point, self.source.positions[at].phase)?;
                post.phase = phase;
                post.control = GeneralLongRunControl::Ready { held };
                if remaining.is_empty() {
                    self.finish_plan(&mut post)?;
                } else {
                    post.control = GeneralLongRunControl::Tied {
                        held: post.control.held(),
                        fire: ProbabilityProductKey::from_canonical_bytes(Self::copy_key_bytes(
                            &mut self.admission,
                            fire.as_bytes(),
                        )?),
                        remaining: {
                            let mut copied =
                                Self::retained_buffer(&mut self.admission, remaining.len())?;
                            Self::collection_work(&mut self.admission, Some(remaining.len()))?;
                            for schedule in &remaining {
                                copied.push(Self::copy_schedule(schedule, &mut self.admission)?);
                            }
                            copied
                        },
                    };
                }
                let identity = self.identity_box(&law.identity)?;
                let zero = self.zero.clone();
                self.post_action(at, post, zero, true, Some(identity))?;
            }
            return Ok(());
        }
        Err(ProbabilityDocumentError::ObjectiveMismatch.into())
    }
}

/// The state, geometry and guarded steps one action's laws are collected at.
#[derive(Clone, Copy)]
struct LawSite<'g, 'steps> {
    physical: &'g TimedState,
    geometry: &'g Geometry,
    phase: Option<ActivationPhase>,
    use_: LawUse,
    steps: &'steps [fsl_eval::simulation::model::GuardedStep],
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    #[implements("FR-196-AC-25", "FR-204-AC-43")]
    fn laws(&mut self, at: usize) -> Result<Vec<Law>, Error> {
        let model = Rc::clone(&self.source.positions[at].model);
        let geometry = self.cloned_geometry(at)?;
        self.laws_in(&model, &geometry, self.source.positions[at].phase)
    }

    #[implements(
        "FR-187-AC-3",
        "FR-196-AC-25",
        "FR-196-AC-29",
        "FR-196-AC-30",
        "FR-204-AC-43",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-20"
    )]
    fn laws_in(
        &mut self,
        model: &ModelSimState,
        geometry: &Geometry,
        phase: Option<ActivationPhase>,
    ) -> Result<Vec<Law>, Error> {
        self.collect_laws_in(model, geometry, phase, LawUse::Current)
    }

    /// Window discovery precedes Given support conditioning. Retain the
    /// complete post inventory; current-law callers still enforce PM-3.
    #[implements("FR-196-AC-29", "FR-204-AC-43", "FR-204-AC-45")]
    fn window_laws_in(
        &mut self,
        model: &ModelSimState,
        geometry: &Geometry,
        phase: Option<ActivationPhase>,
    ) -> Result<Vec<Law>, Error> {
        self.collect_laws_in(model, geometry, phase, LawUse::WindowInventory)
    }

    #[implements(
        "FR-187-AC-3",
        "FR-196-AC-25",
        "FR-196-AC-29",
        "FR-196-AC-30",
        "FR-204-AC-43",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-20"
    )]
    fn collect_laws_in(
        &mut self,
        model: &ModelSimState,
        geometry: &Geometry,
        phase: Option<ActivationPhase>,
        use_: LawUse,
    ) -> Result<Vec<Law>, Error> {
        self.with_law_steps(model, geometry, |builder, physical, steps, actions| {
            builder.collect_laws_with_steps(
                LawSite {
                    physical,
                    geometry,
                    phase,
                    use_,
                    steps,
                },
                actions,
                |_, _, _| Ok(()),
                |_, laws| Ok(laws),
            )
        })
    }

    /// Keep native physical effects inside their original query's lifetime.
    #[implements(
        "FR-187-AC-3",
        "FR-196-AC-25",
        "FR-196-AC-29",
        "FR-204-AC-43",
        "FR-204-AC-45"
    )]
    fn potential_laws_in<R>(
        &mut self,
        model: &ModelSimState,
        geometry: &Geometry,
        phase: Option<ActivationPhase>,
        consume: impl for<'query> FnOnce(
            &mut Self,
            &TimedState,
            Vec<
                Law<(
                    &'query ModelTransition,
                    Vec<&'query fsl_eval::simulation::model::GuardedStep>,
                )>,
            >,
        ) -> Result<R, Error>,
    ) -> Result<R, Error> {
        self.with_law_steps(model, geometry, |builder, physical, steps, actions| {
            let mut laws = Vec::new();
            for action in &actions {
                builder.collect_action_laws(
                    LawSite {
                        physical,
                        geometry,
                        phase,
                        use_: LawUse::Potential,
                        steps,
                    },
                    action,
                    |_, draw, classes| Ok((&draw.transition, std::mem::take(classes))),
                    &mut laws,
                )?;
            }
            consume(builder, physical, laws)
        })
    }

    #[implements("FR-196-AC-25", "FR-196-AC-29", "FR-204-AC-45")]
    fn with_law_steps<R>(
        &mut self,
        model: &ModelSimState,
        geometry: &Geometry,
        consume: impl for<'steps> FnOnce(
            &mut Self,
            &TimedState,
            &'steps [fsl_eval::simulation::model::GuardedStep],
            Vec<fsl_eval::simulation::model::Action>,
        ) -> Result<R, Error>,
    ) -> Result<R, Error> {
        self.poll()?;
        let physical = self.representative_of(model, geometry)?;
        let expansion = {
            let item = self.admission.item_mut();
            self.timed.guarded_expansion_with_budget(
                physical.discrete(),
                IdentityLimits::default(),
                item.ctx_mut(),
            )
        };
        let expansion =
            expansion.map_err(|error| Error::Document(self.admission.refusal(error)))??;
        if let Some(finding) = expansion.undefined {
            let item = self.item();
            let stop = self.timed.undefined_stop(finding, &item.ctx());
            return Err(Error::Timed(stop));
        }
        if let Some(finding) = expansion.refused {
            if let Some(cause) = self.cancel.tripped() {
                return Err(ProbabilityDocumentError::Cancelled(cause).into());
            }
            let outcome = finding.retained_refused_evaluation().ok_or_else(|| {
                Error::Product(Box::new(ProductRefusal::Internal(
                    filament_semantic_value::catalog::InternalFault::new(
                        "general-long-run",
                        "refused-finding-has-evaluation",
                    ),
                )))
            })?;
            return Err(Error::Product(Box::new(ProductRefusal::PredicateShared(
                outcome,
            ))));
        }
        let actions = {
            let item = self.admission.item_mut();
            self.timed.actions_with_budget(
                physical.discrete(),
                IdentityLimits::default(),
                item.ctx_mut(),
            )
        };
        let actions = actions
            .map_err(|error| Error::Document(self.admission.expansion_refusal(error)))?
            .map_err(|error| {
                Error::Product(Box::new(ProductRefusal::UndecidedSuccessor(Box::new(
                    error,
                ))))
            })?;
        consume(self, &physical, &expansion.steps, actions)
    }

    #[implements(
        "FR-187-AC-3",
        "FR-196-AC-25",
        "FR-196-AC-29",
        "FR-196-AC-30",
        "FR-204-AC-43",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-20"
    )]
    fn collect_laws_with_steps<'steps, E, R>(
        &mut self,
        site: LawSite<'_, 'steps>,
        actions: Vec<fsl_eval::simulation::model::Action>,
        mut finish_effect: impl FnMut(
            &mut Self,
            &fsl_eval::simulation::model::Draw,
            &mut Vec<&'steps fsl_eval::simulation::model::GuardedStep>,
        ) -> Result<E, Error>,
        consume: impl FnOnce(&mut Self, Vec<Law<E>>) -> Result<R, Error>,
    ) -> Result<R, Error> {
        let mut laws = Vec::new();
        for action in actions {
            self.collect_action_laws(site, &action, &mut finish_effect, &mut laws)?;
        }
        consume(self, laws)
    }

    #[implements(
        "FR-187-AC-3",
        "FR-196-AC-25",
        "FR-196-AC-29",
        "FR-196-AC-30",
        "FR-204-AC-43",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-20"
    )]
    fn collect_action_laws<'steps, 'action, E>(
        &mut self,
        site: LawSite<'_, 'steps>,
        action: &'action fsl_eval::simulation::model::Action,
        mut finish_effect: impl FnMut(
            &mut Self,
            &'action fsl_eval::simulation::model::Draw,
            &mut Vec<&'steps fsl_eval::simulation::model::GuardedStep>,
        ) -> Result<E, Error>,
        laws: &mut Vec<Law<E>>,
    ) -> Result<(), Error> {
        let LawSite {
            physical,
            geometry,
            phase,
            use_,
            steps,
        } = site;
        use super::super::super::super::reset_long_run::{data_prefix, selected_draw};
        let mut selected = BTreeSet::new();
        for step in steps {
            self.poll()?;
            if !action.draws.iter().any(|draw| {
                is_positive(&draw.probability) && data_prefix(step.transition(), &draw.transition)
            }) {
                continue;
            }
            let identity = self
                .system
                .scheduled_transition(step.transition())
                .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
            self.reserve(identity.retained_bytes())?;
            selected.insert(identity);
        }
        for selected in selected {
            let system = self.system;
            let bytes = self.keyed(|ctx| {
                system.scheduled_transition_key_bytes_with_budget(
                    &selected,
                    IdentityLimits::default(),
                    ctx,
                )
            })?;
            let item = self.item();
            let schedule = Schedule::read_canonical_with_budget(
                &bytes,
                IdentityLimits::default(),
                item.bounds(),
                item.storage(),
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))?;
            let mut draws = Vec::new();
            let mut any_post = false;
            for draw in action
                .draws
                .iter()
                .filter(|draw| is_positive(&draw.probability))
            {
                self.poll()?;
                let full = selected_draw(self.system, &draw.transition, &selected)?;
                let mut posts = Vec::new();
                let mut distinct = SourceSet::new(true);
                let mut physical_classes = Self::retained_buffer(&mut self.admission, steps.len())?;
                for step in steps.iter().filter(|step| step.transition() == &full) {
                    self.poll()?;
                    let mut holds = false;
                    for part in step.parts() {
                        let mut all = true;
                        for constraint in part {
                            let item = self.item();
                            let met = item.kernel(constraint.holds(
                                physical.clocks(),
                                item.bounds(),
                                item.storage(),
                            ))?;
                            if !met {
                                all = false;
                                break;
                            }
                        }
                        if all {
                            holds = true;
                            break;
                        }
                    }
                    if !holds {
                        continue;
                    }
                    let post_geometry = if geometry.region.caps().len() > geometry.live.len() {
                        geometry.post_committed(
                            self.timed,
                            step,
                            self.caps,
                            self.scale,
                            &mut self.admission,
                        )?
                    } else {
                        geometry.post(
                            self.timed,
                            step,
                            self.caps,
                            self.scale,
                            &mut self.admission,
                        )?
                    }
                    .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
                    let post = self.representative_of(step.post(), &post_geometry)?;
                    if self.broken_invariant(&post)? {
                        continue;
                    }
                    if matches!(use_, LawUse::Potential)
                        || (matches!(self.claim.scheduler(), ProbScheduler::Workload(_))
                            && self.physical_class_is_distinct(
                                geometry,
                                &physical_classes,
                                step,
                            )?)
                    {
                        physical_classes.push(step);
                    }
                    // This is a possible post in an original law/window,
                    // not yet an actual position. A losing race's post
                    // must not activate the claim or evaluate P. The
                    // reached Operation observes it before emitting an
                    // actual post edge.
                    let model = self.keyed(|ctx| {
                        system.clone_state_with_budget(step.post(), IdentityLimits::default(), ctx)
                    })?;
                    let position = Position {
                        model: Rc::new(model),
                        geometry: post_geometry,
                        phase,
                        control: GeneralLongRunControl::Ready { held: false },
                        tail: DigitalTail::Running,
                        selected: None,
                        pending: None,
                    };
                    let key = (self.key)(&position, &mut self.admission)?;
                    let fresh =
                        Self::retain_distinct_key(&mut self.admission, &mut distinct, &key)?;
                    if fresh {
                        Self::reserve_capacity(&mut self.admission, &mut posts, 1)?;
                        posts.push(position);
                    }
                }
                if matches!(use_, LawUse::Current)
                    && matches!(self.claim.scheduler(), ProbScheduler::Workload(_))
                    && physical_classes.len() > 1
                {
                    self.refuse_law_posts(
                        physical,
                        &action.identity,
                        &draw.transition,
                        &draw.random,
                        Some(&physical_classes),
                    )?;
                }
                any_post |= !posts.is_empty();
                let retained = Draw {
                    transition: full,
                    random: self.copied_values(&draw.random)?,
                    probability: self.copied_probability(&draw.probability)?,
                    posts,
                    effect: finish_effect(self, draw, &mut physical_classes)?,
                };
                Self::reserve_capacity(&mut self.admission, &mut draws, 1)?;
                draws.push(retained);
            }
            if !any_post {
                continue;
            }
            if matches!(use_, LawUse::Current) {
                if let Some(blocked) = draws.iter().find(|draw| draw.posts.is_empty()) {
                    self.refuse_law_posts(
                        physical,
                        &action.identity,
                        &blocked.transition,
                        &blocked.random,
                        None,
                    )?;
                }
            }
            self.reserve(selected.retained_bytes())?;
            let retained = Law {
                identity: self.identity(&action.identity)?,
                selected,
                schedule,
                draws,
            };
            Self::reserve_capacity(&mut self.admission, laws, 1)?;
            laws.push(retained);
        }
        Ok(())
    }

    #[implements("FR-187-AC-3", "FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn physical_class_is_distinct(
        &mut self,
        geometry: &Geometry,
        classes: &[&fsl_eval::simulation::model::GuardedStep],
        step: &fsl_eval::simulation::model::GuardedStep,
    ) -> Result<bool, Error> {
        for first in classes {
            match self.workload_same_post(geometry, first, step)? {
                Some(true) => return Ok(false),
                Some(false) => {}
                None => {
                    return Err(Error::Kernel(Box::new(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage,
                    )))
                }
            }
        }
        Ok(true)
    }

    /// Enforce Current only for this selected law, retaining every positive draw.
    #[implements("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn validate_current_law(
        &mut self,
        physical: &TimedState,
        geometry: &Geometry,
        law: &mut Law<(
            &ModelTransition,
            Vec<&fsl_eval::simulation::model::GuardedStep>,
        )>,
    ) -> Result<(), Error> {
        self.poll()?;
        if matches!(self.claim.scheduler(), ProbScheduler::Workload(_)) {
            for draw in &mut law.draws {
                let classes = &mut draw.effect.1;
                let mut retained = 0;
                for at in 0..classes.len() {
                    self.poll()?;
                    let step = classes[at];
                    if self.physical_class_is_distinct(geometry, &classes[..retained], step)? {
                        classes[retained] = step;
                        retained += 1;
                    }
                }
                classes.truncate(retained);
                if classes.len() > 1 {
                    self.refuse_law_posts(
                        physical,
                        &law.identity,
                        draw.effect.0,
                        &draw.random,
                        Some(classes),
                    )?;
                }
            }
        }
        if let Some(blocked) = law.draws.iter().find(|draw| draw.posts.is_empty()) {
            self.refuse_law_posts(
                physical,
                &law.identity,
                &blocked.transition,
                &blocked.random,
                None,
            )?;
        }
        Ok(())
    }

    #[implements("FR-187-AC-3", "FR-196-AC-25", "FR-204-AC-45")]
    fn refuse_law_posts(
        &mut self,
        physical: &TimedState,
        identity: &fsl_eval::simulation::model::ScheduledIdentity,
        transition: &ModelTransition,
        random: &[Value],
        classes: Option<&[&fsl_eval::simulation::model::GuardedStep]>,
    ) -> Result<(), Error> {
        let system = self.system;
        let raw = self.keyed(|ctx| {
            system.state_key_bytes_with_budget(physical.discrete(), IdentityLimits::default(), ctx)
        })?;
        let examples = if let Some(classes) = classes {
            let mut examples = Self::retained_buffer(&mut self.admission, classes.len())?;
            for step in classes {
                let bytes = self.keyed(|ctx| {
                    system.state_key_bytes_with_budget(step.post(), IdentityLimits::default(), ctx)
                })?;
                self.poll()?;
                self.reserve(bytes.len().saturating_add(2 * std::mem::size_of::<usize>()))?;
                self.poll()?;
                let key = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
                if examples.contains(&key) {
                    // This diagnostic owner carries model-state examples.
                    // Clock-only ambiguity needs its original timed-key receipt.
                    return Err(Error::Kernel(Box::new(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage,
                    )));
                }
                let at = examples
                    .iter()
                    .position(|known| known > &key)
                    .unwrap_or(examples.len());
                examples.insert(at, key);
            }
            examples.truncate(2);
            examples
        } else {
            Vec::new()
        };
        let transition_copy = self.identity(identity)?;
        let drawn_transition = self.keyed(|ctx| {
            system.clone_transition_with_budget(transition, IdentityLimits::default(), ctx)
        })?;
        let random = self.copied_values(random)?;
        Err(Error::Product(Box::new(ProductRefusal::NotMarkov(
            Box::new(fsl_eval::simulation::model::NotMarkov {
                state: fsl_eval::simulation::StateKey::from_canonical_bytes(raw),
                transition: transition_copy,
                drawn_transition,
                random,
                post_states: match classes {
                    Some(classes) => u64::try_from(classes.len())
                        .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
                    None => 0,
                },
                post_state_examples: examples,
            }),
        ))))
    }
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    #[implements("FR-922-AC-14", "FR-204-AC-45")]
    fn cloned_geometry(&mut self, at: usize) -> Result<Geometry, Error> {
        let old = &self.source.positions[at].geometry;
        let cells = old.region.caps().len();
        let bytes = crate::exact_probabilistic::region::Region::construction_storage_bound(cells);
        if bytes == usize::MAX {
            return Err(ProbabilityDocumentError::KeySizeOverflow.into());
        }
        self.poll()?;
        self.reserve(bytes)?;
        let old = &self.source.positions[at].geometry;
        Ok(Geometry {
            live: Self::copied_scalars(&mut self.admission, &old.live)?,
            region: old.region.clone(),
            corner: Self::copied_scalars(&mut self.admission, &old.corner)?,
        })
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn ready_reference(&mut self, at: usize) -> Result<ProbabilityProductKey, Error> {
        let key = match &self.source.positions[at].control {
            GeneralLongRunControl::Free { ready, .. } => ready,
            GeneralLongRunControl::Ready { .. } => self.source.product.states[at]
                .certificate_state
                .as_ref()
                .expect("interned native key"),
            GeneralLongRunControl::Given { .. }
            | GeneralLongRunControl::Fire { .. }
            | GeneralLongRunControl::Wait { .. }
            | GeneralLongRunControl::Tied { .. }
            | GeneralLongRunControl::Operation { .. } => {
                return Err(ProbabilityDocumentError::MalformedMember("state").into());
            }
        };
        let copied = Self::copy_key_bytes(&mut self.admission, key.as_bytes())?;
        Ok(ProbabilityProductKey::from_canonical_bytes(copied))
    }

    #[implements("FR-196-AC-30")]
    #[implements("FR-204-AC-45")]
    fn start_free(
        &mut self,
        at: usize,
        tail: DigitalTail,
        action: Option<ProductAction>,
    ) -> Result<(), Error> {
        let mut geometry = self.cloned_geometry(at)?;
        let mut caps = Self::copied_scalars(&mut self.admission, geometry.region.caps())?;
        let physical = geometry.live.len();
        Self::reserve_capacity(&mut self.admission, &mut caps, 1)?;
        caps.push(1);
        let mut origins = Self::retained_buffer(&mut self.admission, physical)?;
        Self::collection_work(&mut self.admission, Some(physical))?;
        origins.extend((0..physical).map(Some));
        Self::reserve_capacity(&mut self.admission, &mut origins, 1)?;
        origins.push(None);
        let (region, corner) = geometry
            .region
            .post_at_corner(&geometry.corner, &caps, &origins, &[(physical, 0)])
            .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
        geometry.region = region;
        geometry.corner = corner;
        let held = self.source.positions[at].control.held();
        let ready = self.ready_reference(at)?;
        let target = Position {
            model: Rc::clone(&self.source.positions[at].model),
            geometry,
            phase: self.source.positions[at].phase,
            control: GeneralLongRunControl::Free { held, ready },
            tail,
            selected: None,
            pending: None,
        };
        let zero = self.zero.clone();
        match action {
            Some(action) => self.certain_edge(at, target, false, action, zero),
            None => self.post_action(at, target, zero, false, None),
        }
    }

    #[implements("FR-196-AC-29", "FR-204-AC-45")]
    fn representative_of(
        &mut self,
        model: &ModelSimState,
        geometry: &Geometry,
    ) -> Result<TimedState, Error> {
        let count = self.timed.places().len();
        let dimensions = geometry.region.caps().len();
        self.poll()?;
        let ranks = u64::try_from(geometry.corner.len())
            .ok()
            .and_then(|value| value.checked_add(1))
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        if geometry
            .region
            .caps()
            .iter()
            .any(|cap| cap.checked_mul(ranks).is_none())
        {
            return Err(ProbabilityDocumentError::KeySizeOverflow.into());
        }
        let bytes = count
            .checked_mul(std::mem::size_of::<Q>())
            .and_then(|bytes| {
                dimensions
                    .checked_mul(
                        std::mem::size_of::<
                            fsl_replay_base::probability_certificate::region_key::types::ClockPlace,
                        >() + std::mem::size_of::<(u64, u64)>(),
                    )
                    .and_then(|extra| bytes.checked_add(extra))
            })
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        self.reserve(bytes)?;
        let mut values = Vec::with_capacity(count);
        for _ in 0..count {
            let item = self.item();
            values.push(item.kernel(self.zero.checked_copy(item.bounds(), item.storage()))?);
        }
        for (slot, (numerator, denominator)) in
            geometry.live.iter().zip(geometry.region.representative())
        {
            let numerator = Integer::from(numerator);
            let denominator = Integer::from(denominator);
            let scale = Integer::from(self.scale);
            // These u64 inputs are inline in the existing integer owner.
            // Admit their representation before normalization or division.
            for integer in [&numerator, &denominator, &scale] {
                self.admission
                    .integer(integer)
                    .map_err(|_| Error::Document(self.admission.denied()))?;
            }
            if denominator.is_zero() {
                return Err(ProbabilityDocumentError::MalformedMember("clocks").into());
            }
            // (n / d) / scale = n / (d * scale), the one reduction.
            let divisor = self.item().integer_arithmetic(
                filament_exact::IntegerArithmetic::Multiply(&denominator, &scale),
            )?;
            let item = self.item();
            let value = item.kernel(Rational::from_parts(
                &numerator,
                &divisor,
                item.bounds(),
                item.storage(),
            ))?;
            super::check_scalar(value.max_part_bits(), self.limits.scalar_bits)?;
            *values
                .get_mut(*slot)
                .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))? = value;
        }
        let system = self.system;
        let model = self
            .keyed(|ctx| system.clone_state_with_budget(model, IdentityLimits::default(), ctx))?;
        let item = self.item();
        let valuation = item.kernel(ClockValuation::new(values, item.bounds(), item.storage()))?;
        Ok(TimedState::new(model, valuation))
    }

    #[implements("FR-922-AC-13", "FR-196-AC-30")]
    fn wait_target(
        &mut self,
        at: usize,
        region: super::super::super::super::region::Region,
        corner: Vec<u64>,
        unit: bool,
    ) -> Result<(), Error> {
        let mut geometry = self.cloned_geometry(at)?;
        geometry.region = region;
        geometry.corner = corner;
        let model = Rc::clone(&self.source.positions[at].model);
        let physical = self.representative_of(&model, &geometry)?;
        if self.broken_invariant(&physical)? {
            return Ok(());
        }
        let held = self.source.positions[at].control.held();
        let ready = self.ready_reference(at)?;
        let old_tail = self.source.positions[at].tail;
        let tail = if old_tail == DigitalTail::Running {
            old_tail
        } else {
            DigitalTail::IdleDelayed
        };
        let target = Position {
            model,
            geometry,
            phase: self.source.positions[at].phase,
            control: GeneralLongRunControl::Free { held, ready },
            tail,
            selected: None,
            pending: None,
        };
        if unit {
            let scale = self.item().from_integer(&Integer::from(self.scale))?;
            let elapsed = self
                .item()
                .div(&self.one, &scale)?
                .ok_or(ProbabilityDocumentError::MalformedMember("scale"))?;
            let choice = if old_tail == DigitalTail::Running {
                ProductAction::UnitDelay
            } else {
                ProductAction::IdleDelay
            };
            self.certain_edge(at, target, false, choice, elapsed)
        } else {
            let zero = self.zero.clone();
            self.post_action(at, target, zero, false, None)
        }
    }

    #[implements("FR-922-AC-13", "FR-196-AC-30")]
    fn free_waits(&mut self, at: usize) -> Result<(), Error> {
        if admitted_urgent(
            self.timed,
            &self.source.positions[at].model,
            &mut self.admission,
        )? {
            return Ok(());
        }
        let geometry = &self.source.positions[at].geometry;
        let zero_move = geometry.region.successor_at_corner(&geometry.corner);
        let unit_move = geometry.region.unit_corner(&geometry.corner);
        if let Some(region) = zero_move {
            let corner = self.source.positions[at].geometry.corner.clone();
            self.wait_target(at, region, corner, false)?;
        }
        if let Some(corner) = unit_move {
            let region = self.source.positions[at].geometry.region.clone();
            self.wait_target(at, region, corner, true)?;
        }
        Ok(())
    }

    #[implements("FR-196-AC-30", "FSpec-FR-725-AC-16")]
    fn idle_observe(&mut self, at: usize) -> Result<(), Error> {
        let old = &self.source.positions[at].geometry;
        if old.region.places().last()
            != Some(
                &fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated,
            )
        {
            return Ok(());
        }
        let dimensions = old.live.len();
        let caps = old.region.caps()[..dimensions].to_vec();
        let origins = (0..dimensions).map(Some).collect::<Vec<_>>();
        let (region, corner) = old
            .region
            .post_at_corner(&old.corner, &caps, &origins, &[])
            .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
        let geometry = Geometry {
            live: old.live.clone(),
            region,
            corner,
        };
        let model = Rc::clone(&self.source.positions[at].model);
        let physical = self.representative_of(&model, &geometry)?;
        let (phase, held) = self.observe(&physical, self.source.positions[at].phase)?;
        let zero = self.zero.clone();
        self.certain_edge(
            at,
            Position {
                model,
                geometry,
                phase,
                control: GeneralLongRunControl::Ready { held },
                tail: DigitalTail::IdleReady,
                selected: None,
                pending: None,
            },
            true,
            ProductAction::IdleObserve,
            zero,
        )
    }

    /// A missing accounting continuation has no terminal payoff. A physical
    /// lock additionally requires an empty ORIGINAL race inventory and the
    /// original timed owner's terminal proof, before checking this endpoint.
    /// A strict invariant bound that time only approaches is no attained
    /// endpoint, with or without operations elsewhere (FR-204-AC-44).
    #[implements("FR-204-AC-44", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn physical_lock(&mut self, at: usize) -> Result<bool, Error> {
        let GeneralLongRunControl::Free { ready, .. } = &self.source.positions[at].control else {
            return Ok(false);
        };
        if self.source.positions[at].tail != DigitalTail::Running {
            return Ok(false);
        }
        let ready = Self::known_id(&self.known, &mut self.admission, ready.as_bytes())?
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        if !self.current_windows(ready)?.is_empty() {
            return Ok(false);
        }
        let geometry = self.cloned_geometry(ready)?;
        let model = Rc::clone(&self.source.positions[ready].model);
        let original = self.representative_of(&model, &geometry)?;
        let locked = {
            let item = self.admission.item_mut();
            self.timed.time_lock_attained(&original, item.ctx_mut())
        };
        if locked? != Some(true) {
            return Ok(false);
        }
        let model = Rc::clone(&self.source.positions[at].model);
        if admitted_quiescent(self.timed, &model, &mut self.admission)?
            || !self.laws(at)?.is_empty()
        {
            return Ok(false);
        }
        Ok(admitted_urgent(self.timed, &model, &mut self.admission)?
            || !admitted_invariants(self.timed, &model, &mut self.admission)?.is_empty())
    }
}

/// Build the original stage relation, drawing any complete Given vector
/// before free proposals and retaining each original activation history.
/// Workload dispatch retains its original Ready identity shares.
/// `key` is the shared native wire owner's caller-funded projection only.
#[implements("FR-196-AC-30", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
pub(super) fn every_free<'b, 's, 'm, 'a, A, K>(
    subject: Subject<'b, 's, 'm>,
    limits: ProbabilityDocumentLimits,
    cancel: &'b Cancel,
    admission: A,
    key: K,
) -> Result<Source, Error>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    let Subject {
        timed,
        claim,
        instance,
        binding,
        activation,
        grid,
    } = subject;
    let system = timed.system();
    let Grid { caps, scale } = grid;
    let scale = *scale;
    let ProbForm::LongRunFraction {
        predicate,
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form()
    else {
        return Err(Error::Product(Box::new(ProductRefusal::TimedFormShape {
            span: claim.facts().span(),
            claim: claim.claim().occurrence().cloned(),
            member: fsl_semantics::check::timed_form_member_path(claim.claim()),
        })));
    };
    if !matches!(
        timed.source().source(),
        filament_checked::model::temporal::TimeSourceKind::Dense
    ) {
        return Err(Error::Product(Box::new(ProductRefusal::TimedFormShape {
            span: claim.facts().span(),
            claim: claim.claim().occurrence().cloned(),
            member: fsl_semantics::check::timed_form_member_path(claim.claim()),
        })));
    }
    if scale == 0 || caps.len() != timed.places().len() {
        return Err(ProbabilityDocumentError::MalformedMember("clocks").into());
    }
    let fairness_operations = claim
        .fairness()
        .iter()
        .map(|constraint| {
            system
                .operation_text(
                    constraint.operation().declaring_type(),
                    constraint.operation().name(),
                )
                .map(
                    |text| super::super::super::super::FairnessOperationIdentity {
                        operation: constraint.operation().clone(),
                        text: text.to_owned(),
                    },
                )
                .ok_or(ProbabilityDocumentError::ObjectiveMismatch)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let source = Source {
        product: ProbProduct {
            states: Vec::new(),
            kind: ProductKind::Mdp,
            edges: Vec::new(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations,
            fairness: claim.fairness().to_vec(),
        },
        positions: Vec::new(),
        enabled: Vec::new(),
        observations: SourceSet::new(true),
        dead: Vec::new(),
        residual_choice: matches!(claim.scheduler(), ProbScheduler::Every),
        physical_locks: Vec::new(),
        continuation: None,
    };
    let (one, zero, no_rewards) = {
        let item = admission.item();
        (item.one()?, item.zero()?, item.boxed(Vec::new())?)
    };
    let mut builder = Builder {
        system,
        timed,
        predicate,
        claim,
        activation,
        binding,
        instance,
        caps,
        scale,
        limits,
        cancel,
        admission,
        key,
        one,
        zero,
        no_rewards,
        source,
        known: SourceMap::new(true),
        pending: VecDeque::new(),
        windows: Vec::new(),
    };
    let initial_states = {
        let item = builder.admission.item();
        timed.initial_with_budget(IdentityLimits::default(), &item.ctx())
    };
    let initial_states = initial_states
        .map_err(|error| Error::Document(builder.admission.expansion_refusal(error)))?;
    for (ordinal, initial) in initial_states.into_iter().enumerate() {
        builder.visit()?;
        builder.reserve(
            timed
                .places()
                .len()
                .saturating_mul(std::mem::size_of::<usize>()),
        )?;
        let mut live = Vec::with_capacity(timed.places().len());
        for (at, place) in timed.places().iter().enumerate() {
            if admitted_live(timed, place, initial.discrete(), &mut builder.admission)? {
                live.push(at);
            }
        }
        if live.iter().any(|at| {
            initial
                .clocks()
                .get(*at)
                .is_none_or(|value| !value.is_zero())
        }) {
            return Err(ProbabilityDocumentError::ObjectiveMismatch.into());
        }
        builder.reserve(
            live.len()
                .saturating_mul(
                    2 * std::mem::size_of::<u64>()
                        + std::mem::size_of::<
                            fsl_replay_base::probability_certificate::region_key::types::ClockPlace,
                        >(),
                )
                .saturating_add(
                    super::super::super::super::region::Region::construction_storage_bound(
                        live.len(),
                    ),
                ),
        )?;
        let live_caps = live.iter().map(|at| caps[*at]).collect::<Vec<_>>();
        let places = vec![
                fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(0);
                live.len()
            ];
        let region = super::super::super::super::region::Region::of(&live_caps, &places)
            .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
        let (phase, held) =
            builder.observe(&initial, activation.map(|_| ActivationPhase::Waiting))?;
        let geometry = Geometry {
            corner: vec![0; live.len()],
            live,
            region,
        };
        let (model, _) = initial.into_parts();
        builder.reserve(std::mem::size_of::<ModelSimState>() + 2 * std::mem::size_of::<usize>())?;
        let position = Position {
            model: Rc::new(model),
            geometry,
            phase,
            control: GeneralLongRunControl::Ready { held },
            tail: DigitalTail::Running,
            selected: None,
            pending: None,
        };
        let at = builder.intern(position)?;
        Builder::<A, K>::reserve_capacity(
            &mut builder.admission,
            &mut builder.source.product.initial,
            1,
        )?;
        builder.source.product.initial.push((
            u32::try_from(ordinal).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
            builder
                .instance
                .as_ref()
                .map(|instance| {
                    Builder::<A, K>::copy_owned_instance(instance, &mut builder.admission)
                })
                .transpose()?,
            ProbStateId(at),
        ));
    }
    builder.expand_pending()?;
    builder.qualify_free_prefixes()?;
    builder.mark_zero_time_locks()?;
    Ok(builder.source)
}

/// Construct keys from the original source owners without JSON staging.
#[implements("FR-196-AC-28", "FR-196-AC-30", "FR-204-AC-45")]
pub fn every_free_native<'b, 's, 'm, 'a, A: FundedProbability<'a>>(
    subject: Subject<'b, 's, 'm>,
    limits: ProbabilityDocumentLimits,
    cancel: &'b Cancel,
    mut admission: A,
) -> Result<Source, Error> {
    let timed = subject.timed;
    let grid = subject.grid;
    let keys = key::NativeKeys::new(
        timed,
        (&grid.caps, grid.scale),
        subject.binding,
        subject.activation,
        IdentityLimits::default(),
        &mut admission,
    )?;
    every_free(subject, limits, cancel, admission, |position, budget| {
        keys.key(timed, position, budget, cancel)
    })
}

#[cfg(feature = "test-support")]
#[path = "source/scenario_tests.rs"]
mod tests;

#[cfg(feature = "test-support")]
#[path = "source/potential_law_tests.rs"]
mod potential_law_tests;

#[cfg(feature = "test-support")]
#[path = "source/observation_index_tests.rs"]
mod observation_index_tests;

#[cfg(feature = "test-support")]
#[path = "source/planner_buffer_tests.rs"]
mod planner_buffer_tests;

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    tests::run_scenario(name, scenario)
        || potential_law_tests::run_scenario(name, scenario)
        || observation_index_tests::run_scenario(name, scenario)
        || locks::run_scenario(name, scenario)
        || law_cell::run_scenario(name, scenario)
        || planner::run_scenario(name, scenario)
        || given::run_scenario(name, scenario)
        || free::run_scenario(name, scenario)
        || continuation::run_scenario(name, scenario)
        || workload::run_scenario(name, scenario)
        || planner_buffer_tests::run_scenario(name, scenario)
}

impl From<crate::exact_probabilistic::item::Fail> for Error {
    fn from(fail: crate::exact_probabilistic::item::Fail) -> Self {
        Self::Product(Box::new(fail.into()))
    }
}
