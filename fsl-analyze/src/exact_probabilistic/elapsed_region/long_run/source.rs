// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer expansion of original region-corner positions and workload laws.
//!
//! The graph keeps actual source regions, observations and current draws.
//! Its construction grants neither a numerical envelope nor a source lock.

use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;

use ix_trace_rs::implements;

use filament_checked::model::probabilistic::Weighting;
use filament_exact::{
    Cancel, Integer, IntegerDecimalBudget, ObjectReference, Rational, Reservation, Value,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    ClockValuation, ModelKeyBudget, ModelKeyError, ModelSimState, ModelSystem, PredicateReading,
    TimedState, TimedStop, TimedSystem,
};
use fsl_replay::{
    ActivationPhase, DigitalTail, GeneralLongRunControl, ProbabilityDocumentError,
    ProbabilityDocumentLimit, ProbabilityDocumentLimits, ProbabilityKeyAdmission,
    ProbabilityProductKey, Schedule,
};
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::ClaimActivation;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;

use super::super::super::super::{
    ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction, ProductKind, ProductRefusal,
};
use super::super::super::source_collections::{SourceMap, SourceSet};
use super::super::super::Builder as DigitalBuilder;
use super::{grid::Grid, Geometry};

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
pub(crate) use free::support_predecessors;
pub(in crate::exact_probabilistic) use workload::original_ready_probabilities;

#[path = "source/locks.rs"]
mod locks;

#[path = "source/continuation.rs"]
mod continuation;

#[path = "source/persistent.rs"]
mod persistent;

#[implements("FR-204-AC-45")]
fn admitted_invariants(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<Vec<fsl_eval::simulation::model::PlaceConstraint>, Error> {
    let cancel = admission.cancel();
    Ok(timed
        .invariants_with_budget(state, IdentityLimits::default(), admission, cancel)
        .map_err(|error| Error::Document(admission.refusal(error)))??)
}

#[implements("FR-204-AC-45")]
fn admitted_urgent(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<bool, Error> {
    let cancel = admission.cancel();
    Ok(timed
        .is_urgent_with_budget(state, IdentityLimits::default(), admission, cancel)
        .map_err(|error| Error::Document(admission.refusal(error)))??)
}

#[implements("FR-204-AC-45")]
fn admitted_quiescent(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<bool, Error> {
    let cancel = admission.cancel();
    Ok(timed
        .is_quiescent_with_budget(state, IdentityLimits::default(), admission, cancel)
        .map_err(|error| Error::Document(admission.refusal(error)))??)
}

#[implements("FR-204-AC-45")]
fn admitted_live(
    timed: &TimedSystem<'_, '_>,
    place: &fsl_eval::simulation::model::ClockPlace,
    state: &ModelSimState,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<bool, Error> {
    let cancel = admission.cancel();
    timed
        .live_with_budget(place, state, IdentityLimits::default(), admission, cancel)
        .map_err(|error| Error::Document(admission.refusal(error)))
}

#[implements("FR-204-AC-45")]
fn capacity_request(
    admission: &mut ProbabilityKeyAdmission<'_>,
    bytes: Option<usize>,
) -> Result<(), ModelKeyError> {
    let bytes = bytes.ok_or(ModelKeyError::SizeOverflow)?;
    let units = u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
    admission.work(units).map_err(|_| ModelKeyError::Denied)?;
    admission.reserve(bytes).map_err(|_| ModelKeyError::Denied)
}

#[implements("FR-204-AC-45")]
pub(crate) fn reserve_capacity<T>(
    admission: &mut ProbabilityKeyAdmission<'_>,
    values: &mut Vec<T>,
    additional: usize,
) -> Result<(), ProbabilityDocumentError> {
    admission
        .work(1)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let mut reserve = |bytes| capacity_request(admission, bytes);
    let result = DigitalBuilder::reserve_source_capacity_with(
        values,
        additional,
        &mut Some((&mut reserve, &mut |error| error)),
    );
    result.map_err(|error| admission.refusal(error))
}

#[implements("FR-204-AC-45")]
pub(crate) fn collection_work(
    admission: &mut ProbabilityKeyAdmission<'_>,
    units: Option<usize>,
) -> Result<(), ProbabilityDocumentError> {
    let units = units
        .and_then(|units| u64::try_from(units).ok())
        .ok_or_else(|| admission.refusal(ModelKeyError::SizeOverflow))?;
    admission
        .work(units)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))
}

/// Original timed subject and its already-derived source grid.
pub(crate) struct Subject<'b, 's, 'm> {
    pub(crate) timed: &'b TimedSystem<'s, 'm>,
    pub(crate) claim: fsl_replay::ClaimRef<'b>,
    pub(crate) instance: Option<ModelInstance>,
    pub(crate) binding: Option<&'b ObjectReference>,
    pub(crate) activation: Option<&'b ObjectReference>,
    pub(crate) grid: &'b Grid,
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
pub(crate) struct Source {
    pub(crate) product: ProbProduct,
    pub(super) positions: Vec<Position>,
    /// One full scheduled identity per current physical enabledness label.
    pub(super) enabled: Vec<Vec<ModelTransition>>,
    /// Actual post/qualified-idle observations only, indexed by product edge.
    pub(super) observations: SourceSet<usize>,
    /// Source dead ends, awaiting original physical continuation classification.
    pub(crate) dead: Vec<ProbStateId>,
    /// Original scheduler freedom, independent of abstract corner choices.
    pub(crate) residual_choice: bool,
    /// Independently proved physical source locks, distinct from numeric zero suffixes.
    physical_locks: Vec<ProbStateId>,
    /// The separately reconstructed model-only continuation, built on demand.
    continuation: Option<super::super::SourceGraph>,
}

impl Source {
    #[implements("FR-196-AC-15", "FSpec-FR-725-AC-15")]
    pub(crate) fn active(&self, state: ProbStateId) -> bool {
        self.positions
            .get(state.index())
            .is_some_and(|position| position.phase == Some(ActivationPhase::Active))
    }

    /// A proved source lock may end a Waiting run at its original initial or
    /// actual observed position. Virtual stages and a pending argument draw
    /// never supply another opportunity to discard the run.
    #[implements("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-44", "FSpec-FR-725-AC-15")]
    #[implements("FSpec-FR-421-AC-19")]
    pub(crate) fn waiting_physical_end(
        &self,
        state: ProbStateId,
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<bool, Error> {
        admission
            .work(
                u64::try_from(self.physical_locks.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            )
            .map_err(|_| Error::Document(admission.refusal(ModelKeyError::Denied)))?;
        Ok(self.physical_locks.contains(&state) && self.waiting_end_position(state, admission)?)
    }

    #[implements("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-44", "FSpec-FR-725-AC-15")]
    #[implements("FR-204-AC-45")]
    pub(crate) fn waiting_end_position(
        &self,
        state: ProbStateId,
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<bool, Error> {
        let mut visit = || {
            admission
                .work(1)
                .map_err(|_| Error::Document(admission.refusal(ModelKeyError::Denied)))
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
    pub(crate) fn model_at(&self, state: ProbStateId) -> Option<&ModelSimState> {
        self.positions
            .get(state.index())
            .map(|position| position.model.as_ref())
    }

    #[implements("FR-196-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    pub(crate) fn schedule_for(
        &self,
        state: ProbStateId,
        choice: &ProductAction,
    ) -> Option<&Schedule> {
        let mut selected = None;
        for edge in self.product.edges.iter().filter(|edge| {
            edge.from == state
                && super::super::super::super::unbounded::same_action(&edge.choice, choice)
                && edge.probability > zero()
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
    pub(crate) fn accepting_components(
        &self,
        meter: &mut filament_exact::Meter,
        cancel: &Cancel,
    ) -> Result<Vec<Vec<usize>>, crate::exact_probabilistic::FairProductError> {
        use crate::exact_probabilistic::fair::{
            source_fair_components_with_meter, SourceFairObligation,
        };
        use crate::exact_probabilistic::unbounded::{charge_refinement_work, Graph};
        let graph = Graph::new(&self.product)?;
        let actual_observation = |edge: &ProbEdge| {
            matches!(
                self.positions[edge.from.index()].control,
                GeneralLongRunControl::Operation { .. }
            ) || matches!(edge.choice, ProductAction::IdleObserve)
        };
        for (index, edge) in self.product.edges.iter().enumerate() {
            charge_refinement_work(meter, cancel)?;
            if self
                .observations
                .get_by(&index, &mut |left, right| {
                    charge_refinement_work(meter, cancel)?;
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
            charge_refinement_work(meter, cancel)?;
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
                        charge_refinement_work(meter, cancel)?;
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
                    charge_refinement_work(meter, cancel)?;
                    let mut active = false;
                    for identity in &self.enabled[state.index()] {
                        charge_refinement_work(meter, cancel)?;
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
                            charge_refinement_work(meter, cancel)?;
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
        let components =
            source_fair_components_with_meter(&self.product, &obligations, meter, cancel)?;
        let mut accepting = Vec::new();
        for component in components {
            let members: BTreeSet<_> = component.iter().copied().collect();
            let mut elapsed = false;
            let mut observed = false;
            for state in &component {
                for choice in &graph.choices[*state] {
                    let mut internal = true;
                    for edge in &choice.edges {
                        charge_refinement_work(meter, cancel)?;
                        internal &= members.contains(&edge.to.index());
                    }
                    if !internal {
                        continue;
                    }
                    for edge in &choice.edges {
                        charge_refinement_work(meter, cancel)?;
                        elapsed |= edge.elapsed > zero();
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
pub(crate) enum Error {
    Document(ProbabilityDocumentError),
    Timed(TimedStop),
    Product(ProductRefusal),
    Kernel(super::super::super::super::reset_long_run::BuildError),
}

impl From<super::super::super::super::reset_long_run::BuildError> for Error {
    fn from(value: super::super::super::super::reset_long_run::BuildError) -> Self {
        Self::Kernel(value)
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
    probability: Rational,
    posts: Vec<Position>,
    effect: E,
}

struct Builder<'b, 's, 'm, 'a, K> {
    system: &'s ModelSystem<'m>,
    timed: &'b TimedSystem<'s, 'm>,
    predicate: &'b CheckedPredicate,
    claim: fsl_replay::ClaimRef<'b>,
    activation: Option<&'b ObjectReference>,
    binding: Option<&'b ObjectReference>,
    instance: Option<ModelInstance>,
    caps: &'b [u64],
    scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &'b Cancel,
    admission: ProbabilityKeyAdmission<'a>,
    key: K,
    source: Source,
    known: SourceMap<Vec<u8>, usize>,
    pending: VecDeque<usize>,
    // An original Ready fixes the whole current race inventory. Given draws
    // and virtual waits consult it without rebuilding its lawful windows.
    windows: Vec<Option<Rc<Vec<planner::Window>>>>,
}

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    #[implements("FR-196-AC-30", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    fn expand_pending(&mut self) -> Result<(), Error> {
        while let Some(at) = self.pending.pop_front() {
            self.work(1)?;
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

    #[implements("FR-203-AC-29", "FR-204-AC-45")]
    fn work(&mut self, units: u64) -> Result<(), Error> {
        self.admission
            .work(units)
            .map_err(|_| Error::Document(self.admission.refusal(ModelKeyError::Denied)))
    }

    #[implements("FR-203-AC-29", "FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), Error> {
        self.admission
            .reserve(bytes)
            .map_err(|_| Error::Document(self.admission.refusal(ModelKeyError::Denied)))
    }

    #[implements("FR-204-AC-45")]
    fn reserve_capacity<T>(
        admission: &mut ProbabilityKeyAdmission<'_>,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), Error> {
        reserve_capacity(admission, values, additional).map_err(Error::Document)
    }

    #[implements("FR-204-AC-45")]
    fn reserve_queue_capacity<T>(
        admission: &mut ProbabilityKeyAdmission<'_>,
        values: &mut VecDeque<T>,
        additional: usize,
    ) -> Result<(), Error> {
        admission
            .work(1)
            .map_err(|_| Error::Document(admission.refusal(ModelKeyError::Denied)))?;
        let mut reserve = |bytes| capacity_request(admission, bytes);
        let result = DigitalBuilder::reserve_source_queue_capacity_with(
            values,
            additional,
            &mut Some((&mut reserve, &mut |error| error)),
        );
        result.map_err(|error| Error::Document(admission.refusal(error)))
    }

    #[implements("FR-204-AC-45")]
    fn retained_buffer<T>(
        admission: &mut ProbabilityKeyAdmission<'_>,
        count: usize,
    ) -> Result<Vec<T>, Error> {
        let mut values = Vec::new();
        Self::reserve_capacity(admission, &mut values, count)?;
        Ok(values)
    }

    #[implements("FR-204-AC-45")]
    fn copied_scalars<T: Copy>(
        admission: &mut ProbabilityKeyAdmission<'_>,
        original: &[T],
    ) -> Result<Vec<T>, Error> {
        let mut values = Self::retained_buffer(admission, original.len())?;
        Self::collection_work(admission, Some(original.len()))?;
        values.extend_from_slice(original);
        Ok(values)
    }

    #[implements("FR-204-AC-45")]
    fn collection_work(
        admission: &mut ProbabilityKeyAdmission<'_>,
        units: Option<usize>,
    ) -> Result<(), Error> {
        collection_work(admission, units).map_err(Error::Document)
    }

    #[implements("FR-204-AC-45")]
    fn compare_key_bytes(
        admission: &mut ProbabilityKeyAdmission<'_>,
        left: &[u8],
        right: &[u8],
    ) -> Result<std::cmp::Ordering, Error> {
        Self::collection_work(admission, left.len().min(right.len()).checked_add(1))?;
        Ok(left.cmp(right))
    }

    #[implements("FR-204-AC-45")]
    fn known_id(
        known: &SourceMap<Vec<u8>, usize>,
        admission: &mut ProbabilityKeyAdmission<'_>,
        key: &[u8],
    ) -> Result<Option<usize>, Error> {
        Ok(known
            .get_borrowed_by(key, &mut |left, right| {
                Self::compare_key_bytes(admission, left, right)
            })?
            .copied())
    }

    #[implements("FR-204-AC-45")]
    fn copy_schedule(
        schedule: &Schedule,
        admission: &mut ProbabilityKeyAdmission<'_>,
        cancel: &Cancel,
    ) -> Result<Schedule, Error> {
        Schedule::read_canonical_with_budget(
            schedule.as_bytes(),
            IdentityLimits::default(),
            admission,
            cancel,
        )
        .map_err(|error| Error::Document(admission.refusal(error)))
    }

    #[implements("FR-204-AC-45")]
    fn copy_key_bytes(
        admission: &mut ProbabilityKeyAdmission<'_>,
        bytes: &[u8],
    ) -> Result<Vec<u8>, Error> {
        Self::collection_work(admission, Some(bytes.len()))?;
        let mut copied = Vec::new();
        Self::reserve_capacity(admission, &mut copied, bytes.len())?;
        copied.extend_from_slice(bytes);
        Ok(copied)
    }

    #[implements("FR-204-AC-45")]
    fn retain_distinct_key(
        admission: &mut ProbabilityKeyAdmission<'_>,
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
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<ModelInstance, Error> {
        DigitalBuilder::copy_source_instance_with(instance, |text| {
            String::from_utf8(Self::copy_key_bytes(admission, text.as_bytes())?)
                .map_err(|_| Error::Document(ProbabilityDocumentError::MalformedMember("binding")))
        })
    }

    #[implements("FR-196-AC-30", "FR-204-AC-45")]
    fn copy_post_key(
        instance: Option<&ModelInstance>,
        key: ProbabilityProductKey,
        admission: &mut ProbabilityKeyAdmission<'_>,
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
            .reserve(std::mem::size_of::<ProbKey>())
            .map_err(|_| Error::Document(admission.refusal(ModelKeyError::Denied)))?;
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
        self.work(1)?;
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
        self.work(1)?;
        let arguments = match (self.claim.activation().is_each(), self.activation, phase) {
            (false, None, None) => Vec::new(),
            (true, Some(instance), Some(_)) => {
                self.reserve(std::mem::size_of::<Value>())?;
                vec![Value::Reference(instance.clone())]
            }
            _ => return Err(ProbabilityDocumentError::ObjectiveMismatch.into()),
        };
        let mut next = phase;
        if phase == Some(ActivationPhase::Waiting) {
            let active = match self.claim.claim().activation().guard() {
                None => true,
                Some(guard) => {
                    self.work(1)?;
                    let mut readings = self.system.state_predicates_bound_with_cancel(
                        state.discrete(),
                        &[(guard, self.binding, arguments.clone())],
                        self.cancel,
                    )?;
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
                            return Err(Error::Product(ProductRefusal::PredicateShared(cause)))
                        }
                    }
                }
            };
            if !active {
                return Ok((next, false));
            }
            next = Some(ActivationPhase::Active);
        }
        let readings = self.timed.claim_readings_bound_with_cancel(
            state,
            &[(self.predicate, self.binding, arguments)],
            self.cancel,
        )?;
        match readings.first() {
            Some(reading) => match reading.at(state.clocks()) {
                PredicateReading::True => Ok((next, true)),
                PredicateReading::False => Ok((next, false)),
                PredicateReading::Undefined { cause, .. } => {
                    Err(ProbabilityDocumentError::UndefinedPredicate(cause).into())
                }
                PredicateReading::Refused(outcome) => {
                    Err(Error::Product(ProductRefusal::PredicateShared(outcome)))
                }
            },
            None => Err(ProbabilityDocumentError::MalformedMember("predicate_states").into()),
        }
    }

    #[implements("FR-196-AC-28", "FR-196-AC-30")]
    fn post_action(
        &mut self,
        from: usize,
        target: Position,
        elapsed: Rational,
        actual: bool,
        identity: Option<fsl_eval::simulation::model::ScheduledIdentity>,
    ) -> Result<(), Error> {
        let key = (self.key)(&target, &mut self.admission)?;
        let action = ProductAction::PostState(Self::copy_post_key(
            self.instance.as_ref(),
            key,
            &mut self.admission,
        )?);
        self.edge(target, actual, |to| ProbEdge {
            from: ProbStateId(from),
            to,
            choice: action,
            action: identity,
            draw: None,
            probability: one(),
            elapsed,
            rewards: Vec::new(),
        })
    }
}

fn one() -> Rational {
    Rational::from_integer(Integer::from(1_u64))
}
fn zero() -> Rational {
    Rational::from_integer(Integer::from(0_u64))
}

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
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
        for law in laws {
            if complete_only && !self.has_complete_draws(law)? {
                continue;
            }
            let selected = self
                .system
                .clone_transition_with_budget(
                    &law.selected,
                    IdentityLimits::default(),
                    &mut self.admission,
                    self.cancel,
                )
                .map_err(|error| Error::Document(self.admission.refusal(error)))?;
            Self::reserve_capacity(&mut self.admission, &mut self.source.enabled[at], 1)?;
            self.source.enabled[at].push(selected);
        }
        Ok(())
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn has_complete_draws<E>(&mut self, law: &Law<E>) -> Result<bool, Error> {
        for draw in &law.draws {
            self.work(1)?;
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
                self.work(
                    u64::try_from(
                        due.as_bytes()
                            .len()
                            .min(law.schedule.as_bytes().len())
                            .checked_add(1)
                            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?,
                    )
                    .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
                )?;
                if due == &law.schedule && self.has_complete_draws(law)? {
                    return Ok(Some(index));
                }
            }
        }
        Ok(None)
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn selected(&mut self, at: usize) -> Result<ModelTransition, Error> {
        let selected = self.source.positions[at]
            .selected
            .as_ref()
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        self.system
            .clone_transition_with_budget(
                selected,
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn identity(
        &mut self,
        identity: &fsl_eval::simulation::model::ScheduledIdentity,
    ) -> Result<fsl_eval::simulation::model::ScheduledIdentity, Error> {
        self.system
            .clone_scheduled_identity_with_budget(
                identity,
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn copied_values(&mut self, values: &[Value]) -> Result<Vec<Value>, Error> {
        self.work(
            u64::try_from(values.len()).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
        )?;
        let bytes = values
            .len()
            .checked_mul(std::mem::size_of::<Value>())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        self.reserve(bytes)?;
        let mut copied = Vec::new();
        copied.try_reserve_exact(values.len()).map_err(|_| {
            ProbabilityDocumentError::KeyEncoding(
                fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
            )
        })?;
        for value in values {
            copied.push(
                self.system
                    .clone_value_with_budget(
                        value,
                        IdentityLimits::default(),
                        &mut self.admission,
                        self.cancel,
                    )
                    .map_err(|error| Error::Document(self.admission.refusal(error)))?,
            );
        }
        Ok(copied)
    }

    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn copied_probability(&mut self, value: &Rational) -> Result<Rational, Error> {
        self.system
            .clone_rational_with_budget(
                value,
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))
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
                self.edge(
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
                    |to| ProbEdge {
                        from: ProbStateId(at),
                        to,
                        choice: ProductAction::EnterIdleTail,
                        action: None,
                        draw: None,
                        probability: one(),
                        elapsed: zero(),
                        rewards: Vec::new(),
                    },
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
                self.edge(target, false, |to| ProbEdge {
                    from: ProbStateId(at),
                    to,
                    choice: ProductAction::EnterIdleTail,
                    action: None,
                    draw: None,
                    probability: one(),
                    elapsed: zero(),
                    rewards: Vec::new(),
                })?;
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
                self.post_action(at, target, zero(), false, None)?;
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
                let identity = Schedule::read_canonical_with_budget(
                    law.schedule.as_bytes(),
                    IdentityLimits::default(),
                    &mut self.admission,
                    self.cancel,
                )
                .map_err(|error| Error::Document(self.admission.refusal(error)))?;
                let pending = self
                    .system
                    .pending_schedule_key_bytes_with_budget(
                        law.schedule.as_bytes(),
                        &draw.random,
                        IdentityLimits::default(),
                        &mut self.admission,
                        self.cancel,
                    )
                    .map_err(|error| Error::Document(self.admission.refusal(error)))?;
                let selected = self
                    .system
                    .clone_transition_with_budget(
                        &law.selected,
                        IdentityLimits::default(),
                        &mut self.admission,
                        self.cancel,
                    )
                    .map_err(|error| Error::Document(self.admission.refusal(error)))?;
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
                    self.identity(&representative.unwrap_or(law).identity)?,
                );
                let probability = if let Some(weights) = &weights {
                    self.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        &draw.probability,
                        &weights[index],
                    ))?
                } else {
                    self.copied_probability(&draw.probability)?
                };
                let random = self.copied_values(&draw.random)?;
                self.edge(target, false, |to| ProbEdge {
                    from: ProbStateId(at),
                    to,
                    choice,
                    action: None,
                    draw: Some(random),
                    probability,
                    elapsed: zero(),
                    rewards: Vec::new(),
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
            let pending = self
                .system
                .pending_schedule_key_bytes_with_budget(
                    law.schedule.as_bytes(),
                    &draw.random,
                    IdentityLimits::default(),
                    &mut self.admission,
                    self.cancel,
                )
                .map_err(|error| Error::Document(self.admission.refusal(error)))?;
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
                                copied.push(Self::copy_schedule(
                                    schedule,
                                    &mut self.admission,
                                    self.cancel,
                                )?);
                            }
                            copied
                        },
                    };
                }
                let identity = self.identity(&law.identity)?;
                self.post_action(at, post, zero(), true, Some(identity))?;
            }
            return Ok(());
        }
        Err(ProbabilityDocumentError::ObjectiveMismatch.into())
    }
}

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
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
                physical,
                geometry,
                phase,
                use_,
                steps,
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
                    physical,
                    geometry,
                    phase,
                    LawUse::Potential,
                    steps,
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
        self.work(1)?;
        let physical = self.representative_of(model, geometry)?;
        let expansion = self
            .timed
            .guarded_expansion_with_budget(
                physical.discrete(),
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))??;
        if let Some(finding) = expansion.undefined {
            return Err(Error::Timed(self.timed.undefined_stop(finding)));
        }
        if let Some(finding) = expansion.refused {
            if let Some(cause) = self.cancel.tripped() {
                return Err(ProbabilityDocumentError::Cancelled(cause).into());
            }
            let outcome = finding.retained_refused_evaluation().ok_or_else(|| {
                Error::Product(ProductRefusal::Internal(
                    filament_semantic_value::catalog::InternalFault::new(
                        "general-long-run",
                        "refused-finding-has-evaluation",
                    ),
                ))
            })?;
            return Err(Error::Product(ProductRefusal::PredicateShared(outcome)));
        }
        let actions = self
            .timed
            .actions_with_budget(
                physical.discrete(),
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.expansion_refusal(error)))?
            .map_err(|error| Error::Product(ProductRefusal::UndecidedSuccessor(Box::new(error))))?;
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
        physical: &TimedState,
        geometry: &Geometry,
        phase: Option<ActivationPhase>,
        use_: LawUse,
        steps: &'steps [fsl_eval::simulation::model::GuardedStep],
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
            self.collect_action_laws(
                physical,
                geometry,
                phase,
                use_,
                steps,
                &action,
                &mut finish_effect,
                &mut laws,
            )?;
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
        physical: &TimedState,
        geometry: &Geometry,
        phase: Option<ActivationPhase>,
        use_: LawUse,
        steps: &'steps [fsl_eval::simulation::model::GuardedStep],
        action: &'action fsl_eval::simulation::model::Action,
        mut finish_effect: impl FnMut(
            &mut Self,
            &'action fsl_eval::simulation::model::Draw,
            &mut Vec<&'steps fsl_eval::simulation::model::GuardedStep>,
        ) -> Result<E, Error>,
        laws: &mut Vec<Law<E>>,
    ) -> Result<(), Error> {
        use super::super::super::super::reset_long_run::{data_prefix, selected_draw};
        let mut selected = BTreeSet::new();
        for step in steps {
            self.work(1)?;
            if !action.draws.iter().any(|draw| {
                draw.probability > zero() && data_prefix(step.transition(), &draw.transition)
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
            let bytes = self
                .system
                .scheduled_transition_key_bytes_with_budget(
                    &selected,
                    IdentityLimits::default(),
                    &mut self.admission,
                    self.cancel,
                )
                .map_err(|error| Error::Document(self.admission.refusal(error)))?;
            let schedule = Schedule::read_canonical_with_budget(
                &bytes,
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))?;
            let mut draws = Vec::new();
            let mut any_post = false;
            for draw in action.draws.iter().filter(|draw| draw.probability > zero()) {
                self.work(1)?;
                let full = selected_draw(self.system, &draw.transition, &selected)?;
                let mut posts = Vec::new();
                let mut distinct = SourceSet::new(true);
                let mut physical_classes = Self::retained_buffer(&mut self.admission, steps.len())?;
                for step in steps.iter().filter(|step| step.transition() == &full) {
                    self.work(1)?;
                    if !step.parts().iter().any(|part| {
                        part.iter()
                            .all(|constraint| constraint.holds(physical.clocks()))
                    }) {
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
                    if self.timed.broken_invariant(&post)?.is_some() {
                        continue;
                    }
                    if matches!(use_, LawUse::Potential) {
                        physical_classes.push(step);
                    } else if matches!(self.claim.scheduler(), ProbScheduler::Workload(_))
                        && self.physical_class_is_distinct(geometry, &physical_classes, step)?
                    {
                        physical_classes.push(step);
                    }
                    // This is a possible post in an original law/window,
                    // not yet an actual position. A losing race's post
                    // must not activate the claim or evaluate P. The
                    // reached Operation observes it before emitting an
                    // actual post edge.
                    let position = Position {
                        model: Rc::new(
                            self.system
                                .clone_state_with_budget(
                                    step.post(),
                                    IdentityLimits::default(),
                                    &mut self.admission,
                                    self.cancel,
                                )
                                .map_err(|error| Error::Document(self.admission.refusal(error)))?,
                        ),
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
                    return Err(Error::Kernel(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage,
                    ))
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
        self.work(1)?;
        if matches!(self.claim.scheduler(), ProbScheduler::Workload(_)) {
            for draw in &mut law.draws {
                let classes = &mut draw.effect.1;
                let mut retained = 0;
                for at in 0..classes.len() {
                    self.work(1)?;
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
        let raw = self
            .system
            .state_key_bytes_with_budget(
                physical.discrete(),
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))?;
        let examples = if let Some(classes) = classes {
            let mut examples = Self::retained_buffer(&mut self.admission, classes.len())?;
            for step in classes {
                let bytes = self
                    .system
                    .state_key_bytes_with_budget(
                        step.post(),
                        IdentityLimits::default(),
                        &mut self.admission,
                        self.cancel,
                    )
                    .map_err(|error| Error::Document(self.admission.refusal(error)))?;
                self.work(
                    u64::try_from(
                        examples
                            .iter()
                            .map(|key: &fsl_eval::simulation::StateKey| {
                                key.as_bytes().len().saturating_add(bytes.len())
                            })
                            .sum::<usize>()
                            .saturating_mul(2)
                            .saturating_add(examples.len()),
                    )
                    .unwrap_or(u64::MAX),
                )?;
                self.reserve(bytes.len().saturating_add(2 * std::mem::size_of::<usize>()))?;
                self.work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))?;
                let key = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
                if examples.contains(&key) {
                    // This diagnostic owner carries model-state examples.
                    // Clock-only ambiguity needs its original timed-key receipt.
                    return Err(Error::Kernel(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage,
                    ));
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
        Err(Error::Product(ProductRefusal::NotMarkov(Box::new(
            fsl_eval::simulation::model::NotMarkov {
                state: fsl_eval::simulation::StateKey::from_canonical_bytes(raw),
                transition: self.identity(identity)?,
                drawn_transition: self
                    .system
                    .clone_transition_with_budget(
                        transition,
                        IdentityLimits::default(),
                        &mut self.admission,
                        self.cancel,
                    )
                    .map_err(|error| Error::Document(self.admission.refusal(error)))?,
                random: self.copied_values(random)?,
                post_states: match classes {
                    Some(classes) => u64::try_from(classes.len())
                        .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
                    None => 0,
                },
                post_state_examples: examples,
            },
        ))))
    }
}

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    #[implements("FR-922-AC-14", "FR-204-AC-45")]
    fn cloned_geometry(&mut self, at: usize) -> Result<Geometry, Error> {
        let old = &self.source.positions[at].geometry;
        let cells = old.region.caps().len();
        let bytes = crate::exact_probabilistic::region::Region::construction_storage_bound(cells);
        if bytes == usize::MAX {
            return Err(ProbabilityDocumentError::KeySizeOverflow.into());
        }
        let work = cells
            .checked_add(old.live.len())
            .and_then(|count| count.checked_add(old.corner.len()))
            .and_then(|count| u64::try_from(count).ok())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        self.work(work)?;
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
        match action {
            Some(action) => self.edge(target, false, |to| ProbEdge {
                from: ProbStateId(at),
                to,
                choice: action,
                action: None,
                draw: None,
                probability: one(),
                elapsed: zero(),
                rewards: Vec::new(),
            }),
            None => self.post_action(at, target, zero(), false, None),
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
        self.work(u64::try_from(dimensions).unwrap_or(u64::MAX))?;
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
            .checked_mul(std::mem::size_of::<Rational>())
            .and_then(|bytes| {
                dimensions
                    .checked_mul(
                        std::mem::size_of::<fsl_replay::ClockPlace>()
                            + std::mem::size_of::<(u64, u64)>(),
                    )
                    .and_then(|extra| bytes.checked_add(extra))
            })
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        self.reserve(bytes)?;
        let mut values = vec![zero(); count];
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
                    .map_err(|_| Error::Document(self.admission.refusal(ModelKeyError::Denied)))?;
            }
            let base = Rational::new(numerator, denominator)
                .map_err(|_| ProbabilityDocumentError::MalformedMember("clocks"))?;
            let scale = Rational::from_integer(scale);
            let value =
                self.arithmetic(filament_exact::RationalArithmetic::Divide(&base, &scale))?;
            *values
                .get_mut(*slot)
                .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))? = value;
        }
        let model = self
            .system
            .clone_state_with_budget(
                model,
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))?;
        Ok(TimedState::new(model, ClockValuation::new(values)))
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
        if self.timed.broken_invariant(&physical)?.is_some() {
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
            let elapsed = one()
                .div(&Rational::from_integer(Integer::from(self.scale)))
                .ok_or(ProbabilityDocumentError::MalformedMember("scale"))?;
            self.edge(target, false, |to| ProbEdge {
                from: ProbStateId(at),
                to,
                choice: if old_tail == DigitalTail::Running {
                    ProductAction::UnitDelay
                } else {
                    ProductAction::IdleDelay
                },
                action: None,
                draw: None,
                probability: one(),
                elapsed,
                rewards: Vec::new(),
            })
        } else {
            self.post_action(at, target, zero(), false, None)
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
        if old.region.places().last() != Some(&fsl_replay::ClockPlace::Saturated) {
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
        self.edge(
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
            |to| ProbEdge {
                from: ProbStateId(at),
                to,
                choice: ProductAction::IdleObserve,
                action: None,
                draw: None,
                probability: one(),
                elapsed: zero(),
                rewards: Vec::new(),
            },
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
        if self.timed.time_lock_attained(&original)? != Some(true) {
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
pub(super) fn every_free<'b, 's, 'm, 'a, K>(
    subject: Subject<'b, 's, 'm>,
    limits: ProbabilityDocumentLimits,
    cancel: &'b Cancel,
    admission: ProbabilityKeyAdmission<'a>,
    key: K,
) -> Result<Source, Error>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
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
        return Err(Error::Product(ProductRefusal::TimedFormShape {
            span: claim.facts().span(),
            claim: claim.facts().occurrence().cloned(),
            member: fsl_semantics::check::timed_form_member_path(claim.claim(), claim.facts()),
        }));
    };
    if !matches!(
        timed.source().source,
        filament_checked::model::temporal::TimeSourceKind::Dense
    ) {
        return Err(Error::Product(ProductRefusal::TimedFormShape {
            span: claim.facts().span(),
            claim: claim.facts().occurrence().cloned(),
            member: fsl_semantics::check::timed_form_member_path(claim.claim(), claim.facts()),
        }));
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
        source,
        known: SourceMap::new(true),
        pending: VecDeque::new(),
        windows: Vec::new(),
    };
    let initial_states = timed
        .initial_with_budget(IdentityLimits::default(), &mut builder.admission, cancel)
        .map_err(|error| Error::Document(builder.admission.expansion_refusal(error)))?;
    for (ordinal, initial) in initial_states.into_iter().enumerate() {
        builder.work(1)?;
        builder.work(u64::try_from(timed.places().len()).unwrap_or(u64::MAX))?;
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
                    2 * std::mem::size_of::<u64>() + std::mem::size_of::<fsl_replay::ClockPlace>(),
                )
                .saturating_add(
                    super::super::super::super::region::Region::construction_storage_bound(
                        live.len(),
                    ),
                ),
        )?;
        let live_caps = live.iter().map(|at| caps[*at]).collect::<Vec<_>>();
        let places = vec![fsl_replay::ClockPlace::Integer(0); live.len()];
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
        Builder::<K>::reserve_capacity(
            &mut builder.admission,
            &mut builder.source.product.initial,
            1,
        )?;
        builder.source.product.initial.push((
            u32::try_from(ordinal).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
            builder
                .instance
                .as_ref()
                .map(|instance| Builder::<K>::copy_owned_instance(instance, &mut builder.admission))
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
pub(crate) fn every_free_native<'b, 's, 'm, 'a>(
    subject: Subject<'b, 's, 'm>,
    limits: ProbabilityDocumentLimits,
    cancel: &'b Cancel,
    mut admission: ProbabilityKeyAdmission<'a>,
) -> Result<Source, Error> {
    let timed = subject.timed;
    let grid = subject.grid;
    let keys = key::NativeKeys::new(
        timed,
        &grid.caps,
        grid.scale,
        subject.binding,
        subject.activation,
        IdentityLimits::default(),
        &mut admission,
        cancel,
    )?;
    every_free(subject, limits, cancel, admission, |position, budget| {
        keys.key(timed, position, budget, cancel)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    type CapacityKey = fn(
        &Position,
        &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

    fn exercise_known_intern(
        state_cap: usize,
        cancel_first: bool,
    ) -> (
        u64,
        Vec<u8>,
        ModelInstance,
        filament_exact::WorkScope,
        Cancel,
    ) {
        use filament_exact::{CancelCause, WorkScope};
        let world = crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
            0,
            ">= rational(3,4)",
            "<= rational(3,4)",
        );
        let cancel = Cancel::new();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Lower")
            .unwrap();
        let ProbForm::LongRunFraction { predicate, .. } = &claim.form else {
            panic!("the original delay fraction");
        };
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let reference = world.reference("c");
        let mut limits = ProbabilityDocumentLimits::for_exact(
            &crate::exact_probabilistic::ExactProbLimits::default(),
            system.meter_limits(),
        );
        limits.states = state_cap;
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::grid::derive(
            &timed,
            claim,
            &crate::exact_probabilistic::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .unwrap();
        let keys = key::NativeKeys::new(
            &timed,
            &grid.caps,
            grid.scale,
            Some(&reference),
            Some(&reference),
            IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap();
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0);
        let places = vec![fsl_replay::ClockPlace::Integer(0); timed.places().len()];
        let region =
            super::super::super::super::super::region::Region::of(&grid.caps, &places).unwrap();
        let (model, _) = initial.into_parts();
        let position = Position {
            model: Rc::new(model),
            geometry: Geometry {
                live: (0..timed.places().len()).collect(),
                region,
                corner: vec![0; timed.places().len()],
            },
            phase: Some(ActivationPhase::Waiting),
            control: GeneralLongRunControl::Ready { held: false },
            tail: DigitalTail::Running,
            selected: None,
            pending: None,
        };
        let source = Source {
            product: ProbProduct {
                states: Vec::new(),
                kind: ProductKind::Mdp,
                edges: Vec::new(),
                initial: Vec::new(),
                decided: Vec::new(),
                labels: Vec::new(),
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            },
            positions: Vec::new(),
            enabled: Vec::new(),
            observations: SourceSet::new(true),
            dead: Vec::new(),
            residual_choice: false,
            physical_locks: Vec::new(),
            continuation: None,
        };
        drop(admission);
        let prefix = storage;
        if cancel_first {
            cancel.cancel(CancelCause::Deadline);
        }
        let admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let mut builder = Builder {
            system: &system,
            timed: &timed,
            predicate,
            claim,
            activation: Some(&reference),
            binding: Some(&reference),
            instance: Some(instance),
            caps: &grid.caps,
            scale: grid.scale,
            limits,
            cancel: &cancel,
            admission,
            key: |position: &Position, budget: &mut ProbabilityKeyAdmission<'_>| {
                keys.key(&timed, position, budget, &cancel)
            },
            source,
            known: SourceMap::new(true),
            pending: VecDeque::new(),
            windows: Vec::new(),
        };
        let duplicate = Position {
            model: Rc::clone(&position.model),
            geometry: position.geometry.clone(),
            phase: position.phase,
            control: position.control.clone(),
            tail: position.tail,
            selected: None,
            pending: None,
        };
        let result = builder.intern(position);
        if cancel_first {
            assert!(matches!(
                result,
                Err(Error::Document(ProbabilityDocumentError::Cancelled(
                    CancelCause::Deadline
                )))
            ));
            assert!(builder.known.is_empty());
        } else if state_cap == 0 {
            assert!(matches!(
                result,
                Err(Error::Document(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    bound: 0,
                    actual: 1,
                }))
            ));
            assert!(builder.known.is_empty());
            assert!(builder.source.product.states.is_empty());
        } else {
            assert_eq!(result.unwrap(), 0);
            assert_eq!(builder.intern(duplicate).unwrap(), 0);
            assert_eq!(builder.source.product.states.len(), 1);
            assert_eq!(builder.source.positions.len(), 1);
            assert_eq!(builder.pending.iter().copied().collect::<Vec<_>>(), vec![0]);
            let copied_key = builder.key_at(0).unwrap();
            let state = &builder.source.product.states[0];
            let key = state.certificate_state.as_ref().unwrap();
            assert_eq!(copied_key, *key);
            assert_ne!(copied_key.as_bytes().as_ptr(), key.as_bytes().as_ptr());
            assert_eq!(state.model, key.as_bytes());
            assert_eq!(builder.known.keys().next().unwrap(), key.as_bytes());
        }
        let bytes = builder
            .source
            .product
            .states
            .pop()
            .map(|state| state.model)
            .unwrap_or_default();
        let instance = builder.instance.take().unwrap();
        drop(builder);
        if cancel_first {
            assert_eq!(storage, prefix);
        }
        (storage, bytes, instance, work.clone(), cancel.clone())
    }

    #[trace("FR-196-AC-28", "FR-204-AC-45")]
    #[test]
    fn general_known_map_retains_native_bytes_and_duplicate_state() {
        assert!(exercise_known_intern(16, false).0 > 23);
        exercise_known_intern(0, false);
        exercise_known_intern(16, true);
    }

    #[trace("FR-196-AC-13", "FR-204-AC-45")]
    #[test]
    fn general_owned_instance_copy_keeps_exact_fields_spent_prefix_and_first_stops() {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind};
        let (mut storage, _, instance, work, cancel) = exercise_known_intern(16, false);
        let mut meter = work.meter();
        let fields = [
            &instance.population.package,
            &instance.population.node,
            &instance.key,
        ];
        assert!(fields.iter().all(|text| !text.is_empty()));
        let bytes = fields
            .iter()
            .map(|text| u64::try_from(text.len()).unwrap())
            .sum::<u64>();
        let prefix = storage;
        let copied = {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, prefix + bytes, &cancel);
            Builder::<CapacityKey>::copy_owned_instance(&instance, &mut admission).unwrap()
        };
        assert_eq!(copied, instance);
        for (original, copied) in fields.iter().zip([
            &copied.population.package,
            &copied.population.node,
            &copied.key,
        ]) {
            assert_ne!(original.as_ptr(), copied.as_ptr());
        }
        assert_eq!(storage, prefix + bytes);
        let spent = storage;
        let error = {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent + bytes - 1, &cancel);
            Builder::<CapacityKey>::copy_owned_instance(&instance, &mut admission).unwrap_err()
        };
        assert!(
            matches!(error, Error::Document(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
        }) if bound == spent + bytes - 1 && actual == spent + bytes)
        );
        assert_eq!(storage, spent + u64::try_from(
            instance.population.package.len() + instance.population.node.len(),
        ).unwrap(), "earlier native strings stay spent when the last field is denied");
        let remaining = crate::timed_world::METER.work_units - work.consumed_work();
        work.meter()
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
            .unwrap();
        let spent = storage;
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent, &cancel);
            assert!(
                matches!(Builder::<CapacityKey>::copy_owned_instance(&instance, &mut admission),
                Err(Error::Document(ProbabilityDocumentError::Accounting(record)))
                    if record.limit_kind == LimitKind::WorkUnits)
            );
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                Builder::<CapacityKey>::copy_owned_instance(&instance, &mut admission),
                Err(Error::Document(ProbabilityDocumentError::Cancelled(
                    CancelCause::Deadline
                )))
            ));
        }
        assert_eq!(storage, spent);
        assert_eq!(copied, instance);
    }

    #[trace("FR-196-AC-30", "FR-204-AC-45")]
    #[test]
    fn general_owned_post_key_moves_the_native_key_and_admits_box_after_field_copies() {
        let (mut storage, bytes, instance, work, cancel) = exercise_known_intern(16, false);
        let mut meter = work.meter();
        let key_bytes = u64::try_from(bytes.len()).unwrap();
        let fields = u64::try_from(
            instance.population.package.len() + instance.population.node.len() + instance.key.len(),
        )
        .unwrap()
            + key_bytes;
        let layout = u64::try_from(std::mem::size_of::<ProbKey>()).unwrap();
        let key = ProbabilityProductKey::from_canonical_bytes(bytes);
        let input_pointer = key.as_bytes().as_ptr();
        let prefix = storage;
        let copied = {
            let mut admission = ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                prefix + fields + layout,
                &cancel,
            );
            Builder::<CapacityKey>::copy_post_key(Some(&instance), key, &mut admission).unwrap()
        };
        assert_eq!(storage, prefix + fields + layout);
        let certificate = copied.certificate_state.as_ref().unwrap();
        assert_eq!(
            certificate.as_bytes().as_ptr(),
            input_pointer,
            "the already-owned key moves"
        );
        assert_eq!(copied.model, certificate.as_bytes());
        assert_ne!(copied.model.as_ptr(), certificate.as_bytes().as_ptr());
        assert_eq!(copied.binding.as_ref(), Some(&instance));
        assert!(
            copied.monitor.is_none()
                && copied.accumulator.is_none()
                && copied.pending.is_none()
                && copied.activation_binding.is_none()
        );

        let prefix = storage;
        let next = {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, prefix + key_bytes, &cancel);
            ProbabilityProductKey::from_canonical_bytes(
                Builder::<CapacityKey>::copy_key_bytes(&mut admission, certificate.as_bytes())
                    .unwrap(),
            )
        };
        let spent = storage;
        let bound = spent + fields;
        let error = {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
            Builder::<CapacityKey>::copy_post_key(Some(&instance), next, &mut admission)
                .unwrap_err()
        };
        assert!(
            matches!(error, Error::Document(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound: actual_bound, actual,
        }) if actual_bound == bound && actual == bound + layout)
        );
        assert_eq!(
            storage, bound,
            "binding and model copies precede the Box layout refusal"
        );
        assert_eq!(copied.binding.as_ref(), Some(&instance));
        assert_eq!(copied.model, certificate.as_bytes());
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_known_key_copy_preserves_input_octets_and_original_first_stops() {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
        let (_, bytes, _, _, _) = exercise_known_intern(16, false);
        assert!(!bytes.is_empty());
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 24, &cancel);
            assert_eq!(
                Builder::<CapacityKey>::copy_key_bytes(&mut admission, &bytes).unwrap(),
                bytes
            );
        }
        let spent = storage;
        assert_eq!(spent, 23 + u64::try_from(bytes.len()).unwrap());
        for case in 0..4 {
            let work = WorkScope::new(crate::timed_world::METER);
            let cancel = Cancel::new();
            if case == 2 {
                work.meter()
                    .charge(
                        Charge::new(ChargePoint::GraphEdge)
                            .work(Integer::from(crate::timed_world::METER.work_units)),
                    )
                    .unwrap();
            }
            if case == 3 {
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
            }
            let mut meter = work.meter();
            let mut storage = 23;
            let bound = if case == 0 {
                spent
            } else if case == 1 {
                spent - 1
            } else {
                23
            };
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
            let result = Builder::<CapacityKey>::copy_key_bytes(&mut admission, &bytes);
            match (case, result) {
                (0, Ok(copied)) => assert_eq!(copied, bytes),
                (
                    1,
                    Err(Error::Document(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        bound: actual_bound,
                        actual,
                    })),
                ) => {
                    assert_eq!(actual_bound, bound);
                    assert_eq!(actual, spent);
                }
                (2, Err(Error::Document(ProbabilityDocumentError::Accounting(record)))) => {
                    assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                }
                (
                    3,
                    Err(Error::Document(ProbabilityDocumentError::Cancelled(
                        CancelCause::Deadline,
                    ))),
                ) => (),
                (_, result) => panic!("the original copy denial survives: {result:?}"),
            }
            drop(admission);
            assert_eq!(storage, if case == 0 { spent } else { 23 });
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_known_map_admits_record_growth_before_insertion_and_retains_stops() {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
        for case in 0..4 {
            let work = WorkScope::new(crate::timed_world::METER);
            let cancel = Cancel::new();
            if case == 2 {
                work.meter()
                    .charge(
                        Charge::new(ChargePoint::GraphEdge)
                            .work(Integer::from(crate::timed_world::METER.work_units)),
                    )
                    .unwrap();
            }
            if case == 3 {
                cancel.cancel(CancelCause::Deadline);
            }
            let mut meter = work.meter();
            let mut storage = 23;
            let mut admission = ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                if case == 0 { 1 << 20 } else { 23 },
                &cancel,
            );
            let mut known = SourceMap::new(true);
            let result = known.insert_by_with(
                7_usize,
                11_usize,
                &mut admission,
                Builder::<CapacityKey>::collection_work,
                Builder::<CapacityKey>::reserve_capacity,
                |admission, left, right| {
                    Builder::<CapacityKey>::collection_work(admission, Some(1))?;
                    Ok(left.cmp(right))
                },
            );
            match (case, result) {
                (0, Ok(None)) => assert_eq!(known.get(&7), Some(&11)),
                (
                    1,
                    Err(Error::Document(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        bound: 23,
                        actual,
                    })),
                ) => assert_eq!(
                    actual,
                    23 + u64::try_from(std::mem::size_of::<(usize, usize)>()).unwrap()
                ),
                (2, Err(Error::Document(ProbabilityDocumentError::Accounting(record)))) => {
                    assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                }
                (
                    3,
                    Err(Error::Document(ProbabilityDocumentError::Cancelled(
                        CancelCause::Deadline,
                    ))),
                ) => (),
                (_, result) => panic!("the original record-owner denial survives: {result:?}"),
            }
            if case != 0 {
                assert!(known.is_empty());
                let SourceMap::Admitted(records) = &known else {
                    panic!("General retains the original admitted map variant");
                };
                assert_eq!(records.capacity(), 0);
            }
            drop(admission);
            assert_eq!(
                storage,
                if case == 0 {
                    23 + u64::try_from(std::mem::size_of::<(usize, usize)>()).unwrap()
                } else {
                    23
                }
            );
        }
    }

    fn exercise_window_law_use(case: u8) {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock, Weak};
        let branch_delay = u64::from(case == 1);
        let world = crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
            branch_delay,
            ">= rational(3,4)",
            "<= rational(3,4)",
        );
        let armed = Arc::new(AtomicBool::new(false));
        let polls = Arc::new(AtomicUsize::new(0));
        let token = Arc::new(OnceLock::<Weak<Cancel>>::new());
        let cancel = Arc::new(Cancel::observing({
            let armed = armed.clone();
            let polls = polls.clone();
            let token = token.clone();
            move || {
                if armed.load(Ordering::SeqCst) && polls.fetch_add(1, Ordering::SeqCst) == 8 {
                    token
                        .get()
                        .unwrap()
                        .upgrade()
                        .unwrap()
                        .cancel(CancelCause::Deadline);
                }
            }
        }));
        token.set(Arc::downgrade(&cancel)).unwrap();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Lower")
            .unwrap();
        let ProbForm::LongRunFraction { predicate, .. } = &claim.form else {
            panic!("the original delay fraction");
        };
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let reference = world.reference("c");
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::exact_probabilistic::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel((*cancel).clone());
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::grid::derive(
            &timed,
            claim,
            &crate::exact_probabilistic::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .unwrap();
        let keys = key::NativeKeys::new(
            &timed,
            &grid.caps,
            grid.scale,
            Some(&reference),
            Some(&reference),
            IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap();
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0);
        assert!(initial.clocks().values().iter().all(Rational::is_zero));
        let places = vec![fsl_replay::ClockPlace::Integer(0); timed.places().len()];
        let region =
            super::super::super::super::super::region::Region::of(&grid.caps, &places).unwrap();
        let (model, _) = initial.into_parts();
        let position = Position {
            model: Rc::new(model),
            geometry: Geometry {
                live: (0..timed.places().len()).collect(),
                region,
                corner: vec![0; timed.places().len()],
            },
            phase: Some(ActivationPhase::Waiting),
            control: GeneralLongRunControl::Ready { held: false },
            tail: DigitalTail::Running,
            selected: None,
            pending: None,
        };
        let root = keys
            .key(&timed, &position, &mut admission, &cancel)
            .unwrap();
        let source = Source {
            product: ProbProduct {
                states: vec![ProbKey {
                    binding: Some(instance.clone()),
                    model: root.as_bytes().to_vec(),
                    monitor: None,
                    accumulator: None,
                    pending: None,
                    certificate_state: Some(root.clone()),
                    activation_binding: None,
                }],
                kind: ProductKind::Mdp,
                edges: Vec::new(),
                initial: vec![(0, Some(instance.clone()), ProbStateId(0))],
                decided: Vec::new(),
                labels: vec![vec![false]],
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            },
            positions: vec![position],
            enabled: vec![Vec::new()],
            observations: SourceSet::new(true),
            dead: Vec::new(),
            residual_choice: false,
            physical_locks: Vec::new(),
            continuation: None,
        };
        let model = Rc::clone(&source.positions[0].model);
        let mut positive = Geometry {
            live: source.positions[0].geometry.live.clone(),
            region: source.positions[0].geometry.region.successor(),
            corner: Vec::new(),
        };
        positive.corner = positive.region.corners().into_iter().next().unwrap();
        drop(admission);
        let prefix = storage;
        assert!(
            prefix > 23,
            "real original key and grid setup consumed storage"
        );
        let before_work = work.consumed_work();
        let bound = if case == 2 {
            prefix
        } else {
            limits.storage_bytes
        };
        if case == 3 {
            let remaining = limits.accounting.work_units - work.consumed_work();
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                .unwrap();
        }
        if case == 4 {
            cancel.cancel(CancelCause::Deadline);
        }
        if case == 5 {
            armed.store(true, Ordering::SeqCst);
        }
        let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
        let mut builder = Builder {
            system: &system,
            timed: &timed,
            predicate,
            claim,
            activation: Some(&reference),
            binding: Some(&reference),
            instance: Some(instance),
            caps: &grid.caps,
            scale: grid.scale,
            limits,
            cancel: &cancel,
            admission,
            key: |position: &Position, budget: &mut ProbabilityKeyAdmission<'_>| {
                keys.key(&timed, position, budget, &cancel)
            },
            source,
            known: SourceMap::Admitted(vec![(root.as_bytes().to_vec(), 0)]),
            pending: VecDeque::new(),
            windows: vec![None],
        };
        if case >= 2 {
            for error in [
                builder
                    .window_laws_in(&model, &positive, Some(ActivationPhase::Waiting))
                    .err()
                    .expect("the original law admission must fail"),
                builder
                    .laws_in(&model, &positive, Some(ActivationPhase::Waiting))
                    .err()
                    .expect("the original law admission must fail"),
            ] {
                match (case, error) {
                    (
                        2,
                        Error::Document(ProbabilityDocumentError::Limit {
                            limit: ProbabilityDocumentLimit::StorageBytes,
                            bound,
                            ..
                        }),
                    ) => assert_eq!(bound, prefix),
                    (3, Error::Document(ProbabilityDocumentError::Accounting(record))) => {
                        assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                    }
                    (
                        4 | 5,
                        Error::Document(ProbabilityDocumentError::Cancelled(CancelCause::Deadline)),
                    ) => (),
                    (_, error) => panic!("the original law-owner refusal survives: {error:?}"),
                }
            }
            assert!(builder.source.product.edges.is_empty());
            assert!(builder.windows[0].is_none());
            drop(builder);
            assert!(storage >= prefix);
            if case == 2 || case == 3 || case == 4 {
                assert_eq!(storage, prefix);
            }
            if case == 3 {
                assert_eq!(work.consumed_work(), limits.accounting.work_units);
            }
            if case == 5 {
                assert!(polls.load(Ordering::SeqCst) > 8);
                assert!(
                    work.consumed_work() > before_work,
                    "cancel after entry, not a pre-cancel"
                );
            }
            return;
        }
        let inventory = builder
            .window_laws_in(&model, &positive, Some(ActivationPhase::Waiting))
            .unwrap();
        let [law] = inventory.as_slice() else {
            panic!("one original branch identity");
        };
        assert_eq!(
            law.draws.len(),
            2,
            "no positive draw is discarded during discovery"
        );
        assert!(law.draws.iter().all(|draw| draw.probability
            == Rational::new(Integer::from(1_u64), Integer::from(2_u64)).unwrap()));
        let blocked = law.draws.iter().find(|draw| draw.posts.is_empty()).unwrap();
        assert!(matches!(blocked.random.as_slice(), [Value::Boolean(false)]));
        assert!(law.draws.iter().any(|draw| !draw.posts.is_empty()
            && matches!(draw.random.as_slice(), [Value::Boolean(true)])));
        let strict = builder
            .laws_in(&model, &positive, Some(ActivationPhase::Waiting))
            .err()
            .expect("the actual partial current law is not Markov");
        assert!(
            matches!(strict, Error::Product(ProductRefusal::NotMarkov(cause))
            if cause.post_states == 0 && matches!(cause.random.as_slice(), [Value::Boolean(false)]))
        );
        let windows = builder.current_windows(0).unwrap();
        assert_eq!(windows.len(), 1);
        assert!(windows[0]
            .regions
            .iter()
            .any(|region| region == &positive.region));
        let actual_zero = builder.laws(0).unwrap();
        assert_eq!(actual_zero.len(), 1);
        assert_eq!(actual_zero[0].draws.len(), 2);
        assert!(actual_zero[0]
            .draws
            .iter()
            .all(|draw| draw.posts.len() == 1));
        let drawn = builder.draw_given(0);
        if case == 0 {
            assert!(drawn.unwrap(), "Given0 is conditioned only after discovery");
            assert_eq!(builder.source.product.edges.len(), 1);
            assert_eq!(builder.source.product.edges[0].probability, one());
            let at = builder.source.product.edges[0].to.index();
            assert!(matches!(&builder.source.positions[at].control,
                GeneralLongRunControl::Given { given, .. } if given.len() == 1 && given[0].1 == 0));
        } else {
            assert!(matches!(drawn,
                Err(Error::Product(ProductRefusal::NotMarkov(cause)))
                if cause.post_states == 0 && matches!(cause.random.as_slice(), [Value::Boolean(false)])));
            assert!(
                builder.source.product.edges.is_empty(),
                "no fabricated law from the invalid draw"
            );
        }
    }

    #[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-43")]
    #[test]
    fn general_window_inventory_retains_partial_future_law_before_valid_given_zero() {
        exercise_window_law_use(0);
    }

    #[trace("FR-187-AC-3", "FR-196-AC-31")]
    #[test]
    fn general_selected_given_positive_delay_keeps_zero_post_not_markov() {
        exercise_window_law_use(1);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_window_and_current_laws_preserve_original_prefix_and_cancel_failures() {
        for case in 2..6 {
            exercise_window_law_use(case);
        }
    }

    #[trace("FR-196-AC-25", "FR-204-AC-45")]
    #[test]
    fn general_transition_copies_keep_two_positions_and_original_prefix_causes() {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
        for case in 0..4 {
            let package = crate::timed_world::document(&["x"], &[("copy", &[])]);
            let body = format!(
                "{}\npre Copy using v on M::Call::copy {{ self.x >= 0 ms }}\n\
                 post Copied using v on M::Call::copy {{ true }}\n\
                 probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                 long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE,
            );
            let world = crate::timed_world::world(
                &package,
                "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
                &body,
            );
            let work = WorkScope::new(crate::timed_world::METER);
            let cancel = Cancel::new();
            let system =
                ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel)
                    .unwrap();
            let timed = TimedSystem::new(&system, "M").unwrap();
            let initial = timed
                .initial()
                .expect("the fixture initial domain constructs")
                .remove(0);
            let step = timed.guarded_steps(initial.discrete()).unwrap().remove(0);
            let selected = ModelTransition::new(
                step.transition().operation().to_owned(),
                step.transition().receiver().map(str::to_owned),
                vec![
                    format!("\"{}\"", "opaque".repeat(2048)),
                    "[true,null]".to_owned(),
                ],
                filament_canonical::Limits::new(1 << 20),
            )
            .unwrap();
            let identity = fsl_eval::simulation::model::ScheduledIdentity {
                operation: selected.operation().to_owned(),
                receiver: world.reference("c"),
                arguments: Vec::new(),
            };
            let laws: Vec<Law> = vec![Law {
                schedule: Schedule::of(&system, &identity).unwrap(),
                identity,
                selected: selected.clone(),
                draws: Vec::new(),
            }];
            let claim = world
                .package
                .graph()
                .probabilistic_model()
                .claim("Q")
                .unwrap();
            let ProbForm::LongRunFraction { predicate, .. } = &claim.form else {
                panic!("the original long-run predicate");
            };
            let positions = (0..2)
                .map(|_| Position {
                    model: Rc::new(initial.discrete().clone()),
                    geometry: Geometry {
                        live: Vec::new(),
                        region: super::super::super::super::super::region::Region::of(&[], &[])
                            .unwrap(),
                        corner: Vec::new(),
                    },
                    phase: None,
                    control: GeneralLongRunControl::Ready { held: false },
                    tail: DigitalTail::Running,
                    selected: Some(selected.clone()),
                    pending: None,
                })
                .collect();
            let source = Source {
                product: ProbProduct {
                    states: Vec::new(),
                    kind: ProductKind::Mdp,
                    edges: Vec::new(),
                    initial: Vec::new(),
                    decided: Vec::new(),
                    labels: Vec::new(),
                    fairness_operations: Vec::new(),
                    fairness: Vec::new(),
                },
                positions,
                enabled: vec![Vec::new(), Vec::new()],
                observations: SourceSet::new(true),
                dead: Vec::new(),
                residual_choice: true,
                physical_locks: Vec::new(),
                continuation: None,
            };
            let limits = ProbabilityDocumentLimits {
                bytes: 1 << 24,
                storage_bytes: if case == 1 { 23 } else { 1 << 20 },
                states: 4096,
                edges: 65_536,
                scalar_bits: 4096,
                accounting: crate::timed_world::METER,
            };
            if case == 2 {
                let remaining = limits.accounting.work_units - work.consumed_work();
                work.meter()
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                    .unwrap();
            }
            if case == 3 {
                cancel.cancel(CancelCause::Deadline);
            }
            let mut meter = work.meter();
            let mut storage = 23;
            let admission = ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                limits.storage_bytes,
                &cancel,
            );
            let mut builder = Builder::<CapacityKey> {
                system: &system,
                timed: &timed,
                predicate,
                claim,
                activation: None,
                binding: None,
                instance: None,
                caps: &[3],
                scale: 1,
                limits,
                cancel: &cancel,
                admission,
                key: |_, _| Err(ProbabilityDocumentError::MalformedMember("unused-test-key")),
                source,
                known: SourceMap::new(true),
                pending: VecDeque::new(),
                windows: Vec::new(),
            };
            if case == 0 {
                for at in 0..2 {
                    builder.enabled(at, &laws).unwrap();
                    assert_eq!(builder.source.enabled[at], vec![selected.clone()]);
                    assert_eq!(builder.selected(at).unwrap(), selected);
                }
            } else {
                for error in [
                    builder.enabled(0, &laws).unwrap_err(),
                    builder.selected(1).unwrap_err(),
                ] {
                    match (case, error) {
                        (
                            1,
                            Error::Document(ProbabilityDocumentError::Limit {
                                limit: ProbabilityDocumentLimit::StorageBytes,
                                bound: 23,
                                ..
                            }),
                        ) => (),
                        (2, Error::Document(ProbabilityDocumentError::Accounting(record))) => {
                            assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                        }
                        (
                            3,
                            Error::Document(ProbabilityDocumentError::Cancelled(
                                CancelCause::Deadline,
                            )),
                        ) => (),
                        (_, error) => panic!("the original transition refusal survives: {error:?}"),
                    }
                }
                assert!(builder
                    .source
                    .enabled
                    .iter()
                    .all(|values| values.is_empty() && values.capacity() == 0));
            }
            for position in &builder.source.positions {
                assert_eq!(position.selected.as_ref(), Some(&selected));
            }
            assert_eq!(laws[0].selected, selected);
            drop(builder);
            if case == 0 {
                assert!(storage > 23);
            } else {
                assert_eq!(storage, 23);
            }
            if case == 2 {
                assert_eq!(work.consumed_work(), limits.accounting.work_units);
            }
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_builder_capacity_owner_preserves_vector_and_queue_order_and_first_error() {
        let work = filament_exact::WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
        let mut rows = Vec::new();
        let mut pending = VecDeque::new();
        let mut labels = Vec::new();
        for value in 0..17_u64 {
            Builder::<CapacityKey>::reserve_capacity(&mut admission, &mut rows, 1).unwrap();
            Builder::<CapacityKey>::reserve_queue_capacity(&mut admission, &mut pending, 1)
                .unwrap();
            Builder::<CapacityKey>::reserve_capacity(&mut admission, &mut labels, 1).unwrap();
            rows.push(value);
            pending.push_back(value);
            labels.push(value % 2 == 0);
        }
        assert_eq!(rows, (0..17_u64).collect::<Vec<_>>());
        assert_eq!(pending.iter().copied().collect::<Vec<_>>(), rows);
        assert_eq!(labels.iter().filter(|held| **held).count(), 9);
        drop(admission);
        assert!(storage > 23 && work.consumed_work() > 0);

        let mut untouched = VecDeque::<usize>::new();
        let mut requests = 0;
        let error = DigitalBuilder::reserve_source_queue_capacity_with(
            &mut untouched,
            1,
            &mut Some((
                &mut |_| {
                    requests += 1;
                    Err(71_u8)
                },
                &mut |_| 83_u8,
            )),
        );
        assert_eq!(error, Err(71), "the first original callback error survives");
        assert_eq!(requests, 1);
        assert_eq!((untouched.len(), untouched.capacity()), (0, 0));
        DigitalBuilder::reserve_source_queue_capacity_with::<_, std::convert::Infallible>(
            &mut untouched,
            1,
            &mut None,
        )
        .unwrap();
        assert_eq!(
            untouched.capacity(),
            0,
            "legacy None keeps caller-owned growth"
        );
        untouched.push_back(5);
        assert_eq!(untouched.pop_front(), Some(5));
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_builder_capacity_denies_spent_storage_work_and_cancellation_before_growth() {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
        for case in 0..3 {
            let mut scalar = crate::timed_world::METER;
            if case == 1 {
                scalar.work_units = 3;
            }
            let work = WorkScope::new(scalar);
            let cancel = Cancel::new();
            if case == 1 {
                work.meter()
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                    .unwrap();
            }
            if case == 2 {
                cancel.cancel(CancelCause::Deadline);
            }
            let mut meter = work.meter();
            let mut storage = 23;
            let bound = if case == 0 { 23 } else { 1 << 20 };
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
            let mut rows = Vec::<u64>::new();
            let mut pending = VecDeque::<usize>::new();
            for error in [
                Builder::<CapacityKey>::reserve_capacity(&mut admission, &mut rows, 1).unwrap_err(),
                Builder::<CapacityKey>::reserve_queue_capacity(&mut admission, &mut pending, 1)
                    .unwrap_err(),
            ] {
                match (case, error) {
                    (
                        0,
                        Error::Document(ProbabilityDocumentError::Limit {
                            limit: ProbabilityDocumentLimit::StorageBytes,
                            bound: 23,
                            ..
                        }),
                    ) => (),
                    (1, Error::Document(ProbabilityDocumentError::Accounting(record))) => {
                        assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                    }
                    (
                        2,
                        Error::Document(ProbabilityDocumentError::Cancelled(CancelCause::Deadline)),
                    ) => (),
                    (_, error) => panic!("the original capacity refusal survives: {error:?}"),
                }
            }
            assert_eq!((rows.len(), rows.capacity()), (0, 0));
            assert_eq!((pending.len(), pending.capacity()), (0, 0));
            drop(admission);
            assert_eq!(storage, 23);
            if case == 1 {
                assert_eq!(work.consumed_work(), 3);
            }
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_builder_capacity_growth_reserves_the_new_full_request_without_refund() {
        let work = filament_exact::WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let mut rows = Vec::<u64>::new();
        let mut pending = VecDeque::<u64>::new();
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
            Builder::<CapacityKey>::reserve_capacity(&mut admission, &mut rows, 1).unwrap();
            Builder::<CapacityKey>::reserve_queue_capacity(&mut admission, &mut pending, 1)
                .unwrap();
        }
        rows.resize(rows.capacity(), 7);
        pending.resize(pending.capacity(), 9);
        assert!(!rows.is_empty() && !pending.is_empty());
        let before = storage;
        let old_rows = rows.capacity();
        let old_pending = pending.capacity();
        // One further entry fits this allowance; a complete new requested
        // backing buffer does not. Earlier allocations remain consumed.
        let bound = before + u64::try_from(std::mem::size_of::<u64>()).unwrap();
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
        for error in [
            Builder::<CapacityKey>::reserve_capacity(&mut admission, &mut rows, 1).unwrap_err(),
            Builder::<CapacityKey>::reserve_queue_capacity(&mut admission, &mut pending, 1)
                .unwrap_err(),
        ] {
            assert!(matches!(
                error,
                Error::Document(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound: actual_bound,
                    ..
                }) if actual_bound == bound
            ));
        }
        assert_eq!(rows.capacity(), old_rows);
        assert_eq!(pending.capacity(), old_pending);
        assert!(rows.iter().all(|value| *value == 7));
        assert!(pending.iter().all(|value| *value == 9));
        drop(admission);
        assert_eq!(storage, before);
    }

    /// Both source states and metadata use their original native owners;
    /// a clock-reading no-op and idle observation update the held letter.
    #[trace("FR-196-AC-30", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_producer_source_observes_noop_clock_changes_and_qualified_idle() {
        let package = crate::timed_world::document(&["x"], &[("observe", &[])]);
        let body = format!(
            "{}\n\
            pre Observe using v on M::Call::observe {{ self.x = 2 ms }}\n\
            post Observed using v on M::Call::observe {{ true }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(
            &package,
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &body,
        );
        let system = world.system();
        let timed = TimedSystem::new(&system, "M").expect("original source admits");
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let instance = system
            .claim_bindings(
                &claim
                    .over
                    .as_ref()
                    .expect("the original over binding")
                    .value_type,
            )
            .expect("the original population admits")
            .into_instances()
            .pop()
            .expect("one original bound object");
        let initial = timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .pop()
            .expect("one initial state");
        let original_raw = system
            .state_key(initial.discrete(), IdentityLimits::default())
            .unwrap()
            .0;
        let reference = world.reference("c");
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits {
            bytes: 1 << 24,
            storage_bytes: 1 << 30,
            states: 4096,
            edges: 65_536,
            scalar_bits: 4096,
            accounting: system.meter_limits(),
        };
        let mut meter = filament_exact::Meter::new(limits.accounting).with_cancel(cancel.clone());
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::grid::derive(
            &timed,
            claim,
            &fsl_replay::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .expect("all original model and P constraints determine the grid");
        assert_eq!(grid.scale, 1);
        assert_eq!(grid.caps, vec![3]);
        let source = every_free_native(
            Subject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: None,
                grid: &grid,
            },
            limits,
            &cancel,
            admission,
        )
        .expect("the complete original source relation through native metadata owners");
        for position in &source.positions {
            assert_eq!(
                system
                    .state_key(&position.model, IdentityLimits::default())
                    .unwrap()
                    .0,
                original_raw,
                "the original empty frame preserves every data field"
            );
        }
        assert!(!source.product.states.is_empty());
        assert!(source
            .product
            .edges
            .iter()
            .enumerate()
            .any(|(at, edge)| source.observations.contains(&at)
                && matches!(
                    source.positions[edge.from.index()].control,
                    GeneralLongRunControl::Operation { held: true, .. }
                )
                && matches!(
                    source.positions[edge.to.index()].control,
                    GeneralLongRunControl::Ready { held: false }
                )));
        assert!(source
            .product
            .edges
            .iter()
            .enumerate()
            .any(|(at, edge)| source.observations.contains(&at)
                && matches!(edge.choice, ProductAction::IdleObserve)
                && source.positions[edge.from.index()].control.held()
                && !source.positions[edge.to.index()].control.held()));
        for (at, edge) in source
            .product
            .edges
            .iter()
            .enumerate()
            .filter(|(_, edge)| edge.elapsed > zero())
        {
            assert!(!source.observations.contains(&at));
            assert_eq!(
                source.positions[edge.from.index()].control.held(),
                source.positions[edge.to.index()].control.held(),
                "accounting waits never read P"
            );
        }
        for (at, position) in source.positions.iter().enumerate() {
            if matches!(position.control, GeneralLongRunControl::Free { .. })
                && position.tail == DigitalTail::Running
            {
                assert!(
                    source
                        .product
                        .outgoing(ProbStateId(at))
                        .iter()
                        .any(|edge| matches!(edge.choice, ProductAction::EnterIdleTail)),
                    "every quiescent partial wait retains its original idle continuation"
                );
            }
        }
        let accepting = source
            .accepting_components(&mut meter, &cancel)
            .expect("complete physical-region observation covers");
        assert!(!accepting.is_empty());
        assert!(
            accepting.iter().all(|component| component
                .iter()
                .all(|state| !source.positions[*state].control.held())),
            "a true virtual wait has no recurrent actual observation returning to true"
        );
        let predicate = source
            .product
            .labels
            .iter()
            .map(|labels| labels[0])
            .collect::<Vec<_>>();
        let solution = crate::exact_probabilistic::unbounded::decide_general_delay_long_run_mdp(
            &source.product,
            &predicate,
            &accepting,
            crate::exact_probabilistic::unbounded::UnboundedObjective::Max,
            &fsl_replay::ExactProbLimits::default(),
            &cancel,
            &mut meter,
        )
        .expect("original observation acceptance removes the nonobserving true gain");
        for (_, _, initial) in &source.product.initial {
            assert_eq!(
                solution.values[initial.index()],
                crate::exact_probabilistic::unbounded::ExtRational::Finite(zero())
            );
        }
    }

    fn planner_source(operations: &[(&str, &str)]) -> Source {
        planner_source_with_declarations(operations, "")
    }

    fn planner_source_with_declarations(operations: &[(&str, &str)], declarations: &str) -> Source {
        planner_source_result(operations, declarations).expect("whole original free source")
    }

    fn planner_source_result(
        operations: &[(&str, &str)],
        declarations: &str,
    ) -> Result<Source, Error> {
        let names = operations
            .iter()
            .map(|(name, _)| (*name, &[][..]))
            .collect::<Vec<_>>();
        let package = crate::timed_world::document(&["x"], &names);
        let mut body = crate::timed_world::DENSE.to_owned();
        for (name, guard) in operations {
            body.push_str(&format!("\npre P_{name} using v on M::Call::{name} {{ {guard} }}\npost Q_{name} using v on M::Call::{name} {{ true }}\n"));
        }
        body.push_str(declarations);
        body.push_str("probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin { long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }\n");
        let world = crate::timed_world::world(
            &package,
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &body,
        );
        let system = world.system();
        let timed = TimedSystem::new(&system, "M").expect("native timed source");
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let reference = world.reference("c");
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let cancel = Cancel::new();
        let accounting = system.meter_limits();
        let limits = ProbabilityDocumentLimits {
            bytes: 1 << 24,
            storage_bytes: 1 << 30,
            states: 4096,
            edges: 65_536,
            scalar_bits: 4096,
            accounting,
        };
        let mut meter = filament_exact::Meter::new(accounting).with_cancel(cancel.clone());
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::grid::derive(
            &timed,
            claim,
            &fsl_replay::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .expect("native source grid");
        every_free_native(
            Subject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: None,
                grid: &grid,
            },
            limits,
            &cancel,
            admission,
        )
    }

    /// Under every scheduler `again`'s window [0, 0] may close unfired, and
    /// `up` fires later. The producer's own source stops: it never emits a
    /// graph from which a zero-time lock could be read (FR-204-AC-44). With
    /// `up` alone, waiting past every window is no dead corner.
    #[trace("FR-204-AC-44", "FR-204-AC-45")]
    #[test]
    fn a_dead_corner_behind_a_mandatory_free_proposal_stops_the_producer() {
        let declarations = "\ntime invariant Bound when { true } { self.x <= 3 ms }\n";
        let refused = planner_source_result(
            &[("again", "self.x = 0 ms"), ("up", "self.x > 1 ms")],
            declarations,
        );
        assert!(
            matches!(
                refused,
                Err(Error::Kernel(
                    crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage
                ))
            ),
            "{:?}",
            refused.map(|source| source.product.states.len())
        );
        let kept = planner_source_result(&[("up", "self.x > 1 ms")], declarations);
        assert!(kept.is_ok(), "no racer is legal past the sole window");
    }

    #[trace("FR-196-AC-29", "FR-204-AC-45")]
    #[test]
    fn native_given_fire_keeps_the_strict_free_winner_at_a_shared_corner() {
        let source = planner_source_with_declarations(
            &[("a", "self.x > 0 ms and self.x < 1 ms"), ("g", "true")],
            "\ndelay M::Call::g ~ discrete { 1 ms: 1 };\n",
        );
        let initial = source.product.initial[0].2;
        let ready = source.product.states[initial.index()]
            .certificate_state
            .as_ref()
            .unwrap();
        let mut original_winners = 0;
        for position in &source.positions {
            let GeneralLongRunControl::Fire {
                ready: original,
                given,
                tie,
                ..
            } = &position.control
            else {
                continue;
            };
            if original != ready || position.geometry.corner.last() != Some(&1) {
                continue;
            }
            original_winners += 1;
            assert_eq!(given.len(), 1);
            assert_eq!(given[0].1, 1);
            assert_eq!(tie.len(), 1);
            assert_ne!(
                tie[0], given[0].0,
                "closure must not turn the original strict free winner into an endpoint tie"
            );
            assert!(matches!(
                position.geometry.region.places().last(),
                Some(fsl_replay::ClockPlace::Open { integer: 0, .. })
            ));
        }
        assert!(
            original_winners > 0,
            "the native shared endpoint is actually reached"
        );
    }

    #[trace("FR-196-AC-29")]
    #[test]
    fn general_free_planner_cannot_drop_a_loser_whose_window_expired() {
        let source = planner_source(&[("early", "self.x = 1 ms"), ("later", "self.x = 2 ms")]);
        let initial = source.product.initial[0].2;
        let ready = source.product.states[initial.index()]
            .certificate_state
            .as_ref()
            .unwrap();
        let fires = source
            .positions
            .iter()
            .filter(|position| {
                matches!(&position.control,
            GeneralLongRunControl::Fire { ready: original, .. } if original == ready)
            })
            .collect::<Vec<_>>();
        assert!(
            !fires.is_empty(),
            "the earlier complete race remains available"
        );
        assert!(
            fires
                .iter()
                .all(|position| position.geometry.region.places()[0]
                    == fsl_replay::ClockPlace::Integer(1)),
            "late cannot win an original race whose mandatory early proposal is at 1"
        );
    }

    #[trace("FR-196-AC-25", "FR-196-AC-29")]
    #[test]
    fn general_free_planner_keeps_forced_ties_and_each_original_order() {
        let source = planner_source(&[("a", "self.x = 1 ms"), ("b", "self.x = 1 ms")]);
        let initial = source.product.initial[0].2;
        let ready = source.product.states[initial.index()]
            .certificate_state
            .as_ref()
            .unwrap();
        let fires = source
            .positions
            .iter()
            .enumerate()
            .filter(|(_, position)| {
                matches!(&position.control,
            GeneralLongRunControl::Fire { ready: original, .. } if original == ready)
            })
            .collect::<Vec<_>>();
        assert!(!fires.is_empty(), "the forced original tie is feasible");
        for (at, position) in fires {
            let GeneralLongRunControl::Fire { tie, .. } = &position.control else {
                unreachable!()
            };
            assert_eq!(
                tie.len(),
                2,
                "neither singleton is a full proposal assignment"
            );
            let choices = source
                .product
                .outgoing(ProbStateId(at))
                .iter()
                .filter(|edge| matches!(edge.choice, ProductAction::Identity(_)))
                .count();
            assert_eq!(
                choices, 2,
                "Every retains both choices of first tied identity"
            );
        }
        let tied = source
            .positions
            .iter()
            .enumerate()
            .filter(|(_, position)| matches!(position.control, GeneralLongRunControl::Tied { .. }))
            .collect::<Vec<_>>();
        assert!(
            !tied.is_empty(),
            "the second still-enabled identity stays due after the first actual post"
        );
        for (at, position) in tied {
            let GeneralLongRunControl::Tied { remaining, .. } = &position.control else {
                unreachable!()
            };
            assert_eq!(remaining.len(), 1);
            assert_eq!(
                position.geometry.region.caps().len(),
                position.geometry.live.len() + 1,
                "the same COMMIT survives the first physical operation"
            );
            assert!(
                source
                    .product
                    .outgoing(ProbStateId(at))
                    .iter()
                    .all(|edge| edge.elapsed.is_zero()),
                "committed tied resolution admits no physical waiting or redraw"
            );
        }
    }
}

#[cfg(test)]
mod potential_law_tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
    use ix_trace_rs::trace;

    fn clock_world(multiple: bool) -> crate::timed_world::World {
        let modified: &[&str] = if multiple {
            &["x", "y", "phase", "late"]
        } else {
            &["x", "y", "phase"]
        };
        let mut document: serde_json::Value = serde_json::from_slice(
            &crate::timed_world::document(&["x", "y"], &[("choose", modified)]),
        )
        .unwrap();
        let mut clock = crate::timed_world::boolean_parameter("choose", "c");
        clock["typeRef"] = serde_json::json!("ix://filament/native/Clock");
        document["types"][1]["operations"][0]["params"] = serde_json::json!([
            clock,
            crate::timed_world::boolean_parameter("choose", "hit"),
            crate::timed_world::boolean_parameter("choose", "which"),
        ]);
        let phase = if multiple {
            "self.phase = 1"
        } else {
            "(if hit then self.phase = 1 else self.phase = 2)"
        };
        let body = format!(
            "{}\n\
            pre Choose using v on M::Call::choose {{ true }}\n\
            post Chosen using v on M::Call::choose {{ {phase} and c = 0 ms }}\n\
            time invariant Good when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
            time invariant Blocked when {{ self.phase = 2 }} {{ self.y <= 0 ms }}\n\
            random M::Call::choose(hit) ~ {{ true: 1, false: 1 }};\n\
            workload W on M {{ weight Call::choose = 1; }}\n\
            probabilistic Q using inf on M under W on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        crate::timed_world::world(
            &serde_json::to_vec(&document).unwrap(),
            crate::timed_hand_models::PROFILES,
            &body,
        )
    }

    fn mixed_world() -> crate::timed_world::World {
        mixed_world_for("W", "")
    }

    pub(super) fn mixed_world_for(workload: &str, delays: &str) -> crate::timed_world::World {
        let mut document: serde_json::Value =
            serde_json::from_slice(&crate::timed_world::document(
                &["x"],
                &[("a", &["phase"]), ("b", &["phase"]), ("c", &["late"])],
            ))
            .unwrap();
        document["types"][1]["operations"][1]["params"] =
            serde_json::json!([crate::timed_world::boolean_parameter("b", "hit")]);
        let body = format!(
            "{}\n\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ true }}\n\
            post BPost using v on M::Call::b {{ if pre(self.late) then self.phase = 3 else (if pre(self.phase) = 0 or hit then self.phase = 2 else self.phase = 3) }}\n\
            pre C using v on M::Call::c {{ true }}\n\
            post CPost using v on M::Call::c {{ self.late = true }}\n\
            time invariant Good when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
            time invariant Blocked when {{ self.phase = 3 }} {{ self.x <= 0 ms }}\n\
            random M::Call::b(hit) ~ {{ true: 1, false: 1 }};\n\
            {delays}workload W on M {{ weight Call::a = 1; weight Call::b = 1; weight Call::c = 1; }}\n\
            workload Quiet on M {{ weight Call::a = 1; weight Call::b = 0; weight Call::c = 1; }}\n\
            probabilistic Q using inf on M under {workload} on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        crate::timed_world::world(
            &serde_json::to_vec(&document).unwrap(),
            crate::timed_hand_models::PROFILES,
            &body,
        )
    }

    fn effect_world() -> crate::timed_world::World {
        crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("reset", &["x"]), ("noop", &[])]),
            crate::timed_hand_models::PROFILES,
            &format!(
                "{}\n\
                pre Reset using v on M::Call::reset {{ true }}\n\
                post ResetDone using v on M::Call::reset {{ self.x = 0 ms }}\n\
                pre Noop using v on M::Call::noop {{ true }}\n\
                post NoopDone using v on M::Call::noop {{ true }}\n\
                time invariant Cap when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
                workload W on M {{ weight Call::reset = 1; weight Call::noop = 1; }}\n\
                probabilistic Q using inf on M under W on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE
            ),
        )
    }

    fn not_markov(error: Error) -> Box<fsl_eval::simulation::model::NotMarkov> {
        match error {
            Error::Product(ProductRefusal::NotMarkov(cause)) => cause,
            other => panic!("expected native NotMarkov, got {other:?}"),
        }
    }

    fn exercise(case: u8) {
        let world = match case {
            3 => mixed_world(),
            4 => effect_world(),
            _ => clock_world(case == 2),
        };
        let cancel = Cancel::new();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let ProbForm::LongRunFraction { predicate, .. } = &claim.form else {
            panic!("long-run predicate");
        };
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::exact_probabilistic::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel(cancel.clone());
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::grid::derive(
            &timed,
            claim,
            &crate::exact_probabilistic::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .unwrap();
        let keys = key::NativeKeys::new(
            &timed,
            &grid.caps,
            grid.scale,
            None,
            None,
            IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap();
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0);
        let ticks = if matches!(case, 1 | 2 | 3) { 1 } else { 0 };
        let physical = timed
            .delay(&initial, &Rational::from_integer(Integer::from(ticks)))
            .unwrap()
            .unwrap();
        let places: Vec<_> = grid
            .caps
            .iter()
            .map(|cap| {
                if ticks >= *cap {
                    fsl_replay::ClockPlace::Saturated
                } else {
                    fsl_replay::ClockPlace::Integer(ticks)
                }
            })
            .collect();
        let region =
            super::super::super::super::super::region::Region::of(&grid.caps, &places).unwrap();
        let geometry = Geometry {
            live: (0..timed.places().len()).collect(),
            corner: grid.caps.iter().map(|cap| ticks.min(cap - 1)).collect(),
            region,
        };
        let source = Source {
            product: ProbProduct {
                states: Vec::new(),
                kind: ProductKind::Mdp,
                edges: Vec::new(),
                initial: Vec::new(),
                decided: Vec::new(),
                labels: Vec::new(),
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            },
            positions: Vec::new(),
            enabled: Vec::new(),
            observations: SourceSet::new(true),
            dead: Vec::new(),
            residual_choice: false,
            physical_locks: Vec::new(),
            continuation: None,
        };
        drop(admission);
        let prefix = storage;
        let bound = if case == 5 {
            prefix
        } else {
            limits.storage_bytes
        };
        if case == 6 {
            let remaining = limits.accounting.work_units - work.consumed_work();
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                .unwrap();
        }
        if case == 7 {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
        let mut builder = Builder {
            system: &system,
            timed: &timed,
            predicate,
            claim,
            activation: None,
            binding: None,
            instance: None,
            caps: &grid.caps,
            scale: grid.scale,
            limits,
            cancel: &cancel,
            admission,
            key: |position: &Position, budget: &mut ProbabilityKeyAdmission<'_>| {
                keys.key(&timed, position, budget, &cancel)
            },
            source,
            known: SourceMap::new(true),
            pending: VecDeque::new(),
            windows: Vec::new(),
        };
        if (5..=7).contains(&case) {
            let mut entered = false;
            let potential = builder
                .potential_laws_in(physical.discrete(), &geometry, None, |_, _, _| {
                    entered = true;
                    Ok(())
                })
                .unwrap_err();
            assert!(
                !entered,
                "the scoped consumer never runs after query denial"
            );
            let current = builder
                .laws_in(physical.discrete(), &geometry, None)
                .err()
                .expect("Current shares original stop");
            let window = builder
                .window_laws_in(physical.discrete(), &geometry, None)
                .err()
                .expect("WindowInventory shares original stop");
            for error in [potential, current, window] {
                match (case, error) {
                    (
                        5,
                        Error::Document(ProbabilityDocumentError::Limit {
                            limit: ProbabilityDocumentLimit::StorageBytes,
                            bound,
                            ..
                        }),
                    ) => assert_eq!(bound, prefix),
                    (6, Error::Document(ProbabilityDocumentError::Accounting(error))) => {
                        assert_eq!(error.limit_kind, LimitKind::WorkUnits)
                    }
                    (
                        7,
                        Error::Document(ProbabilityDocumentError::Cancelled(CancelCause::Deadline)),
                    ) => {}
                    (_, error) => panic!("original first stop changed: {error:?}"),
                }
            }
            drop(builder);
            assert_eq!(storage, prefix);
            if case == 6 {
                assert_eq!(work.consumed_work(), limits.accounting.work_units);
            }
            return;
        }
        if case == 0 {
            let current = builder
                .laws_in(physical.discrete(), &geometry, None)
                .unwrap();
            let windows = builder
                .window_laws_in(physical.discrete(), &geometry, None)
                .unwrap();
            assert_eq!(
                current.len(),
                4,
                "two native Boolean identities times two Clock selectors"
            );
            let schedules: BTreeSet<_> = current
                .iter()
                .map(|law| law.schedule.as_bytes().to_vec())
                .collect();
            assert_eq!(
                schedules.len(),
                4,
                "every full native Schedule remains distinct"
            );
            for law in &current {
                assert_eq!(
                    current
                        .iter()
                        .filter(|other| other.identity == law.identity)
                        .count(),
                    2,
                    "each nonrandom Boolean identity retains both original Clock selectors"
                );
            }
            builder
                .potential_laws_in(
                    physical.discrete(),
                    &geometry,
                    None,
                    |builder, physical, mut laws| {
                        assert_eq!(laws.len(), current.len());
                        for ((law, old), window) in laws.iter_mut().zip(&current).zip(&windows) {
                            assert_eq!(law.identity, old.identity);
                            assert_eq!(law.selected, old.selected);
                            assert_eq!(law.schedule, old.schedule);
                            assert_eq!(law.schedule, window.schedule);
                            assert_eq!(law.draws.len(), 2);
                            for ((draw, old), window) in
                                law.draws.iter().zip(&old.draws).zip(&window.draws)
                            {
                                assert_eq!(draw.transition, old.transition);
                                assert_eq!(draw.probability, old.probability);
                                assert_eq!(draw.probability, window.probability);
                                assert!(fsl_eval::simulation::model::same_values(
                                    &draw.random,
                                    &old.random
                                ));
                                assert!(
                                    draw.transition.arguments().len()
                                        > draw.effect.0.arguments().len(),
                                    "Clock selector is retained separately from kernel draw"
                                );
                                assert!(draw
                                    .effect
                                    .1
                                    .iter()
                                    .all(|step| step.transition() == &draw.transition));
                                assert_eq!(draw.effect.1.len(), 1);
                                assert_eq!(draw.posts.len(), old.posts.len());
                                for (post, old) in draw.posts.iter().zip(&old.posts) {
                                    assert_eq!(
                                        (builder.key)(post, &mut builder.admission)?,
                                        (builder.key)(old, &mut builder.admission)?
                                    );
                                }
                            }
                            builder.validate_current_law(physical, &geometry, law)?;
                        }
                        Ok(())
                    },
                )
                .unwrap();
        } else if matches!(case, 1 | 2) {
            let old = not_markov(
                builder
                    .laws_in(physical.discrete(), &geometry, None)
                    .err()
                    .expect("original Current refuses"),
            );
            let selected = builder
                .potential_laws_in(
                    physical.discrete(),
                    &geometry,
                    None,
                    |builder, physical, mut laws| {
                        assert_eq!(laws.len(), 4);
                        assert!(laws.iter().all(|law| law.draws.len() == 2));
                        let law = if case == 1 {
                            laws.iter_mut()
                                .find(|law| law.draws.iter().any(|draw| draw.posts.is_empty()))
                                .expect("native mixed selector")
                        } else {
                            &mut laws[0]
                        };
                        let draw = if case == 1 {
                            law.draws.iter().find(|draw| draw.posts.is_empty()).unwrap()
                        } else {
                            &law.draws[0]
                        };
                        let expected = if case == 1 {
                            &draw.transition
                        } else {
                            draw.effect.0
                        };
                        assert_ne!(&draw.transition, draw.effect.0);
                        assert_eq!(
                            &old.drawn_transition, expected,
                            "zero/full vs multi/kernel stage identity is preserved"
                        );
                        let error = builder
                            .validate_current_law(physical, &geometry, law)
                            .err()
                            .expect("selected whole law must refuse");
                        Ok(not_markov(error))
                    },
                )
                .unwrap();
            assert_eq!(old, selected);
            assert_eq!(selected.post_states, if case == 1 { 0 } else { 2 });
        } else if case == 3 {
            let original = builder
                .laws_in(physical.discrete(), &geometry, None)
                .unwrap();
            let a = original
                .iter()
                .find(|law| law.identity.operation.contains("Call/a"))
                .unwrap();
            let after_a = &a.draws[0].posts[0];
            let after_c = builder
                .potential_laws_in(
                    &after_a.model,
                    &after_a.geometry,
                    None,
                    |builder, physical, mut laws| {
                        assert_eq!(laws.len(), 2);
                        let b = laws
                            .iter()
                            .find(|law| law.identity.operation.contains("Call/b"))
                            .unwrap();
                        assert_eq!(b.draws.len(), 2);
                        assert!(b.draws.iter().any(|draw| draw.posts.is_empty()));
                        assert!(b.draws.iter().any(|draw| !draw.posts.is_empty()));
                        let workload = system.input().probabilistic.workload("Quiet").unwrap();
                        let mut probabilities = vec![zero(); laws.len()];
                        original_ready_probabilities(
                            builder,
                            &mut probabilities,
                            |builder, index| {
                                let law = &laws[index];
                                assert!(original
                                    .iter()
                                    .any(|ready| ready.schedule == law.schedule));
                                let count = original
                                    .iter()
                                    .filter(|ready| {
                                        ready.identity.operation == law.identity.operation
                                    })
                                    .count();
                                for (operation, value) in workload.operations() {
                                    builder.work(1)?;
                                    if builder
                                        .system
                                        .operation_text_with_budget(
                                            operation.declaring(),
                                            operation.name(),
                                            IdentityLimits::default(),
                                            &mut builder.admission,
                                            builder.cancel,
                                        )
                                        .map_err(|error| {
                                            Error::Document(builder.admission.refusal(error))
                                        })?
                                        == Some(law.identity.operation.as_str())
                                    {
                                        let value = builder
                                            .system
                                            .clone_rational_with_budget(
                                                value,
                                                IdentityLimits::default(),
                                                &mut builder.admission,
                                                builder.cancel,
                                            )
                                            .map_err(|error| {
                                                Error::Document(builder.admission.refusal(error))
                                            })?;
                                        return Ok(Some((value, count)));
                                    }
                                }
                                Err(ProbabilityDocumentError::ObjectiveMismatch.into())
                            },
                            |builder, count| {
                                let count = Integer::from(
                                    u64::try_from(count)
                                        .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
                                );
                                ModelKeyBudget::integer(&mut builder.admission, &count).map_err(
                                    |_| {
                                        Error::Document(
                                            builder.admission.refusal(ModelKeyError::Denied),
                                        )
                                    },
                                )?;
                                Ok(Rational::from_integer(count))
                            },
                            |builder, op| builder.arithmetic(op),
                        )?;
                        let c = laws
                            .iter()
                            .position(|law| law.identity.operation.contains("Call/c"))
                            .unwrap();
                        for (index, mass) in probabilities.iter().enumerate() {
                            assert_eq!(mass, &if index == c { one() } else { zero() });
                        }
                        builder.validate_current_law(physical, &after_a.geometry, &mut laws[c])?;
                        Ok(laws[c].draws[0].posts.remove(0))
                    },
                )
                .unwrap();
            builder
                .potential_laws_in(&after_c.model, &after_c.geometry, None, |_, _, laws| {
                    assert!(
                        !laws
                            .iter()
                            .any(|law| law.identity.operation.contains("Call/b")),
                        "C's real post makes every B draw infeasible"
                    );
                    Ok(())
                })
                .unwrap();
        } else if case == 4 {
            for ticks in 0..=2 {
                let region = super::super::super::super::super::region::Region::of(
                    &grid.caps,
                    &[if ticks >= grid.caps[0] {
                        fsl_replay::ClockPlace::Saturated
                    } else {
                        fsl_replay::ClockPlace::Integer(ticks)
                    }],
                )
                .unwrap();
                let reached = Geometry {
                    live: vec![0],
                    corner: vec![ticks.min(grid.caps[0] - 1)],
                    region,
                };
                builder.potential_laws_in(initial.discrete(), &reached, None, |builder, _, laws| {
                    let reset = laws.iter().find(|law| law.identity.operation.contains("Call/reset")).unwrap().draws[0].effect.1[0];
                    let noop = laws.iter().find(|law| law.identity.operation.contains("Call/noop")).unwrap().draws[0].effect.1[0];
                    let comparison = builder.physical_class_is_distinct(&reached, &[reset], noop);
                    match ticks {
                        0 => assert!(!comparison.unwrap(), "same native model and physical clock value"),
                        1 => assert!(comparison.unwrap(), "same model but reset0 differs from carried1"),
                        2 => assert!(matches!(comparison, Err(Error::Kernel(crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage))), "saturation never invents clock equality"),
                        _ => unreachable!(),
                    }
                    Ok(())
                }).unwrap();
            }
        }
        if case == 8 {
            builder
                .potential_laws_in(
                    physical.discrete(),
                    &geometry,
                    None,
                    |builder, physical, mut laws| {
                        assert!(!laws.is_empty());
                        let spent = work.consumed_work();
                        cancel.cancel(CancelCause::Deadline);
                        cancel.cancel(CancelCause::Requested);
                        assert!(matches!(
                            builder.validate_current_law(physical, &geometry, &mut laws[0]),
                            Err(Error::Document(ProbabilityDocumentError::Cancelled(
                                CancelCause::Deadline
                            )))
                        ));
                        assert_eq!(work.consumed_work(), spent);
                        Ok(())
                    },
                )
                .unwrap();
        }
        assert!(
            builder.source.observations.is_empty(),
            "hypothetical law posts never read P"
        );
        assert!(builder.source.product.edges.is_empty());
        assert!(builder.source.positions.is_empty());
    }

    #[trace("FR-196-AC-25", "FR-196-AC-29", "FR-204-AC-43", "FR-204-AC-45")]
    #[test]
    fn potential_native_laws_preserve_ordinary_rows_and_full_clock_selectors() {
        exercise(0);
    }

    #[trace("FR-187-AC-3", "FR-196-AC-25", "FR-204-AC-43")]
    #[test]
    fn potential_native_selected_zero_and_multiple_keep_original_stage_diagnostics() {
        exercise(1);
        exercise(2);
    }

    #[trace("FR-187-AC-3", "FR-204-AC-20")]
    #[test]
    fn potential_native_weights_precede_selected_pm3_and_real_disabling_post() {
        exercise(3);
    }

    #[trace("FR-187-AC-3", "FSpec-FR-725-AC-16")]
    #[test]
    fn potential_native_effect_comparator_retains_clock_and_unknown_distinctions() {
        exercise(4);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn potential_native_query_preserves_original_spent_prefix_and_first_stop() {
        for case in 5..=8 {
            exercise(case);
        }
    }

    type CopyKey = fn(
        &Position,
        &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

    fn owned_native_schedules() -> Vec<Schedule> {
        let world = clock_world(false);
        let cancel = Cancel::new();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let timed = TimedSystem::new(&system, "M").unwrap();
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 30, &cancel);
        let initial = timed
            .initial_with_budget(IdentityLimits::default(), &mut admission, &cancel)
            .unwrap()
            .remove(0);
        let expansion = timed
            .guarded_expansion_with_budget(
                initial.discrete(),
                IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap()
            .unwrap();
        assert!(expansion.undefined.is_none());
        assert!(expansion.refused.is_none());
        let mut schedules = std::collections::BTreeMap::new();
        for step in expansion.steps {
            let selected = system.scheduled_transition(step.transition()).unwrap();
            let bytes = system
                .scheduled_transition_key_bytes_with_budget(
                    &selected,
                    IdentityLimits::default(),
                    &mut admission,
                    &cancel,
                )
                .unwrap();
            let schedule = Schedule::read_canonical_with_budget(
                &bytes,
                IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap();
            schedules.entry(bytes).or_insert(schedule);
        }
        assert_eq!(
            schedules.len(),
            4,
            "two Clock selectors and two nonrandom Booleans"
        );
        schedules.into_values().collect()
    }

    fn encoded_schedule(schedule: &Schedule) -> Vec<u8> {
        filament_canonical::to_vec(
            schedule,
            filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
        )
        .unwrap()
    }

    fn native_copy_history() -> Source {
        let world = crate::timed_world::general_original_share_world(
            false,
            ">= rational(1, 10)",
            "<= rational(1, 4)",
        );
        let cancel = Cancel::new();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let timed = TimedSystem::new(&system, "M").unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Upper")
            .unwrap();
        let reference = world.reference("c");
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::exact_probabilistic::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::grid::derive(
            &timed,
            claim,
            &crate::exact_probabilistic::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .unwrap();
        every_free_native(
            Subject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: None,
                grid: &grid,
            },
            limits,
            &cancel,
            admission,
        )
        .expect("the original complete Given and tied source")
    }

    #[trace("FR-196-AC-25", "FR-196-AC-28", "FR-204-AC-45")]
    #[test]
    fn native_schedule_copy_preserves_full_opaque_selectors_and_encoded_document() {
        let originals = owned_native_schedules();
        let expected = originals.iter().map(encoded_schedule).collect::<Vec<_>>();
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 31;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 30, &cancel);
        let copied = originals
            .iter()
            .map(|schedule| {
                Builder::<CopyKey>::copy_schedule(schedule, &mut admission, &cancel).unwrap()
            })
            .collect::<Vec<_>>();
        drop(originals);
        for (schedule, expected) in copied.iter().zip(&expected) {
            assert_eq!(schedule.as_bytes(), expected);
            assert_eq!(
                encoded_schedule(schedule),
                *expected,
                "the separately owned Document must encode the same complete payload"
            );
        }
        assert_eq!(
            copied
                .iter()
                .map(encoded_schedule)
                .collect::<BTreeSet<_>>()
                .len(),
            4,
            "opaque selectors must not collapse to the nonrandom Boolean identity"
        );
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn native_schedule_copy_exact_and_short_original_prefix_stop_without_partial_result() {
        let schedules = owned_native_schedules();
        let original = &schedules[0];
        let expected = encoded_schedule(original);
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 31;
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 30, &cancel);
            let copied =
                Builder::<CopyKey>::copy_schedule(original, &mut admission, &cancel).unwrap();
            assert_eq!(encoded_schedule(&copied), expected);
        }
        let native_spent = storage;
        assert!(native_spent > 31 + u64::try_from(expected.len()).unwrap(),
            "the original reader owns temporary and retained Document/writer requests, not just bytes");
        for short in [false, true] {
            let mut storage = 31;
            let bound = native_spent - u64::from(short);
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
            match (
                short,
                Builder::<CopyKey>::copy_schedule(original, &mut admission, &cancel),
            ) {
                (false, Ok(copied)) => {
                    assert_eq!(copied.as_bytes(), expected);
                    assert_eq!(encoded_schedule(&copied), expected);
                }
                (
                    true,
                    Err(Error::Document(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        bound: actual_bound,
                        actual,
                    })),
                ) => {
                    assert_eq!(actual_bound, bound);
                    assert_eq!(actual, native_spent);
                }
                (_, other) => panic!("complete native copy disposition changed: {other:?}"),
            }
            drop(admission);
            if short {
                assert!(
                    storage > 31 && storage < native_spent,
                    "all admitted partial native work stays spent after late refusal"
                );
            } else {
                assert_eq!(storage, native_spent);
            }
            assert_eq!(encoded_schedule(original), expected);
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn native_schedule_copy_first_work_and_original_deadline_precede_storage() {
        let schedules = owned_native_schedules();
        for deadline in [false, true] {
            let mut limits = crate::timed_world::METER;
            limits.work_units = 3;
            let work = WorkScope::new(limits);
            if !deadline {
                work.meter()
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                    .unwrap();
            }
            let cancel = Cancel::new();
            if deadline {
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
            }
            let mut meter = work.meter();
            let mut storage = 31;
            let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 31, &cancel);
            match (
                deadline,
                Builder::<CopyKey>::copy_schedule(&schedules[0], &mut admission, &cancel),
            ) {
                (false, Err(Error::Document(ProbabilityDocumentError::Accounting(error)))) => {
                    assert_eq!(error.limit_kind, LimitKind::WorkUnits);
                }
                (
                    true,
                    Err(Error::Document(ProbabilityDocumentError::Cancelled(
                        CancelCause::Deadline,
                    ))),
                ) => {}
                (_, other) => panic!("the actual caller first stop changed: {other:?}"),
            }
            drop(admission);
            assert_eq!(storage, 31);
            assert_eq!(work.consumed_work(), if deadline { 0 } else { 3 });
        }
    }

    #[trace("FR-196-AC-28", "FR-196-AC-31", "FR-204-AC-45")]
    #[test]
    fn native_copy_family_retains_full_given_fire_and_remaining_histories() {
        let source = native_copy_history();
        let fire = source
            .positions
            .iter()
            .find_map(|position| match &position.control {
                GeneralLongRunControl::Fire {
                    ready, given, tie, ..
                } if given.len() == 3 && tie.len() == 3 => Some((ready, given, tie)),
                _ => None,
            })
            .expect("the complete original three-identity Given minimum tie exists");
        let GeneralLongRunControl::Given { given, .. } = &source.positions.iter()
            .find(|position| matches!(&position.control,
                GeneralLongRunControl::Given { ready, given, .. } if ready == fire.0 && given == fire.1))
            .expect("the immutable original public Given vector survives copying").control
        else { unreachable!() };
        assert!(given.iter().all(|(_, delay)| *delay == 1));
        assert_eq!(
            given
                .iter()
                .map(|(schedule, _)| encoded_schedule(schedule))
                .collect::<Vec<_>>(),
            fire.2.iter().map(encoded_schedule).collect::<Vec<_>>()
        );
        let remaining = source
            .positions
            .iter()
            .find_map(|position| match &position.control {
                GeneralLongRunControl::Tied { remaining, .. } if remaining.len() == 2 => {
                    Some(remaining)
                }
                _ => None,
            })
            .expect("an actual first due post retains the other original identities");
        for schedule in remaining {
            assert!(fire
                .2
                .iter()
                .any(|original| encoded_schedule(original) == encoded_schedule(schedule)));
            assert_eq!(encoded_schedule(schedule), schedule.as_bytes());
        }
        assert!(
            source
                .positions
                .iter()
                .any(|position| matches!(position.control, GeneralLongRunControl::Wait { .. })),
            "the original Given wait control is materialized"
        );
    }

    #[trace("FR-196-AC-31", "FR-204-AC-45")]
    #[test]
    fn genuine_native_fire_copy_stops_at_late_tie_without_refunding_given_prefix() {
        let source = native_copy_history();
        let fire = source
            .positions
            .iter()
            .find_map(|position| match &position.control {
                control @ GeneralLongRunControl::Fire { given, tie, .. }
                    if given.len() == 3 && tie.len() == 3 =>
                {
                    Some(control)
                }
                _ => None,
            })
            .expect("a genuine complete Fire control");
        let GeneralLongRunControl::Fire {
            ready, given, tie, ..
        } = fire
        else {
            unreachable!()
        };
        let fire_before = fire.to_json().unwrap();
        let original_given = source
            .positions
            .iter()
            .find_map(|position| match &position.control {
                control @ GeneralLongRunControl::Given {
                    ready: old,
                    given: rows,
                    ..
                } if old == ready && rows == given => Some(control),
                _ => None,
            })
            .expect("a genuine Given counterpart with the same complete prefix");
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 31;
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 30, &cancel);
            let copied = original_given
                .clone_with_budget(IdentityLimits::default(), &mut admission, &cancel)
                .map_err(|error| admission.refusal(error))
                .unwrap();
            assert_eq!(copied.to_json().unwrap(), original_given.to_json().unwrap());
        }
        let given_spent = storage;
        let mut storage = 31;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, given_spent, &cancel);
        let result = fire
            .clone_with_budget(IdentityLimits::default(), &mut admission, &cancel)
            .map_err(|error| admission.refusal(error));
        assert!(matches!(result, Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
        }) if bound == given_spent && actual == given_spent
            + u64::try_from(tie.len() * std::mem::size_of::<Schedule>()).unwrap()));
        drop(admission);
        assert_eq!(
            storage, given_spent,
            "all genuine Given fields were copied before the denied tie allocation"
        );
        assert_eq!(fire.to_json().unwrap(), fire_before);
    }
}

#[cfg(test)]
mod observation_index_tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
    use ix_trace_rs::trace;

    type NativeKey = fn(
        &Position,
        &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

    fn insert(
        indices: &mut SourceSet<usize>,
        index: usize,
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<Option<()>, Error> {
        indices.insert_by_with(
            index,
            (),
            admission,
            Builder::<NativeKey>::collection_work,
            Builder::<NativeKey>::reserve_capacity,
            |admission, left, right| {
                Builder::<NativeKey>::collection_work(admission, Some(1))?;
                Ok(left.cmp(right))
            },
        )
    }

    #[trace("FR-196-AC-30", "FR-204-AC-45")]
    #[test]
    fn edge_index_set_orders_deduplicates_and_queries_through_original_admission() {
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let mut indices = SourceSet::new(true);
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
            for index in [9, 2, 5] {
                assert_eq!(insert(&mut indices, index, &mut admission).unwrap(), None);
            }
        }
        assert_eq!(indices.keys().copied().collect::<Vec<_>>(), vec![2, 5, 9]);
        let SourceMap::Admitted(records) = &indices else {
            panic!("the producer index set uses original admitted storage");
        };
        let pointer = records.as_ptr();
        let capacity = records.capacity();
        let before = storage;
        let spent = work.consumed_work();
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, before, &cancel);
            assert_eq!(insert(&mut indices, 5, &mut admission).unwrap(), Some(()));
            assert!(indices
                .get_by(&9, &mut |left, right| {
                    Builder::<NativeKey>::collection_work(&mut admission, Some(1))?;
                    Ok::<_, Error>(left.cmp(right))
                })
                .unwrap()
                .is_some());
            assert!(indices
                .get_by(&4, &mut |left, right| {
                    Builder::<NativeKey>::collection_work(&mut admission, Some(1))?;
                    Ok::<_, Error>(left.cmp(right))
                })
                .unwrap()
                .is_none());
        }
        let SourceMap::Admitted(records) = &indices else {
            unreachable!();
        };
        assert_eq!((records.as_ptr(), records.capacity()), (pointer, capacity));
        assert_eq!(indices.keys().copied().collect::<Vec<_>>(), vec![2, 5, 9]);
        assert_eq!(
            storage, before,
            "duplicate and borrowed queries request no new backing storage"
        );
        assert!(
            work.consumed_work() > spent,
            "the actual caller pays native comparisons/replacement"
        );
    }

    #[trace("FR-196-AC-30", "FR-204-AC-45")]
    #[test]
    fn edge_index_set_growth_denies_before_mutation_without_refunding_prefix() {
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 17;
        let mut indices = SourceSet::new(true);
        {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
            insert(&mut indices, 0, &mut admission).unwrap();
            loop {
                let SourceMap::Admitted(records) = &indices else {
                    unreachable!();
                };
                if records.len() == records.capacity() {
                    break;
                }
                let next = records.len();
                insert(&mut indices, next, &mut admission).unwrap();
            }
        }
        let SourceMap::Admitted(records) = &indices else {
            unreachable!();
        };
        let before_keys = indices.keys().copied().collect::<Vec<_>>();
        let (pointer, capacity) = (records.as_ptr(), records.capacity());
        let before = storage;
        let bound = before + u64::try_from(std::mem::size_of::<(usize, ())>()).unwrap();
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
        assert!(matches!(insert(&mut indices, capacity, &mut admission),
            Err(Error::Document(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes, bound: actual, ..
            })) if actual == bound));
        drop(admission);
        let SourceMap::Admitted(records) = &indices else {
            unreachable!();
        };
        assert_eq!((records.as_ptr(), records.capacity()), (pointer, capacity));
        assert_eq!(indices.keys().copied().collect::<Vec<_>>(), before_keys);
        assert_eq!(storage, before);
    }

    #[trace("FR-196-AC-30", "FR-204-AC-45")]
    #[test]
    fn edge_index_set_preserves_concrete_owner_first_work_storage_and_deadline_causes() {
        for case in 0..3 {
            let mut limits = crate::timed_world::METER;
            if case == 1 {
                limits.work_units = 3;
            }
            let work = WorkScope::new(limits);
            if case == 1 {
                work.meter()
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                    .unwrap();
            }
            let cancel = Cancel::new();
            if case == 2 {
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
            }
            let mut meter = work.meter();
            let mut storage = 17;
            // Storage is exhausted in every case; native work/cancel precedes reserve.
            let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 17, &cancel);
            let mut indices = SourceSet::new(true);
            match (case, insert(&mut indices, 7, &mut admission)) {
                (
                    0,
                    Err(Error::Document(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        bound: 17,
                        ..
                    })),
                ) => {}
                (1, Err(Error::Document(ProbabilityDocumentError::Accounting(error)))) => {
                    assert_eq!(error.limit_kind, LimitKind::WorkUnits)
                }
                (
                    2,
                    Err(Error::Document(ProbabilityDocumentError::Cancelled(
                        CancelCause::Deadline,
                    ))),
                ) => {}
                (_, other) => panic!("native first cause changed: {other:?}"),
            }
            let SourceMap::Admitted(records) = &indices else {
                unreachable!();
            };
            assert_eq!((records.len(), records.capacity()), (0, 0));
            drop(admission);
            assert_eq!(storage, 17);
            if case == 1 {
                assert_eq!(work.consumed_work(), 3);
            }
        }
    }
}

#[cfg(test)]
mod planner_buffer_tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
    use ix_trace_rs::trace;

    type NativeKey = fn(
        &Position,
        &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

    #[allow(
        clippy::type_complexity,
        reason = "Move genuine native source payloads and the original accounting owners into the buffer controls."
    )]
    fn original_planner_payloads() -> (
        Vec<ProbabilityProductKey>,
        Position,
        u64,
        WorkScope,
        Cancel,
        u64,
    ) {
        let world = crate::timed_world::general_original_share_world(
            false,
            ">= rational(1,4)",
            "<= rational(3,4)",
        );
        let cancel = Cancel::new();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Lower")
            .unwrap();
        let ProbForm::LongRunFraction { predicate, .. } = &claim.form else {
            panic!("native delay fraction")
        };
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let reference = world.reference("c");
        let exact_limits = crate::exact_probabilistic::ExactProbLimits::default();
        let limits = ProbabilityDocumentLimits::for_exact(&exact_limits, system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid =
            super::super::grid::derive(&timed, claim, &exact_limits, &cancel, &mut admission)
                .unwrap();
        let keys = key::NativeKeys::new(
            &timed,
            &grid.caps,
            grid.scale,
            Some(&reference),
            None,
            IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap();
        let initial = timed
            .initial_with_budget(IdentityLimits::default(), &mut admission, &cancel)
            .unwrap()
            .remove(0);
        let mut live = Vec::new();
        for (at, place) in timed.places().iter().enumerate() {
            if admitted_live(&timed, place, initial.discrete(), &mut admission).unwrap() {
                live.push(at);
            }
        }
        let live_caps = live.iter().map(|at| grid.caps[*at]).collect::<Vec<_>>();
        let places = vec![fsl_replay::ClockPlace::Integer(0); live.len()];
        let region = crate::exact_probabilistic::region::Region::of(&live_caps, &places).unwrap();
        let source = Source {
            product: ProbProduct {
                states: Vec::new(),
                kind: ProductKind::Mdp,
                edges: Vec::new(),
                initial: Vec::new(),
                decided: Vec::new(),
                labels: Vec::new(),
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            },
            positions: Vec::new(),
            enabled: Vec::new(),
            observations: SourceSet::new(true),
            dead: Vec::new(),
            residual_choice: false,
            physical_locks: Vec::new(),
            continuation: None,
        };
        let mut builder = Builder {
            system: &system,
            timed: &timed,
            predicate,
            claim,
            activation: None,
            binding: Some(&reference),
            instance: Some(instance),
            caps: &grid.caps,
            scale: grid.scale,
            limits,
            cancel: &cancel,
            admission,
            key: |position: &Position, budget: &mut ProbabilityKeyAdmission<'_>| {
                keys.key(&timed, position, budget, &cancel)
            },
            source,
            known: SourceMap::new(true),
            pending: VecDeque::new(),
            windows: Vec::new(),
        };
        let (phase, held) = builder.observe(&initial, None).unwrap();
        let (model, _) = initial.into_parts();
        let position = Position {
            model: Rc::new(model),
            geometry: Geometry {
                corner: vec![0; live.len()],
                live,
                region,
            },
            phase,
            control: GeneralLongRunControl::Ready { held },
            tail: DigitalTail::Running,
            selected: None,
            pending: None,
        };
        let root = builder.intern(position).unwrap();
        let instance = Builder::<NativeKey>::copy_owned_instance(
            builder.instance.as_ref().unwrap(),
            &mut builder.admission,
        )
        .unwrap();
        builder
            .source
            .product
            .initial
            .push((0, Some(instance), ProbStateId(root)));
        let windows = builder.current_windows(root).unwrap();
        assert_eq!(
            windows.len(),
            3,
            "two original A identities and one B identity"
        );
        assert!(Rc::ptr_eq(
            &windows,
            &builder.current_windows(root).unwrap()
        ));
        let first = builder.ready_reference(root).unwrap();
        assert_eq!(
            first,
            *builder.source.product.states[root]
                .certificate_state
                .as_ref()
                .unwrap()
        );
        assert_ne!(
            first.as_bytes().as_ptr(),
            builder.source.product.states[root]
                .certificate_state
                .as_ref()
                .unwrap()
                .as_bytes()
                .as_ptr()
        );
        builder.expand_pending().unwrap();
        assert!(
            Rc::ptr_eq(&windows, &builder.current_windows(root).unwrap()),
            "the original Ready cache is reused after all physical posts"
        );
        let mut due_controls = 0;
        for at in 0..builder.source.positions.len() {
            if matches!(
                builder.source.positions[at].control,
                GeneralLongRunControl::Fire { .. } | GeneralLongRunControl::Tied { .. }
            ) {
                let (fire, due) = builder.due(at).unwrap();
                assert!(!due.is_empty());
                assert!(Builder::<NativeKey>::known_id(
                    &builder.known,
                    &mut builder.admission,
                    fire.as_bytes()
                )
                .unwrap()
                .is_some());
                due_controls += 1;
                if due_controls == 2 {
                    break;
                }
            }
        }
        assert!(due_controls > 0);
        let position = builder.source.positions.pop().unwrap();
        let keys = std::mem::take(&mut builder.source.product.states)
            .into_iter()
            .map(|state| state.certificate_state.unwrap())
            .collect::<Vec<_>>();
        assert!(keys.len() > 2);
        drop(builder);
        (keys, position, storage, work, cancel, limits.storage_bytes)
    }

    #[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-45")]
    #[test]
    fn general_planner_buffers_keep_native_ready_cache_due_and_payloads() {
        let (keys, position, storage, _, _, _) = original_planner_payloads();
        assert!(storage > 23);
        assert!(keys.windows(2).any(|pair| pair[0] != pair[1]));
        assert!(!position.geometry.live.is_empty());
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_planner_scalar_copy_keeps_exact_prefix_short_work_and_deadline() {
        let (_, position, mut storage, work, cancel, _) = original_planner_payloads();
        let original = &position.geometry.corner;
        assert!(!original.is_empty());
        let bytes = u64::try_from(original.len() * std::mem::size_of::<u64>()).unwrap();
        let mut meter = work.meter();
        let paid = storage;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes, &cancel);
        let copied = Builder::<NativeKey>::copied_scalars(&mut admission, original).unwrap();
        assert_eq!(copied, *original);
        assert_ne!(copied.as_ptr(), original.as_ptr());
        drop(admission);
        assert_eq!(storage, paid + bytes);
        let paid = storage;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes - 1, &cancel);
        assert!(
            matches!(Builder::<NativeKey>::copied_scalars(&mut admission, original),
            Err(Error::Document(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, actual, .. })) if actual == paid + bytes)
        );
        drop(admission);
        assert_eq!(storage, paid);
        let remaining = crate::timed_world::METER.work_units - work.consumed_work();
        work.meter()
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
            .unwrap();
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid, &cancel);
        assert!(
            matches!(Builder::<NativeKey>::copied_scalars(&mut admission, original),
            Err(Error::Document(ProbabilityDocumentError::Accounting(record))) if record.limit_kind == LimitKind::WorkUnits)
        );
        drop(admission);
        cancel.cancel(CancelCause::Deadline);
        cancel.cancel(CancelCause::Requested);
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid, &cancel);
        assert!(matches!(
            Builder::<NativeKey>::copied_scalars(&mut admission, original),
            Err(Error::Document(ProbabilityDocumentError::Cancelled(
                CancelCause::Deadline
            )))
        ));
        drop(admission);
        assert_eq!(storage, paid);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_distinct_byte_storage_copies_native_duplicates_then_stops_growth() {
        let (keys, _, mut storage, work, cancel, original_bound) = original_planner_payloads();
        let mut meter = work.meter();
        let mut distinct = SourceSet::new(true);
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, original_bound, &cancel);
        assert!(
            Builder::<NativeKey>::retain_distinct_key(&mut admission, &mut distinct, &keys[0])
                .unwrap()
        );
        assert_ne!(
            distinct.keys().next().unwrap().as_ptr(),
            keys[0].as_bytes().as_ptr()
        );
        drop(admission);
        let paid = storage;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, original_bound, &cancel);
        assert!(!Builder::<NativeKey>::retain_distinct_key(
            &mut admission,
            &mut distinct,
            &keys[0]
        )
        .unwrap());
        drop(admission);
        assert_eq!(
            storage,
            paid + u64::try_from(keys[0].as_bytes().len()).unwrap()
        );
        let mut next = 1;
        loop {
            let SourceMap::Admitted(records) = &distinct else {
                panic!("native admitted set")
            };
            if records.len() == records.capacity() {
                break;
            }
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, original_bound, &cancel);
            assert!(Builder::<NativeKey>::retain_distinct_key(
                &mut admission,
                &mut distinct,
                &keys[next]
            )
            .unwrap());
            next += 1;
        }
        let SourceMap::Admitted(records) = &distinct else {
            unreachable!()
        };
        let old = records.len();
        let requested =
            u64::try_from(records.capacity() * 2 * std::mem::size_of::<(Vec<u8>, ())>()).unwrap();
        let key = &keys[next];
        let key_bytes = u64::try_from(key.as_bytes().len()).unwrap();
        let paid = storage;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + key_bytes, &cancel);
        assert!(
            matches!(Builder::<NativeKey>::retain_distinct_key(&mut admission, &mut distinct, key),
            Err(Error::Document(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, actual, .. })) if actual == paid + key_bytes + requested)
        );
        drop(admission);
        assert_eq!(
            storage,
            paid + key_bytes,
            "the input copy stays spent after record-growth refusal"
        );
        assert_eq!(distinct.len(), old);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_planner_queue_admits_descriptor_and_moves_complete_native_position() {
        let (_, position, mut storage, work, cancel, _) = original_planner_payloads();
        let model = Rc::as_ptr(&position.model);
        let corner = position.geometry.corner.as_ptr();
        let bytes = u64::try_from(std::mem::size_of::<(Position, Vec<Schedule>)>()).unwrap();
        let paid = storage;
        let mut meter = work.meter();
        let mut queue: VecDeque<(Position, Vec<Schedule>)> = VecDeque::new();
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes - 1, &cancel);
        assert!(
            matches!(Builder::<NativeKey>::reserve_queue_capacity(&mut admission, &mut queue, 1),
            Err(Error::Document(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, actual, .. })) if actual == paid + bytes)
        );
        assert!(queue.is_empty());
        drop(admission);
        assert_eq!(storage, paid);
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid + bytes, &cancel);
        Builder::<NativeKey>::reserve_queue_capacity(&mut admission, &mut queue, 1).unwrap();
        queue.push_back((position, Vec::new()));
        let (position, _) = queue.pop_front().unwrap();
        assert_eq!(Rc::as_ptr(&position.model), model);
        assert_eq!(position.geometry.corner.as_ptr(), corner);
        drop(admission);
        assert_eq!(storage, paid + bytes);
        let paid = storage;
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, paid, &cancel);
        Builder::<NativeKey>::reserve_queue_capacity(&mut admission, &mut queue, 1).unwrap();
        queue.push_back((position, Vec::new()));
        assert_eq!(Rc::as_ptr(&queue.front().unwrap().0.model), model);
        drop(admission);
        assert_eq!(
            storage, paid,
            "existing descriptor capacity is reused without rebilling moved payloads"
        );
    }
}
