// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106 "Clock-reference domains": the finite candidate set of a
//! `Reference<Clock>` value, read from declared clock places, the exact
//! admitted owner populations and the selector range, never from a map key,
//! an allocation ordinal or a state-node id.

use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::{
    Bounds, ClockPlaceReference, NodeKey, ObjectReference, StorageBox, StorageBudget, Value,
    ValueType,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::eval_storage::LeasedVec;
use fsl_foundation::exec::StorageOwner;
use fsl_semantics::model::clock_reference::encode_identity_text_with;
use fsl_semantics::model::clock_reference::identity::{
    Decimal, PathEntry, PlaceIdentity, PopulationProjectionError,
};

use super::domain::values::Values;
use super::domain::{clock_reference_as_object, clock_reference_paths, Domain};
use super::walk::Walk;
use super::{ModelKeyError, ModelKeyExpansionError, ModelSystem};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;

mod construction;

/// Selector maxima authenticated by a timed subject's live-clock bound.
#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::simulation) struct ClockSelectorMaxima {
    ranges: Arc<BTreeMap<NodeKey, Vec<u64>>>,
    pub(super) sparse: Vec<ClockTuples>,
}

/// An open nested template consumes only the exact ordered tuples of its
/// owner. Empty rows are absent here but affect subsequent slot indices.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct ClockTuples {
    pub(super) template: NodeKey,
    pub(super) populations: Arc<[super::DeclarationKey]>,
    pub(super) key: String,
    pub(super) tuples: Vec<Vec<u64>>,
}

impl From<BTreeMap<NodeKey, Vec<u64>>> for ClockSelectorMaxima {
    fn from(ranges: BTreeMap<NodeKey, Vec<u64>>) -> Self {
        Self {
            ranges: Arc::new(ranges),
            sparse: Vec::new(),
        }
    }
}

impl std::ops::Deref for ClockSelectorMaxima {
    type Target = BTreeMap<NodeKey, Vec<u64>>;
    fn deref(&self) -> &Self::Target {
        &self.ranges
    }
}

struct SelectorChoices<'a> {
    ranges: Vec<(Decimal, u64)>,
    sparse: Option<&'a [Vec<u64>]>,
    count: u128,
}

pub(super) struct ClockReferenceChoices {
    pub(super) values: Vec<ClockPlaceReference>,
    pub(super) populations: Vec<NodeKey>,
}

enum ClockChoiceFailure {
    Native(ClockDomainRefusal),
    Stopped(ExpansionFailure),
}

/// Where the chooser's constructions are admitted: under a route's bounds
/// and a storage owner, or through a diagnostic evaluator's constructor.
enum ClockChoiceFunding<'call, 'constructor> {
    Ordinary {
        bounds: &'call Bounds,
        storage: &'call StorageBudget,
    },
    Diagnostic {
        construct: &'call super::walk::DiagnosticValueConstructor<'constructor>,
        identity: IdentityLimits,
    },
}

impl From<ClockDomainRefusal> for ClockChoiceFailure {
    fn from(error: ClockDomainRefusal) -> Self {
        Self::Native(error)
    }
}

impl From<ExpansionFailure> for ClockChoiceFailure {
    fn from(error: ExpansionFailure) -> Self {
        Self::Stopped(error)
    }
}

/// The expansion stop of a construction that did not complete: a kernel stop
/// keeps its cause, a refused allocation its measured size.
pub(super) fn construction_stop(error: ModelKeyExpansionError) -> ExpansionFailure {
    match error {
        ModelKeyExpansionError::Expansion(stop) => stop,
        ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => super::walk::stopped(stop),
        ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        })) => ExpansionFailure::allocation(requested),
        ModelKeyExpansionError::Key(_) => super::walk::stop(super::BROKEN),
    }
}

impl ClockChoiceFunding<'_, '_> {
    const fn diagnostic(&self) -> bool {
        matches!(self, Self::Diagnostic { .. })
    }

    /// Run one owned-data construction step under this funding.
    fn prepare<T>(
        &self,
        system: &ModelSystem<'_>,
        prepare: &mut impl FnMut(&mut Values<'_>) -> Result<T, ModelKeyExpansionError>,
    ) -> Result<T, ClockChoiceFailure> {
        match self {
            Self::Ordinary { bounds, storage } => {
                let mut values = Values::over(bounds, storage);
                let result = prepare(&mut values);
                match values.stopped.take() {
                    Some(error) => Err(error),
                    None => result,
                }
                .map_err(|error| ClockChoiceFailure::Stopped(construction_stop(error)))
            }
            Self::Diagnostic { construct, .. } => Ok(super::walk::prepare_native_values(
                system, construct, prepare,
            )?),
        }
    }

    /// Construct one value the chooser returns. A diagnostic constructor
    /// retains it under its own owner.
    fn construct(
        &self,
        system: &ModelSystem<'_>,
        build: &mut impl FnMut(&mut Values<'_>) -> Result<Option<Value>, ModelKeyExpansionError>,
    ) -> Result<Option<Value>, ClockChoiceFailure> {
        match self {
            Self::Ordinary { .. } => self.prepare(system, build),
            Self::Diagnostic { construct, .. } => Ok(super::walk::construct_native_value(
                system, construct, build,
            )?),
        }
    }
}

/// Why a `Reference<Clock>` domain cannot be enumerated. None of these is an
/// empty domain: a caller never ranges a hidden field or parameter over fewer
/// values than FR-106 specifies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClockDomainRefusal {
    /// A declared place has a collection slot with no declared maximum and no
    /// exploration-derived one; the bound check names it as `RequiresBound`.
    UnboundedSlot {
        /// The clock-place template.
        clock: NodeKey,
        /// The collection entry's position among the place's slots.
        slot: usize,
    },
    /// A declared maximum is not a machine integer.
    UnparseableMaximum {
        /// The clock-place template.
        clock: NodeKey,
        /// The declared maximum, as written.
        maximum: String,
    },
    /// Candidate generation or admitted-seed traversal exceeds its work bound.
    TooMany {
        /// The `max_candidates` bound.
        limit: u64,
    },
    /// This route carries no authenticated declaration table, so no owner
    /// population authority validates a place identity.
    MissingAuthority,
    /// An admitted clock-place value cannot be represented as a model identity.
    InvalidAdmittedSeed,
    /// Canonical construction of an admitted candidate hit an encoding limit or allocation refusal.
    Encoding(EncodingRefusal),
    /// The construction stopped under the route's bounds or storage: a
    /// cancellation or deadline, a value or storage limit, or a refused
    /// allocation. It is never a property of the domain.
    Stopped(ExpansionFailure),
}

type Candidates = Result<(Vec<ClockPlaceReference>, bool), ClockDomainRefusal>;

#[derive(Clone)]
pub(super) struct CachedClockCandidates {
    values: Arc<Vec<ClockPlaceReference>>,
    complete: bool,
}

/// The original admitted clock-place candidates, shared with a prepared proof.
#[derive(Clone, Debug)]
pub struct ProofClockPlaces(ProofClockStorage);

#[derive(Clone, Debug)]
enum ProofClockStorage {
    Retained(Arc<Vec<ClockPlaceReference>>),
    Scoped(StorageBox<LeasedVec<ClockPlaceReference>>),
}

impl ProofClockPlaces {
    /// Exact candidate identities in the native model's order, independent of state liveness.
    pub fn as_slice(&self) -> &[ClockPlaceReference] {
        match &self.0 {
            ProofClockStorage::Retained(values) => values.as_slice(),
            ProofClockStorage::Scoped(values) => values.as_slice(),
        }
    }
}

impl ModelSystem<'_> {
    /// The same native clock producer, retaining the population at the point
    /// each choice is generated or read from its admitted typed seed.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn clock_reference_choices_for(
        &self,
        value_type: &ValueType,
        selectors: Option<&ClockSelectorMaxima>,
        walk: &Walk<'_, '_, '_>,
    ) -> Result<Option<ClockReferenceChoices>, ExpansionFailure> {
        self.clock_reference_choices_with_constructor(
            value_type,
            selectors,
            walk.diagnostic_value_constructor
                .ok_or_else(|| super::walk::stop(super::BROKEN))?,
            walk.diagnostic_identity
                .ok_or_else(|| super::walk::stop(super::BROKEN))?,
        )
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn clock_reference_choices_with_constructor(
        &self,
        value_type: &ValueType,
        selectors: Option<&ClockSelectorMaxima>,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
        identity: IdentityLimits,
    ) -> Result<Option<ClockReferenceChoices>, ExpansionFailure> {
        let mut populations = Vec::new();
        self.clock_reference_values_with_constructor(
            value_type,
            selectors,
            construct,
            identity,
            Some(&mut populations),
        )
        .map(|values| {
            values.map(|values| ClockReferenceChoices {
                values,
                populations,
            })
        })
    }

    /// Use the original paid producer without inventing a population column
    /// for an unattributed initial-state value domain.
    #[implements("FR-226-AC-13")]
    pub(super) fn clock_reference_values_with_constructor(
        &self,
        value_type: &ValueType,
        selectors: Option<&ClockSelectorMaxima>,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
        identity: IdentityLimits,
        populations: Option<&mut Vec<NodeKey>>,
    ) -> Result<Option<Vec<ClockPlaceReference>>, ExpansionFailure> {
        self.diagnostic_budget
            .as_ref()
            .ok_or_else(|| super::walk::stop(super::BROKEN))?;
        let paths = super::walk::prepare_native_values(self, construct, &mut |admission| {
            let paths =
                super::domain::clock_reference_paths_with(value_type, self.types, admission);
            paths.ok_or_else(|| {
                admission.stopped.take().unwrap_or_else(|| {
                    ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                })
            })
        })?;
        if paths.is_empty() {
            return Ok(Some(Vec::new()));
        }
        match self.build_clock_reference_choices(
            selectors,
            &ClockChoiceFunding::Diagnostic {
                construct,
                identity,
            },
            populations,
        ) {
            Ok((values, _)) => Ok(Some(values)),
            Err(ClockChoiceFailure::Stopped(stop)) => Err(stop),
            Err(ClockChoiceFailure::Native(ClockDomainRefusal::TooMany { limit })) => {
                if let Some(accounting) = &self.diagnostic_budget {
                    let mut stopped = accounting.stopped.lock().expect("diagnostic stop lock");
                    if stopped.is_none() {
                        *stopped = Some(
                            fsl_foundation::budget::BudgetStop::Limit(
                                fsl_foundation::diagnostic::LimitExceeded::new(
                                    fsl_foundation::setting::Setting::ExpansionMaxCandidates,
                                    limit,
                                    u128::from(limit) + 1,
                                ),
                            )
                            .into(),
                        );
                    }
                }
                Err(super::walk::exhausted(
                    crate::simulation::expansion::ExpansionLimit::MaxCandidates,
                    limit,
                    limit.saturating_add(1),
                ))
            }
            Err(ClockChoiceFailure::Native(ClockDomainRefusal::Stopped(stop))) => Err(stop),
            Err(ClockChoiceFailure::Native(_)) => Ok(None),
        }
    }

    /// Every valid `Reference<Clock>` identity of this model universe under the
    /// declared selector maxima (FR-106 "Clock-reference domains"): the declared
    /// clock places of each admitted owner, then each identity the initial
    /// snapshots admitted.
    ///
    /// # Errors
    ///
    /// [`ClockDomainRefusal`] when the domain is not finite under the declared
    /// maxima, exceeds the candidate bound, or the route has no declaration
    /// table, and [`ClockDomainRefusal::Stopped`] when the construction stops
    /// under `ctx`.
    pub fn clock_reference_identities(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Arc<Vec<ObjectReference>>, ClockDomainRefusal> {
        let candidates = self.clock_reference_candidates(None, ctx)?;
        Ok(Arc::new(objects_of(&candidates, ctx)?))
    }

    /// Share the original model's admitted clock-place candidates under its declared bounds.
    /// An unprepared domain returns `None` without constructing or funding candidates.
    ///
    /// # Errors
    /// An existing admission refusal or the caller's original stop.
    pub fn retained_clock_place_references(
        &self,
        bounds: &Bounds,
    ) -> Result<Option<Arc<Vec<ClockPlaceReference>>>, ClockDomainRefusal> {
        self.retained_clock_reference_candidates(None, bounds)
    }

    /// Admit or share the exact clock candidates under a prepared proof's resource owners.
    ///
    /// # Errors
    /// The native domain refusal or the original caller's resource stop.
    pub fn prepare_clock_place_references(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ProofClockPlaces, ClockDomainRefusal> {
        self.prepare_clock_references(None, bounds, storage)
    }

    pub(super) fn prepare_clock_references(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ProofClockPlaces, ClockDomainRefusal> {
        if let Some(retained) = self.retained_clock_reference_candidates(selectors, bounds)? {
            return Ok(ProofClockPlaces(ProofClockStorage::Retained(retained)));
        }
        let stopped = |stop| ClockDomainRefusal::Stopped(ExpansionFailure::from_stop(stop));
        let owner = StorageOwner::new(storage.clone(), "storage.workspace_bytes");
        let mut values = LeasedVec::new(&owner).map_err(stopped)?;
        self.collect_clock_reference_choices(
            selectors,
            &ClockChoiceFunding::Ordinary { bounds, storage },
            None,
            Some(self.identity_limits()),
            &mut |candidate| {
                values
                    .push(candidate)
                    .map_err(stopped)
                    .map_err(ClockChoiceFailure::from)
            },
        )
        .map_err(|error| match error {
            ClockChoiceFailure::Native(refusal) => refusal,
            ClockChoiceFailure::Stopped(stop) => ClockDomainRefusal::Stopped(stop),
        })?;
        let scoped = StorageBox::admitted(values, bounds, storage).map_err(stopped)?;
        Ok(ProofClockPlaces(ProofClockStorage::Scoped(scoped)))
    }

    pub(super) fn retained_clock_reference_candidates(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        bounds: &Bounds,
    ) -> Result<Option<Arc<Vec<ClockPlaceReference>>>, ClockDomainRefusal> {
        let poll = || {
            bounds
                .poll()
                .map_err(|stop| ClockDomainRefusal::Stopped(ExpansionFailure::from_stop(stop)))
        };
        poll()?;
        if self.identity_limits() != IdentityLimits::default() {
            return Ok(None);
        }
        let cache = self
            .clock_candidates
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for (selection, candidates) in cache.iter() {
            poll()?;
            if selection.as_ref() == selectors {
                return candidates
                    .as_ref()
                    .map(|cached| cached.complete.then(|| Arc::clone(&cached.values)))
                    .map_err(Clone::clone);
            }
        }
        Ok(None)
    }

    /// [`Self::clock_reference_identities`] under the exploration-derived
    /// selector maxima `maxima` (one maximum per collection slot of each
    /// clock-place template), as a timed subject derives them from its
    /// `max_clocks` bound.
    ///
    /// # Errors
    ///
    /// As [`Self::clock_reference_identities`].
    pub fn clock_reference_identities_under(
        &self,
        maxima: &std::collections::BTreeMap<NodeKey, Vec<u64>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Arc<Vec<ObjectReference>>, ClockDomainRefusal> {
        let candidates = self.clock_reference_candidates(Some(&maxima.clone().into()), ctx)?;
        Ok(Arc::new(objects_of(&candidates, ctx)?))
    }

    /// The candidates under the exploration-derived `selectors` when the caller
    /// has them, else the declared maxima. Cached per distinct selector set, so
    /// two timed subjects with different bounds never share one. A cached
    /// domain holds its bytes in this system's cache storage; a stopped
    /// construction is never cached.
    #[implements("FR-1040-AC-13", "FR-230-AC-78")]
    pub(super) fn clock_reference_candidates(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        ctx: &EvalContext<'_>,
    ) -> Result<Arc<Vec<ClockPlaceReference>>, ClockDomainRefusal> {
        // The live layout changes at each transition. Do not retain a
        // separate model-lifetime cache entry per reached state.
        if selectors.is_some_and(|s| !s.sparse.is_empty()) {
            return self
                .build_clock_reference_candidates(selectors, ctx.bounds(), ctx.builder())
                .map(|(values, _)| Arc::new(values));
        }
        ctx.bounds()
            .poll()
            .map_err(|stop| ClockDomainRefusal::Stopped(ExpansionFailure::from_stop(stop)))?;
        let mut cache = self
            .clock_candidates
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(cached) = cache.get(&selectors.cloned()) {
            return cached
                .as_ref()
                .map(|cached| Arc::clone(&cached.values))
                .map_err(Clone::clone);
        }
        let result = self
            .build_clock_reference_candidates(selectors, ctx.bounds(), &self.cache)
            .map(|(values, complete)| CachedClockCandidates {
                values: Arc::new(values),
                complete,
            });
        if !matches!(&result, Err(ClockDomainRefusal::Stopped(_))) {
            cache.insert(selectors.cloned(), result.clone());
        }
        result.map(|cached| cached.values)
    }

    /// The typed clock-place candidates when `value_type` contains one;
    /// `None` when those candidates cannot be enumerated.
    #[implements("FR-1040-AC-13")]
    pub(super) fn clock_references_for(
        &self,
        value_type: &ValueType,
        selectors: Option<&ClockSelectorMaxima>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Arc<Vec<ClockPlaceReference>>>, ExpansionFailure> {
        if clock_reference_paths(value_type, self.types, ctx)
            .map_err(construction_stop)?
            .is_empty()
        {
            return Ok(Some(Arc::new(Vec::new())));
        }
        match self.clock_reference_candidates(selectors, ctx) {
            Ok(candidates) => Ok(Some(candidates)),
            Err(ClockDomainRefusal::Stopped(stop)) => Err(stop),
            Err(
                ClockDomainRefusal::UnboundedSlot { .. }
                | ClockDomainRefusal::UnparseableMaximum { .. }
                | ClockDomainRefusal::TooMany { .. }
                | ClockDomainRefusal::MissingAuthority
                | ClockDomainRefusal::InvalidAdmittedSeed
                | ClockDomainRefusal::Encoding(_),
            ) => Ok(None),
        }
    }

    /// Whether `value_type` holds no Clock reference, or this universe's Clock
    /// reference candidates can be enumerated for it.
    pub(super) fn clock_candidates_exist(
        &self,
        value_type: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        self.clock_references_for(value_type, None, ctx)
            .map(|candidates| candidates.is_some())
    }

    /// FR-120's domain of `value_type` over `objects`, with the Clock
    /// references of this universe where the type holds any; `None` when the
    /// type has no finite domain here, so every route refuses or skips it as it
    /// does an unbounded type, never ranging it over nothing.
    pub(super) fn domain_with_clocks(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Domain>, ExpansionFailure> {
        let Some(clocks) = self.clock_references_for(value_type, None, ctx)? else {
            return Ok(None);
        };
        Domain::of_with_clock_references(
            value_type,
            objects,
            &clocks,
            self.types,
            &self.record_orders,
            ctx,
        )
        .map_err(construction_stop)
    }

    pub(super) fn map_size_with_clocks(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u128>, ExpansionFailure> {
        let Some(clocks) = self.clock_references_for(value_type, None, ctx)? else {
            return Ok(None);
        };
        Domain::map_size_with_clock_references(
            value_type,
            objects,
            &clocks,
            self.types,
            &self.record_orders,
            ctx,
        )
        .map_err(construction_stop)
    }

    #[implements("FR-1040-AC-13")]
    fn build_clock_reference_candidates(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Candidates {
        match self.build_clock_reference_choices(
            selectors,
            &ClockChoiceFunding::Ordinary { bounds, storage },
            None,
        ) {
            Ok(values) => Ok(values),
            Err(ClockChoiceFailure::Native(error)) => Err(error),
            Err(ClockChoiceFailure::Stopped(stop)) => Err(ClockDomainRefusal::Stopped(stop)),
        }
    }

    /// Count live tuples before constructing identities. A sparse holder
    /// with no live places still supersedes the rectangular range.
    #[implements("FR-226-AC-13", "FR-230-AC-78")]
    fn selector_choices<'a>(
        &self,
        path: &[PathEntry],
        node: &NodeKey,
        key: &str,
        population: &super::DeclarationKey,
        selectors: Option<&'a ClockSelectorMaxima>,
        funding: &ClockChoiceFunding<'_, '_>,
    ) -> Result<SelectorChoices<'a>, ClockChoiceFailure> {
        let ranges = funding.prepare(self, &mut |admission| {
            construction::ranges(path, node, selectors, &mut construction::Funded(admission))
        })??;
        let sparse = match selectors.filter(|s| !s.sparse.is_empty()) {
            None => None,
            Some(s) => funding.prepare(self, &mut |admission| {
                construction::sparse(
                    &s.sparse,
                    node,
                    key,
                    population,
                    &mut construction::Funded(admission),
                )
            })?,
        };
        let count = sparse.map_or_else(
            || {
                ranges.iter().fold(1_u128, |total, (_, maximum)| {
                    total.saturating_mul(u128::from(*maximum))
                })
            },
            |rows| rows.len() as u128,
        );
        Ok(SelectorChoices {
            ranges,
            sparse,
            count,
        })
    }

    /// The bounds the identity codec of a construction runs under.
    fn funding_bounds<'f>(
        &'f self,
        funding: &'f ClockChoiceFunding<'_, '_>,
    ) -> Result<(&'f Bounds, &'f StorageBudget), ClockChoiceFailure> {
        match funding {
            ClockChoiceFunding::Ordinary { bounds, storage } => Ok((bounds, storage)),
            ClockChoiceFunding::Diagnostic { .. } => {
                let accounting = self
                    .diagnostic_budget
                    .as_ref()
                    .ok_or_else(|| super::walk::stop(super::BROKEN))?;
                Ok((accounting.budget.bounds(), accounting.budget.workspace()))
            }
        }
    }

    /// The population node of an admitted seed's place, retained as an
    /// origin column of the diagnostic chooser.
    #[implements("FR-226-AC-13")]
    fn seed_population(
        &self,
        reference: &ClockPlaceReference,
        source: &fsl_semantics::model::clock_reference::normalization::SourceDeclarations,
        funding: &ClockChoiceFunding<'_, '_>,
    ) -> Result<NodeKey, ClockChoiceFailure> {
        use fsl_semantics::model::clock_reference::identity::DeclarationScope;
        let (bounds, storage) = self.funding_bounds(funding)?;
        let mut poll = |_: u64| {
            bounds
                .poll()
                .map_err(crate::simulation::expansion::ExpansionFailure::from_stop)
        };
        let scope =
            PlaceIdentity::population_with(reference.text(), bounds, storage).map_err(|error| {
                match error {
                    PopulationProjectionError::Stopped(stop) => {
                        ClockChoiceFailure::Stopped(ExpansionFailure::from_stop(stop))
                    }
                    PopulationProjectionError::Identity(_) => {
                        ClockChoiceFailure::Native(ClockDomainRefusal::InvalidAdmittedSeed)
                    }
                }
            })?;
        Ok(match scope {
            DeclarationScope::Model {
                identity,
                declaration,
            } => {
                let declared = filament_checked::key::DeclarationKey {
                    package: identity,
                    node: declaration,
                };
                let mut found = None;
                for population in &self.populations {
                    if fsl_semantics::model::key::declaration_equal_with_work(
                        &population.key,
                        &declared,
                        &mut poll,
                    )? {
                        found = Some(&population.key);
                        break;
                    }
                }
                super::walk::population_choice(
                    self,
                    found.ok_or(ClockDomainRefusal::InvalidAdmittedSeed)?,
                )?
            }
            scope @ DeclarationScope::Source { .. } => {
                let population = source
                    .node_for_scope_with_work(&scope, &mut poll)?
                    .ok_or(ClockDomainRefusal::InvalidAdmittedSeed)?;
                super::walk::copied_population_choice(self, population)?
            }
        })
    }

    /// Admit a new candidate into the caller's value list and its population into the
    /// origin column when the caller keeps one.
    #[implements("FR-226-AC-13")]
    fn keep_candidate(
        &self,
        reference: ClockPlaceReference,
        origin: Option<(&mut Vec<NodeKey>, NodeKey)>,
        push: &mut impl FnMut(ClockPlaceReference) -> Result<(), ClockChoiceFailure>,
    ) -> Result<(), ClockChoiceFailure> {
        if let Some((origins, population)) = origin {
            super::walk::fund_reference_origins(self, std::mem::size_of::<NodeKey>())
                .map_err(Walk::origin_failure)?;
            origins
                .try_reserve_exact(1)
                .map_err(|_| super::walk::stop(super::EXHAUSTED))?;
            origins.push(population);
        }
        push(reference)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-230-AC-78")]
    fn build_clock_reference_choices(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        funding: &ClockChoiceFunding<'_, '_>,
        origins: Option<&mut Vec<NodeKey>>,
    ) -> Result<(Vec<ClockPlaceReference>, bool), ClockChoiceFailure> {
        let mut found = Vec::new();
        let complete = self.collect_clock_reference_choices(
            selectors,
            funding,
            origins,
            None,
            &mut |reference| {
                funding.prepare(self, &mut |admission| {
                    let result = admission.room(&mut found, 1);
                    admission.required(result)
                })?;
                found.push(reference);
                Ok(())
            },
        )?;
        Ok((found, complete))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-230-AC-78")]
    fn collect_clock_reference_choices(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        funding: &ClockChoiceFunding<'_, '_>,
        mut origins: Option<&mut Vec<NodeKey>>,
        strict_identity: Option<IdentityLimits>,
        push: &mut impl FnMut(ClockPlaceReference) -> Result<(), ClockChoiceFailure>,
    ) -> Result<bool, ClockChoiceFailure> {
        let identity_limits = strict_identity.unwrap_or_else(|| match funding {
            ClockChoiceFunding::Ordinary { .. } => IdentityLimits::default(),
            ClockChoiceFunding::Diagnostic { identity, .. } => *identity,
        });
        let mut complete = true;
        let Some(table) = self.input.clock_declarations else {
            return Err(ClockDomainRefusal::MissingAuthority.into());
        };
        let diagnostic = funding.diagnostic();
        let limit = self.limits.max_candidates;
        let mut seen = Vec::new();
        let mut charged: u128 = 0;
        let limits = filament_canonical::Limits::new(identity_limits.input_bytes);
        let source = table.source_declarations();
        for population in &self.populations {
            let keys = funding.prepare(self, &mut |admission| {
                construction::universe_keys(
                    &self.universes,
                    &population.key,
                    &mut construction::Funded(admission),
                )
            })?;
            let Some(keys) = keys else {
                if strict_identity.is_some() {
                    let (bounds, storage) = self.funding_bounds(funding)?;
                    for (_, place) in table.run_places() {
                        if self
                            .overlaps(population, &place.owner, bounds, storage)
                            .map_err(ExpansionFailure::from_stop)?
                        {
                            return Err(ClockDomainRefusal::MissingAuthority.into());
                        }
                    }
                }
                complete = false;
                continue;
            };
            let node = match funding {
                ClockChoiceFunding::Diagnostic { .. } => {
                    Some(super::walk::population_choice(self, &population.key)?)
                }
                ClockChoiceFunding::Ordinary { bounds, storage } => {
                    match fsl_semantics::model::key::population_node_key(
                        &population.key,
                        bounds,
                        storage,
                    ) {
                        Ok(node) => Some(node),
                        Err(filament_exact::Stop::Semantic(_)) => None,
                        Err(stop) => return Err(ExpansionFailure::from_stop(stop).into()),
                    }
                }
            };
            let scope = funding.prepare(self, &mut |admission| {
                let scope = source.population_scope_with(
                    &population.key,
                    node.as_ref(),
                    admission.bounds(),
                    admission.budget(),
                );
                Ok(admission.bounded(scope))
            })?;
            // The inner original source-key fault remains separate from a
            // stopped construction, which `prepare` reported above.
            let Some(Ok(scope)) = scope else {
                if strict_identity.is_some() {
                    return Err(ClockDomainRefusal::MissingAuthority.into());
                }
                complete = false;
                continue;
            };
            for key in keys {
                let object = funding.prepare(self, &mut |admission| {
                    construction::initial_object(
                        &self.initial_base,
                        &population.key,
                        key,
                        &mut construction::Funded(admission),
                    )
                })?;
                let Some(object) = object else {
                    continue;
                };
                let value = funding.construct(self, &mut |admission| {
                    Ok(admission
                        .object_reference(&self.model, &object.type_identity, key)
                        .map(Value::Reference))
                })?;
                let owner = match value {
                    Some(Value::Reference(owner)) => owner,
                    None => {
                        if strict_identity.is_some() {
                            return Err(ClockDomainRefusal::InvalidAdmittedSeed.into());
                        }
                        complete = false;
                        continue;
                    }
                    Some(_) => return Err(super::walk::stop(super::BROKEN).into()),
                };
                for (node, place) in table.run_places() {
                    let conforms = funding.prepare(self, &mut |admission| {
                        let conforms =
                            admission.conforms(self.types, owner.object_type(), &place.owner);
                        admission.required(conforms)
                    })?;
                    if !conforms {
                        continue;
                    }
                    let SelectorChoices {
                        ranges,
                        sparse,
                        count,
                    } = self.selector_choices(
                        &place.template.path,
                        node,
                        key,
                        &population.key,
                        selectors,
                        funding,
                    )?;
                    charged = charged.saturating_add(count);
                    if charged > u128::from(limit) {
                        if diagnostic {
                            if let Some(accounting) = &self.diagnostic_budget {
                                let mut stopped =
                                    accounting.stopped.lock().expect("diagnostic stop lock");
                                if stopped.is_none() {
                                    *stopped = Some(
                                        fsl_foundation::budget::BudgetStop::Limit(
                                            fsl_foundation::diagnostic::LimitExceeded::new(
                                                fsl_foundation::setting::Setting::ExpansionMaxCandidates,
                                                limit,
                                                charged,
                                            ),
                                        )
                                        .into(),
                                    );
                                }
                            }
                            return Err(super::walk::exhausted(
                                crate::simulation::expansion::ExpansionLimit::MaxCandidates,
                                limit,
                                u64::try_from(charged).unwrap_or(u64::MAX),
                            )
                            .into());
                        }
                        return Err(ClockDomainRefusal::TooMany { limit }.into());
                    }
                    let tuples = funding.prepare(self, &mut |admission| {
                        construction::product(&ranges, sparse, &mut construction::Funded(admission))
                    })?;
                    for indices in tuples {
                        let mut indices = Some(indices);
                        let identity = funding.prepare(self, &mut |admission| {
                            let population = admission.clock_scope_copy(&scope);
                            let population = admission.required(population)?;
                            let owner = admission.text(key);
                            let owner = admission.required(owner)?;
                            let template = admission.clock_template_copy(place.template.as_ref());
                            let template = admission.required(template)?;
                            Ok(PlaceIdentity {
                                population,
                                owner,
                                template,
                                indices: indices.take().ok_or_else(|| {
                                    ModelKeyExpansionError::Expansion(super::walk::stop(
                                        super::BROKEN,
                                    ))
                                })?,
                            })
                        })?;
                        let mut invalid_identity = None;
                        let value = funding.construct(self, &mut |admission| {
                            use fsl_semantics::model::clock_reference::identity::IdentityError;
                            let text = match encode_identity_text_with(
                                &owner,
                                &identity,
                                limits,
                                admission.bounds(),
                                admission.budget(),
                            ) {
                                Ok(text) => text,
                                Err(IdentityError::Malformed) => {
                                    invalid_identity =
                                        Some(ClockDomainRefusal::InvalidAdmittedSeed);
                                    return Ok(None);
                                }
                                Err(IdentityError::Stopped(stop)) => {
                                    return Err(ModelKeyError::from(stop).into());
                                }
                                Err(IdentityError::Canonical(
                                    error @ (filament_canonical::Error::Limit(_)
                                    | filament_canonical::Error::Allocation { .. }),
                                )) => {
                                    if !diagnostic {
                                        invalid_identity = Some(ClockDomainRefusal::Encoding(
                                            EncodingRefusal::of(&error, identity_limits),
                                        ));
                                        return Ok(None);
                                    }
                                    return Err(ModelKeyError::Encoding(EncodingRefusal::of(
                                        &error,
                                        identity_limits,
                                    ))
                                    .into());
                                }
                                Err(IdentityError::Canonical(_) | IdentityError::Read(_)) => {
                                    invalid_identity =
                                        Some(ClockDomainRefusal::InvalidAdmittedSeed);
                                    return Ok(None);
                                }
                            };
                            let reference = admission.clock_place(owner.universe(), &text);
                            match admission.required(reference)? {
                                Some(reference) => Ok(Some(Value::ClockReference(reference))),
                                None => {
                                    invalid_identity =
                                        Some(ClockDomainRefusal::InvalidAdmittedSeed);
                                    Ok(None)
                                }
                            }
                        })?;
                        let reference = match value {
                            Some(Value::ClockReference(reference)) => reference,
                            None => {
                                if strict_identity.is_some()
                                    || (invalid_identity.is_some() && diagnostic)
                                {
                                    return Err(invalid_identity
                                        .unwrap_or(ClockDomainRefusal::InvalidAdmittedSeed)
                                        .into());
                                }
                                complete = false;
                                continue;
                            }
                            Some(_) => return Err(super::walk::stop(super::BROKEN).into()),
                        };
                        let inserted = funding.prepare(self, &mut |admission| {
                            construction::insert(
                                &mut seen,
                                &reference,
                                &mut construction::Funded(admission),
                            )
                        })?;
                        if inserted {
                            let origin = match &mut origins {
                                Some(origins) => Some((
                                    &mut **origins,
                                    super::walk::population_choice(self, &population.key)?,
                                )),
                                None => None,
                            };
                            self.keep_candidate(reference, origin, push)?;
                        }
                    }
                }
            }
        }
        let mut admitted = Vec::new();
        for state in &self.initial_base {
            for object in state
                .state()
                .populations
                .values()
                .flat_map(|objects| objects.values())
            {
                for value in object.fields.values() {
                    funding.prepare(self, &mut |admission| {
                        construction::collect(
                            value,
                            &mut admitted,
                            &mut charged,
                            limit,
                            &mut construction::Funded(admission),
                        )
                    })??;
                }
            }
        }
        funding.prepare(self, &mut |admission| {
            construction::sort(&mut admitted, &mut construction::Funded(admission))
        })?;
        for reference in admitted {
            let inserted = funding.prepare(self, &mut |admission| {
                construction::insert(&mut seen, &reference, &mut construction::Funded(admission))
            })?;
            if inserted {
                let origin = match &mut origins {
                    Some(origins) => Some((
                        &mut **origins,
                        self.seed_population(&reference, source, funding)?,
                    )),
                    None => None,
                };
                self.keep_candidate(reference, origin, push)?;
            }
        }
        Ok(complete)
    }
}

/// The candidates as object references, each copied under `ctx`.
fn objects_of(
    candidates: &[ClockPlaceReference],
    ctx: &EvalContext<'_>,
) -> Result<Vec<ObjectReference>, ClockDomainRefusal> {
    let mut objects = Vec::new();
    if objects.try_reserve_exact(candidates.len()).is_err() {
        return Err(ClockDomainRefusal::Stopped(ExpansionFailure::allocation(
            candidates
                .len()
                .saturating_mul(std::mem::size_of::<ObjectReference>()),
        )));
    }
    for candidate in candidates {
        let object = clock_reference_as_object(candidate, ctx)
            .map_err(|error| ClockDomainRefusal::Stopped(construction_stop(error)))?
            .ok_or(ClockDomainRefusal::InvalidAdmittedSeed)?;
        objects.push(object);
    }
    Ok(objects)
}

fn charge_seed(work: &mut u128, limit: u64) -> Result<(), ClockDomainRefusal> {
    *work = work.saturating_add(1);
    if *work > u128::from(limit) {
        return Err(ClockDomainRefusal::TooMany { limit });
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use crate::simulation::expansion::ExpansionFailure;
    use filament_exact::{ClockPlaceReference, MapType, Value, ValueType};
    use ix_trace_rs::trace;

    use super::ClockDomainRefusal;

    /// The clock-place seeds of `value`, gathered under a roomy test route.
    pub(super) fn collect_clock_references(
        value: &Value,
        references: &mut Vec<ClockPlaceReference>,
        work: &mut u128,
        limit: u64,
    ) -> Result<(), ClockDomainRefusal> {
        crate::simulation::test_route::with_ctx(|ctx| {
            let mut values = super::super::domain::values::Values::new(ctx);
            super::construction::collect(
                value,
                references,
                work,
                limit,
                &mut super::construction::Funded(&mut values),
            )
            .expect("the roomy test route stops nothing")
        })
    }

    /// A construction stopped by its storage owner or by cancellation
    /// publishes no partial candidate domain and is never cached; the retry
    /// under a live route returns the complete original domain.
    #[trace("FR-1040-AC-13")]
    #[test]
    fn ordinary_clock_domain_stop_is_not_cached_and_retries() {
        use filament_exact::{
            Bounds, Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass,
        };

        let checked = crate::test_native_clock::checked();
        let package = fsl_package_base::CheckedPackage::link(checked.graph);
        let snapshots = crate::test_native_clock::snapshots();
        let route_bounds = crate::simulation::test_route::bounds();
        let mut request =
            crate::test_native_clock_model::request(&package, &checked.packages, &snapshots);
        request.universes[0].keys.push("unused".to_owned());
        let population = request.universes[0].population.clone();
        let system = super::super::ModelSystem::new(
            request,
            &mut crate::simulation::test_route::root(&route_bounds),
        )
        .expect("the original complete snapshot admits");
        let (bounds, storage) = crate::test_support::context();
        let (expected, complete) = system
            .build_clock_reference_candidates(None, &bounds, &storage)
            .expect("the native Clock domain is available");
        assert!(complete);
        assert!(
            !expected.is_empty(),
            "actual declared Clock places are produced"
        );
        assert!(system.clock_candidates.lock().expect("cache").is_empty());

        let refused = system.build_clock_reference_candidates(
            None,
            &bounds,
            &StorageBudget::new(StorageClass::Builder, 0),
        );
        assert!(
            matches!(&refused, Err(ClockDomainRefusal::Stopped(stop))
            if matches!(
                stop,
                ExpansionFailure::Stopped(record)
                    if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                        && record.bound == Some(0)
            )),
            "an unfunded construction is the storage stop: {refused:?}"
        );

        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let cancelled_bounds = Bounds::new(crate::test_support::value_limits(), cancel);
        let cancelled = system.clock_reference_candidates(
            None,
            &crate::simulation::test_route::root(&cancelled_bounds),
        );
        assert!(
            matches!(&cancelled, Err(ClockDomainRefusal::Stopped(stop))
            if matches!(
                stop,
                ExpansionFailure::Stopped(record)
                    if record.cause == fsl_foundation::stop_record::StopCause::Deadline
            )),
            "a cancelled route keeps its cause: {cancelled:?}"
        );
        assert!(system.clock_candidates.lock().expect("cache").is_empty());

        let (selected, keys) = system
            .population_slots(&population, &bounds)
            .unwrap()
            .unwrap();
        assert_eq!(selected, &population);
        assert_eq!(keys, ["c1", "unused"]);
        let foreign = super::super::DeclarationKey {
            package: "foreign-model".to_owned(),
            node: population.node,
        };
        assert!(system
            .population_slots(&foreign, &bounds)
            .unwrap()
            .is_none());
        assert!(system
            .retained_clock_place_references(&bounds)
            .unwrap()
            .is_none());
        assert!(system.clock_candidates.lock().expect("cache").is_empty());
        let proof_budget = StorageBudget::new(StorageClass::Workspace, 0);
        assert!(matches!(
            system.prepare_clock_place_references(&bounds, &proof_budget),
            Err(ClockDomainRefusal::Stopped(ExpansionFailure::Stopped(record)))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && record.bound == Some(0)
        ));
        assert_eq!(proof_budget.live(), 0);
        let live = storage.live();
        let scoped = system
            .prepare_clock_place_references(&bounds, &storage)
            .unwrap();
        assert_eq!(scoped.as_slice(), expected.as_slice());
        assert!(storage.live() > live);
        assert!(system
            .retained_clock_place_references(&bounds)
            .unwrap()
            .is_none());
        drop(scoped);
        assert_eq!(storage.live(), live);
        let retry = crate::simulation::test_route::with_ctx(|ctx| {
            system
                .clock_reference_candidates(None, ctx)
                .expect("the live retry returns the complete original domain")
        });
        let retained = system
            .retained_clock_place_references(&bounds)
            .unwrap()
            .unwrap();
        assert!(std::sync::Arc::ptr_eq(&retry, &retained));
        assert_eq!(retry.as_ref(), &expected);
        let shared = system
            .prepare_clock_place_references(&bounds, &proof_budget)
            .unwrap();
        assert!(std::ptr::eq(shared.as_slice(), retained.as_slice()));
        assert_eq!(proof_budget.live(), 0);
    }

    #[trace("FR-1040-AC-13", "FR-106-AC-80")]
    #[test]
    fn prepared_empty_clock_domain_is_distinct_from_a_cold_read() {
        let checked = crate::test_native_clock::checked();
        let package = fsl_package_base::CheckedPackage::link(checked.graph);
        let snapshots = crate::test_native_clock::snapshots();
        let mut request =
            crate::test_native_clock_model::request(&package, &checked.packages, &snapshots);
        request.initial.clear();
        let (bounds, storage) = crate::test_support::context();
        let system = super::super::ModelSystem::new(
            request,
            &mut crate::simulation::test_route::root(&bounds),
        )
        .unwrap();
        assert!(system
            .retained_clock_place_references(&bounds)
            .unwrap()
            .is_none());
        let prepared = system
            .prepare_clock_place_references(&bounds, &storage)
            .unwrap();
        assert!(prepared.as_slice().is_empty());
        assert!(system
            .retained_clock_place_references(&bounds)
            .unwrap()
            .is_none());
    }

    #[trace("FR-1040-AC-13", "FR-106-AC-80")]
    #[test]
    fn reached_clock_encoding_limit_does_not_publish_a_smaller_proof_domain() {
        use fsl_foundation::diagnostic::EncodingRefusal;

        let checked = crate::test_native_clock::checked();
        let package = fsl_package_base::CheckedPackage::link(checked.graph);
        let snapshots = crate::test_native_clock::snapshots();
        let request =
            crate::test_native_clock_model::request(&package, &checked.packages, &snapshots);
        let (bounds, storage) = crate::test_support::context();
        let system = super::super::ModelSystem::new(
            request,
            &mut crate::simulation::test_route::root(&bounds),
        )
        .unwrap();
        let ordinary = system
            .clock_reference_candidates(None, &crate::simulation::test_route::root(&bounds))
            .unwrap();
        assert!(!ordinary.is_empty());
        assert!(std::sync::Arc::ptr_eq(
            &ordinary,
            &system
                .retained_clock_place_references(&bounds)
                .unwrap()
                .unwrap(),
        ));
        let mut identity = system.identity_limits();
        identity.input_bytes = 32;
        let system = system.with_identity_limits(identity);
        let refusal = system.prepare_clock_place_references(&bounds, &storage);
        assert!(
            matches!(
                refusal,
                Err(ClockDomainRefusal::Encoding(EncodingRefusal::Limit(_)))
            ),
            "{refusal:?}"
        );
        assert!(system
            .retained_clock_place_references(&bounds)
            .unwrap()
            .is_none());
    }

    #[trace("FR-1040-AC-13", "FR-106-AC-80")]
    #[test]
    fn ordinary_omission_cannot_be_reused_as_a_complete_clock_domain() {
        let checked = crate::test_native_clock::checked();
        let package = fsl_package_base::CheckedPackage::link(checked.graph);
        let snapshots = crate::test_native_clock::snapshots();
        let request =
            crate::test_native_clock_model::request(&package, &checked.packages, &snapshots);
        let population = request.universes[0].population.clone();
        let (bounds, storage) = crate::test_support::context();
        let context = crate::simulation::test_route::root(&bounds);
        let mut system = super::super::ModelSystem::new(
            request,
            &mut crate::simulation::test_route::root(&bounds),
        )
        .unwrap();
        assert!(!system
            .build_clock_reference_candidates(None, &bounds, &storage)
            .unwrap()
            .0
            .is_empty());
        assert!(system.universes.remove(&population).is_some());

        assert!(system
            .clock_reference_candidates(None, &context)
            .unwrap()
            .is_empty());
        assert!(system
            .retained_clock_place_references(&bounds)
            .unwrap()
            .is_none());
        assert!(matches!(
            system.prepare_clock_place_references(&bounds, &storage),
            Err(ClockDomainRefusal::MissingAuthority)
        ));
    }

    /// Repeated seed references are still charged during traversal, so a
    /// duplicate-heavy input cannot evade the candidate work bound.
    #[trace("FR-106-AC-80", "TC-3084")]
    #[test]
    fn clock_reference_seed_traversal_stops_at_its_work_bound() {
        let Value::ClockReference(seed) = crate::test_clock_reference::clock_reference_of("x")
        else {
            panic!("a clock-reference fixture");
        };
        let seed_text = seed.text().to_owned();
        let nested = crate::test_support::option(
            ValueType::ClockReference,
            Some(Value::ClockReference(seed)),
        );
        let mut references = Vec::new();
        let mut work = 0;
        collect_clock_references(&nested, &mut references, &mut work, 1)
            .expect("the first seed fits the bound");
        assert_eq!(references.len(), 1);
        assert_eq!(references[0].text(), seed_text);
        assert_eq!(
            collect_clock_references(&nested, &mut references, &mut work, 1),
            Err(ClockDomainRefusal::TooMany { limit: 1 })
        );
        assert_eq!(work, 2);
    }

    /// FR-106-AC-80 excludes clock references held only as map keys while
    /// retaining references held as map values.
    #[trace("FR-106-AC-80", "TC-3084")]
    #[test]
    fn clock_reference_seed_traversal_ignores_map_keys() {
        let Value::ClockReference(key) = crate::test_clock_reference::clock_reference_of("key")
        else {
            panic!("a clock-reference key fixture");
        };
        let Value::ClockReference(value) = crate::test_clock_reference::clock_reference_of("value")
        else {
            panic!("a clock-reference value fixture");
        };
        let key_only = crate::test_support::map(
            MapType::new(ValueType::ClockReference, ValueType::Boolean, None)
                .expect("clock references and booleans are map types"),
            vec![(Value::ClockReference(key), Value::Boolean(false))],
        )
        .expect("the map key and value match their declared types");
        let mut references = Vec::new();
        let mut work = 0;
        collect_clock_references(&key_only, &mut references, &mut work, 1)
            .expect("the clock reference map key is ignored");
        assert!(references.is_empty());

        let value_only = crate::test_support::map(
            MapType::new(ValueType::Boolean, ValueType::ClockReference, None)
                .expect("booleans and clock references are map types"),
            vec![(
                Value::Boolean(false),
                Value::ClockReference({
                    let (bounds, storage) = crate::test_support::context();
                    crate::test_support::built(value.checked_copy(&bounds, &storage))
                }),
            )],
        )
        .expect("the map value matches its declared type");
        let mut references = Vec::new();
        work = 0;
        collect_clock_references(&value_only, &mut references, &mut work, 1)
            .expect("the map value seed fits the bound");
        assert_eq!(references.len(), 1);
        assert_eq!(references[0].text(), value.text());
    }
}

#[cfg(test)]
mod walk_tests {
    use filament_exact::{ClockPlaceReference, FieldValue, Value};
    use fsl_semantics::model::clock_reference::is_clock_type;
    use ix_trace_rs::trace;

    use super::super::frames::shapes::{self, on_small_stack, Rng};
    use super::tests::collect_clock_references;
    use super::{charge_seed, ClockDomainRefusal};

    /// The recursive body [`collect_clock_references`] replaced.
    fn recursive(
        value: &Value,
        references: &mut Vec<ClockPlaceReference>,
        work: &mut u128,
        limit: u64,
    ) -> Result<(), ClockDomainRefusal> {
        match value {
            Value::ClockReference(reference) => {
                charge_seed(work, limit)?;
                references.push({
                    let (bounds, storage) = crate::test_support::context();
                    crate::test_support::built(reference.checked_copy(&bounds, &storage))
                });
            }
            Value::Reference(reference) if is_clock_type(reference.object_type()) => {
                charge_seed(work, limit)?;
                references.push(
                    crate::simulation::test_route::with_ctx(|ctx| {
                        ClockPlaceReference::new(
                            reference.universe().clone(),
                            reference.object().as_str(),
                            ctx.bounds(),
                            ctx.builder(),
                        )
                    })
                    .map_err(|_| ClockDomainRefusal::InvalidAdmittedSeed)?,
                );
            }
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    recursive(payload, references, work, limit)?;
                }
            }
            Value::Collection(collection) => {
                for element in collection.elements() {
                    recursive(element, references, work, limit)?;
                }
            }
            Value::Composite(composite) => {
                for slot in composite.slots() {
                    if let FieldValue::Present(value) = slot {
                        recursive(value, references, work, limit)?;
                    }
                }
            }
            Value::Union(union) => {
                for value in union.payload() {
                    recursive(value, references, work, limit)?;
                }
            }
            Value::Map(map) => {
                for (_, value) in map.entries() {
                    recursive(value, references, work, limit)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn leaf(rng: &mut Rng) -> Value {
        match rng.below(3) {
            0 => Value::Boolean(false),
            _ => crate::test_clock_reference::clock_reference_of(&format!("c{}", rng.below(20))),
        }
    }

    /// The seeds gathered, their order, the work charged and the refusal at
    /// the work bound equal the recursive body's on random nested values,
    /// under bounds that stop part of them.
    #[trace("FR-106-AC-80", "TC-902")]
    #[test]
    fn seed_traversal_matches_the_recursive_body() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut refused = 0;
        for _ in 0..4000 {
            let depth = 1 + rng.below(8);
            let value = shapes::value(&mut rng, depth, &mut leaf);
            let limit = u64::try_from(rng.below(12)).expect("small");
            let (mut expected, mut actual) = (Vec::new(), Vec::new());
            let (mut expected_work, mut actual_work) = (0, 0);
            let expected_result = recursive(&value, &mut expected, &mut expected_work, limit);
            assert_eq!(
                collect_clock_references(&value, &mut actual, &mut actual_work, limit),
                expected_result
            );
            assert_eq!(actual, expected);
            assert_eq!(actual_work, expected_work);
            refused += usize::from(expected_result.is_err());
        }
        assert!(refused > 100, "the bounds stop some walks: {refused}");
    }

    /// A seed under 100,000 options, and one under 100,000 sequences, is
    /// gathered and charged once on a 512 KiB stack.
    #[trace("FR-106-AC-80", "TC-902")]
    #[test]
    fn seed_traversal_takes_a_100000_deep_value_on_a_small_stack() {
        on_small_stack(|| {
            let seed = crate::test_clock_reference::clock_reference_of("deep");
            for value in [
                shapes::option_chain(100_000, crate::test_support::copy(&seed)),
                shapes::sequence_chain(100_000, crate::test_support::copy(&seed)),
            ] {
                let mut references = Vec::new();
                let mut work = 0;
                collect_clock_references(&value, &mut references, &mut work, 1)
                    .expect("one seed fits the bound");
                assert_eq!(work, 1);
                assert_eq!(references.len(), 1);
            }
        });
    }
}
