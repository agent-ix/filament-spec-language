// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106 "Clock-reference domains": the finite candidate set of a
//! `Reference<Clock>` value, read from declared clock places, the exact
//! admitted owner populations and the selector range, never from a map key,
//! an allocation ordinal or a state-node id.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_exact::{ClockPlaceReference, NodeKey, ObjectReference, Value, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::clock_reference::identity::{
    Decimal, PathEntry, PlaceIdentity, PopulationProjectionError, SlotIndex,
};
use fsl_semantics::model::clock_reference::{encode_identity, encode_identity_text_with};

use super::domain::{clock_reference_as_object, clock_reference_paths, Domain};
use super::walk::{NativeOriginBudget, Walk};
use super::ModelSystem;
use crate::simulation::expansion::ExpansionStop;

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
    Diagnostic(ExpansionStop),
}

enum ClockChoiceFunding<'call, 'constructor> {
    Ordinary(&'call mut dyn filament_exact::Reservation),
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

impl From<ExpansionStop> for ClockChoiceFailure {
    fn from(error: ExpansionStop) -> Self {
        Self::Diagnostic(error)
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
    /// The original native constructor failed after semantic admission.
    NativeConstruction(filament_exact::ClockPlaceReferenceError),
}

type Candidates = Result<Vec<ClockPlaceReference>, ClockDomainRefusal>;

impl ModelSystem<'_> {
    /// The same native clock producer, retaining the population at the point
    /// each choice is generated or read from its admitted typed seed.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn clock_reference_choices_for(
        &self,
        value_type: &ValueType,
        selectors: Option<&ClockSelectorMaxima>,
        walk: &Walk<'_, '_>,
    ) -> Result<Option<ClockReferenceChoices>, ExpansionStop> {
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
    ) -> Result<Option<ClockReferenceChoices>, ExpansionStop> {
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
    ) -> Result<Option<Vec<ClockPlaceReference>>, ExpansionStop> {
        self.diagnostic_budget
            .as_ref()
            .ok_or_else(|| super::walk::stop(super::BROKEN))?;
        let paths = super::walk::prepare_native_values(self, construct, &mut |admission| {
            let paths =
                super::domain::clock_reference_paths_with(value_type, self.types, admission);
            paths.ok_or_else(|| {
                admission.stopped.take().unwrap_or_else(|| {
                    crate::simulation::model::ModelKeyExpansionError::Expansion(super::walk::stop(
                        super::BROKEN,
                    ))
                })
            })
        })?;
        if paths.is_empty() {
            return Ok(Some(Vec::new()));
        }
        match self.build_clock_reference_choices(
            selectors,
            ClockChoiceFunding::Diagnostic {
                construct,
                identity,
            },
            populations,
        ) {
            Ok(values) => Ok(Some(values)),
            Err(ClockChoiceFailure::Diagnostic(stop)) => Err(stop),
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
                ))
            }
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
    /// table.
    pub fn clock_reference_identities(
        &self,
    ) -> Result<Arc<Vec<ObjectReference>>, ClockDomainRefusal> {
        Ok(Arc::new(
            self.clock_reference_candidates(None)?
                .iter()
                .map(clock_reference_as_object)
                .collect::<Option<Vec<_>>>()
                .ok_or(ClockDomainRefusal::InvalidAdmittedSeed)?,
        ))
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
    ) -> Result<Arc<Vec<ObjectReference>>, ClockDomainRefusal> {
        Ok(Arc::new(
            self.clock_reference_candidates(Some(&maxima.clone().into()))?
                .iter()
                .map(clock_reference_as_object)
                .collect::<Option<Vec<_>>>()
                .ok_or(ClockDomainRefusal::InvalidAdmittedSeed)?,
        ))
    }

    /// The candidates under the exploration-derived `selectors` when the caller
    /// has them, else the declared maxima. Cached per distinct selector set, so
    /// two timed subjects with different bounds never share one.
    #[implements("FR-1040-AC-13")]
    pub(super) fn clock_reference_candidates(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
    ) -> Result<Arc<Vec<ClockPlaceReference>>, ClockDomainRefusal> {
        self.clock_reference_candidates_using(
            selectors,
            &mut fsl_foundation::native_allocation::NoQuotaReservation,
        )
    }

    #[implements("FR-1040-AC-13", "FR-230-AC-78")]
    fn clock_reference_candidates_using(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        allocation: &mut dyn filament_exact::Reservation,
    ) -> Result<Arc<Vec<ClockPlaceReference>>, ClockDomainRefusal> {
        // The live layout changes at each transition. Do not retain a
        // separate model-lifetime cache entry per reached state.
        if selectors.is_some_and(|s| !s.sparse.is_empty()) {
            return self
                .build_clock_reference_candidates(selectors, allocation)
                .map(Arc::new);
        }
        let mut cache = self
            .clock_candidates
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(cached) = cache.get(&selectors.cloned()) {
            return cached.clone();
        }
        let result = self
            .build_clock_reference_candidates(selectors, allocation)
            .map(Arc::new);
        if !matches!(&result, Err(ClockDomainRefusal::NativeConstruction(_))) {
            cache.insert(selectors.cloned(), result.clone());
        }
        result
    }

    /// The typed clock-place candidates when `value_type` contains one;
    /// `None` when those candidates cannot be enumerated.
    #[implements("FR-1040-AC-13")]
    pub(super) fn clock_references_for(
        &self,
        value_type: &ValueType,
        selectors: Option<&ClockSelectorMaxima>,
    ) -> Result<Option<Arc<Vec<ClockPlaceReference>>>, ExpansionStop> {
        if clock_reference_paths(value_type, self.types).is_empty() {
            return Ok(Some(Arc::new(Vec::new())));
        }
        match self.clock_reference_candidates(selectors) {
            Ok(candidates) => Ok(Some(candidates)),
            Err(ClockDomainRefusal::NativeConstruction(
                filament_exact::ClockPlaceReferenceError::Reservation(
                    filament_exact::ClockPlaceReferenceReserveError::Allocation { requested },
                ),
            )) => Err(ExpansionStop::allocation(requested)),
            Err(ClockDomainRefusal::NativeConstruction(_)) => Err(super::walk::stop(super::BROKEN)),
            Err(
                ClockDomainRefusal::UnboundedSlot { .. }
                | ClockDomainRefusal::UnparseableMaximum { .. }
                | ClockDomainRefusal::TooMany { .. }
                | ClockDomainRefusal::MissingAuthority
                | ClockDomainRefusal::InvalidAdmittedSeed,
            ) => Ok(None),
        }
    }

    /// Whether `value_type` holds no Clock reference, or this universe's Clock
    /// reference candidates can be enumerated for it.
    pub(super) fn clock_candidates_exist(
        &self,
        value_type: &ValueType,
    ) -> Result<bool, ExpansionStop> {
        self.clock_references_for(value_type, None)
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
    ) -> Result<Option<Domain>, ExpansionStop> {
        let Some(clocks) = self.clock_references_for(value_type, None)? else {
            return Ok(None);
        };
        Ok(Domain::of_with_clock_references(
            value_type,
            objects,
            &clocks,
            self.types,
            &self.record_orders,
        ))
    }

    pub(super) fn map_size_with_clocks(
        &self,
        value_type: &ValueType,
        objects: &[ObjectReference],
    ) -> Result<Option<u128>, ExpansionStop> {
        let Some(clocks) = self.clock_references_for(value_type, None)? else {
            return Ok(None);
        };
        Ok(Domain::map_size_with_clock_references(
            value_type,
            objects,
            &clocks,
            self.types,
            &self.record_orders,
        ))
    }

    #[implements("FR-1040-AC-13")]
    fn build_clock_reference_candidates(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        allocation: &mut dyn filament_exact::Reservation,
    ) -> Candidates {
        match self.build_clock_reference_choices(
            selectors,
            ClockChoiceFunding::Ordinary(allocation),
            None,
        ) {
            Ok(values) => Ok(values),
            Err(ClockChoiceFailure::Native(error)) => Err(error),
            Err(ClockChoiceFailure::Diagnostic(_)) => {
                unreachable!("ordinary clock production has no diagnostic visitor")
            }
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
        construct: Option<&super::walk::DiagnosticValueConstructor<'_>>,
    ) -> Result<SelectorChoices<'a>, ClockChoiceFailure> {
        let ranges = match construct {
            Some(construct) => {
                super::walk::prepare_native_values(self, construct, &mut |admission| {
                    construction::ranges(
                        path,
                        node,
                        selectors,
                        &mut construction::Funded(admission),
                    )
                })??
            }
            None => selector_ranges(path, node, selectors)?,
        };
        let sparse = match selectors.filter(|s| !s.sparse.is_empty()) {
            None => None,
            Some(s) => match construct {
                Some(construct) => {
                    super::walk::prepare_native_values(self, construct, &mut |admission| {
                        construction::sparse(
                            &s.sparse,
                            node,
                            key,
                            population,
                            &mut construction::Funded(admission),
                        )
                    })?
                }
                None => construction::sparse(
                    &s.sparse,
                    node,
                    key,
                    population,
                    &mut construction::Plain(
                        &mut fsl_foundation::native_allocation::NoQuotaReservation,
                    ),
                )?,
            },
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

    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-230-AC-78")]
    fn build_clock_reference_choices(
        &self,
        selectors: Option<&ClockSelectorMaxima>,
        funding: ClockChoiceFunding<'_, '_>,
        mut origins: Option<&mut Vec<NodeKey>>,
    ) -> Result<Vec<ClockPlaceReference>, ClockChoiceFailure> {
        let (construct, identity_limits, mut allocation) = match funding {
            ClockChoiceFunding::Ordinary(allocation) => {
                (None, IdentityLimits::default(), Some(allocation))
            }
            ClockChoiceFunding::Diagnostic {
                construct,
                identity,
            } => (Some(construct), identity, None),
        };
        let Some(table) = self.input.clock_declarations else {
            return Err(ClockDomainRefusal::MissingAuthority.into());
        };
        let limit = self.limits.max_candidates;
        let mut found = Vec::new();
        let mut seen = BTreeSet::new();
        let mut diagnostic_seen = Vec::new();
        let mut charged: u128 = 0;
        let limits = filament_canonical::Limits::new(identity_limits.input_bytes);
        let source = table.source_declarations();
        for population in &self.populations {
            let keys = match construct {
                Some(construct) => {
                    super::walk::prepare_native_values(self, construct, &mut |admission| {
                        construction::universe_keys(
                            &self.universes,
                            &population.key,
                            &mut construction::Funded(admission),
                        )
                    })?
                }
                None => self.universes.get(&population.key),
            };
            let Some(keys) = keys else {
                continue;
            };
            let scope = match construct {
                Some(construct) => {
                    let node = super::walk::population_choice(self, &population.key)?;
                    let scope = super::walk::prepare_native_values(
                        self,
                        construct,
                        &mut |admission| {
                            source.population_scope_with(&population.key, Some(&node), admission.budget).map_err(|error| match error {
                            fsl_semantics::model::object_environment::ReferenceOriginProjectionError::Denied => super::ModelKeyError::Denied.into(),
                            fsl_semantics::model::object_environment::ReferenceOriginProjectionError::Allocation { requested } => super::ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested }).into(),
                            fsl_semantics::model::object_environment::ReferenceOriginProjectionError::SizeOverflow => super::ModelKeyError::SizeOverflow.into(),
                            fsl_semantics::model::object_environment::ReferenceOriginProjectionError::Unavailable { .. } | fsl_semantics::model::object_environment::ReferenceOriginProjectionError::InvalidPrefix { .. } => super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN)),
                        })
                        },
                    )?;
                    // The inner original source-key fault remains separate
                    // from any failed admission above, as on the native path.
                    scope.ok()
                }
                None => {
                    let node = fsl_semantics::model::key::population_node_key(&population.key).ok();
                    source.population_scope(&population.key, node.as_ref()).ok()
                }
            };
            let Some(scope) = scope else {
                continue;
            };
            for key in keys {
                let object = match construct {
                    Some(construct) => {
                        super::walk::prepare_native_values(self, construct, &mut |admission| {
                            construction::initial_object(
                                &self.initial_base,
                                &population.key,
                                key,
                                &mut construction::Funded(admission),
                            )
                        })?
                    }
                    None => self.initial_base.iter().find_map(|state| {
                        state
                            .state()
                            .populations
                            .get(&population.key)?
                            .get(key.as_str())
                    }),
                };
                let Some(object) = object else {
                    continue;
                };
                let owner = match construct {
                    Some(construct) => {
                        let value = super::walk::construct_native_value(
                            self,
                            construct,
                            &mut |admission| {
                                Ok(admission
                                    .object_reference(&self.model, &object.type_identity, key)
                                    .map(Value::Reference))
                            },
                        )?;
                        match value {
                            Some(Value::Reference(owner)) => owner,
                            None => continue,
                            Some(_) => {
                                return Err(ClockChoiceFailure::Diagnostic(super::walk::stop(
                                    super::BROKEN,
                                )))
                            }
                        }
                    }
                    None => match self.model.object_reference(&object.type_identity, key) {
                        Ok(owner) => owner,
                        Err(_) => continue,
                    },
                };
                for (node, place) in table.run_places() {
                    let conforms = match construct {
                        Some(construct) => {
                            super::walk::prepare_native_values(self, construct, &mut |admission| {
                                let conforms = admission.conforms(
                                    self.types,
                                    owner.object_type(),
                                    &place.owner,
                                );
                                admission.required(conforms)
                            })?
                        }
                        None => self
                            .types
                            .conforms(owner.object_type().clone(), place.owner.clone()),
                    };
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
                        construct,
                    )?;
                    charged = charged.saturating_add(count);
                    if charged > u128::from(limit) {
                        if construct.is_some() {
                            if let Some(accounting) = &self.diagnostic_budget {
                                let mut stopped =
                                    accounting.stopped.lock().expect("diagnostic stop lock");
                                if stopped.is_none() {
                                    *stopped = Some(fsl_foundation::budget::BudgetStop::Limit(
                                        fsl_foundation::diagnostic::LimitExceeded::new(
                                            fsl_foundation::setting::Setting::ExpansionMaxCandidates,
                                            limit,
                                            charged,
                                        ),
                                    ).into());
                                }
                            }
                            return Err(ClockChoiceFailure::Diagnostic(super::walk::exhausted(
                                crate::simulation::expansion::ExpansionLimit::MaxCandidates,
                            )));
                        }
                        return Err(ClockDomainRefusal::TooMany { limit }.into());
                    }
                    let tuples = match construct {
                        Some(construct) => {
                            super::walk::prepare_native_values(self, construct, &mut |admission| {
                                construction::product(
                                    &ranges,
                                    sparse,
                                    &mut construction::Funded(admission),
                                )
                            })?
                        }
                        None => product(&ranges, sparse)?,
                    };
                    for indices in tuples {
                        let identity = match construct {
                            Some(construct) => {
                                let mut indices = Some(indices);
                                super::walk::prepare_native_values(
                                    self,
                                    construct,
                                    &mut |admission| {
                                        let population = admission.clock_scope_copy(&scope);
                                        let population = admission.required(population)?;
                                        let owner = admission.text(key);
                                        let owner = admission.required(owner)?;
                                        let template =
                                            admission.clock_template_copy(place.template.as_ref());
                                        let template = admission.required(template)?;
                                        Ok(PlaceIdentity {
                                            population,
                                            owner,
                                            template,
                                            indices: indices.take().ok_or_else(|| {
                                                super::ModelKeyExpansionError::Expansion(
                                                    super::walk::stop(super::BROKEN),
                                                )
                                            })?,
                                        })
                                    },
                                )?
                            }
                            None => PlaceIdentity {
                                population: scope.clone(),
                                owner: key.clone(),
                                template: place.template.as_ref().clone(),
                                indices,
                            },
                        };
                        let reference = match construct {
                            Some(construct) => {
                                let mut invalid_identity = false;
                                let value = super::walk::construct_native_value(
                                    self,
                                    construct,
                                    &mut |admission| {
                                        use fsl_semantics::model::clock_reference::identity::IdentityError;
                                        let text = match encode_identity_text_with(
                                        &owner,
                                        &identity,
                                        limits,
                                        admission.budget,
                                    ) {
                                        Ok(text) => text,
                                        Err(IdentityError::Preparation(never)) => match never {},
                                        Err(IdentityError::Malformed) => {
                                            invalid_identity = true;
                                            return Ok(None);
                                        }
                                        Err(IdentityError::Canonical(
                                            filament_canonical::Error::ReservationDenied { .. }
                                            | filament_canonical::Error::AdmissionDenied {
                                                request:
                                                    filament_canonical::ReservationRequest::Capacity { .. }
                                                    | filament_canonical::ReservationRequest::Work { .. }
                                                    | filament_canonical::ReservationRequest::Initialized { .. },
                                            },
                                        )) => return Err(super::ModelKeyError::Denied.into()),
                                        Err(IdentityError::Canonical(error @ (
                                            filament_canonical::Error::Limit(_)
                                            | filament_canonical::Error::Allocation { .. }
                                        ))) => {
                                            return Err(super::ModelKeyError::Encoding(
                                                fsl_foundation::diagnostic::EncodingRefusal::of(
                                                    &error,
                                                    identity_limits,
                                                ),
                                            ).into());
                                        }
                                        Err(original) => {
                                            return Err(admission.budget.preserve_clock_identity_failure(original));
                                        }
                                    };
                                        let copied =
                                            admission.node_copy_room(owner.universe().root_type());
                                        admission.required(copied)?;
                                        let result = ClockPlaceReference::new_with_funding(
                                            owner.universe().clone(),
                                            &text,
                                            &mut |request| {
                                                use filament_exact::ValueFundingRequest;
                                                let initialized = match request {
                                                    ValueFundingRequest::Work { units } => {
                                                        let worked = admission.work(units);
                                                        return admission.required(worked);
                                                    }
                                                    ValueFundingRequest::Reserve { bytes } => {
                                                        return admission
                                                            .budget
                                                            .permit_allocation(bytes)
                                                            .map_err(|_| {
                                                                super::ModelKeyError::Denied.into()
                                                            });
                                                    }
                                                    ValueFundingRequest::InitializePayload {
                                                        retention,
                                                        initialized_bytes,
                                                    } => match retention {
                                                        filament_exact::ValueRetention::Temporary => {
                                                            let worked = admission.work(
                                                                u64::try_from(initialized_bytes)
                                                                    .map_err(|_| super::ModelKeyError::SizeOverflow)?,
                                                            );
                                                            admission.required(worked)?;
                                                            return Ok(());
                                                        }
                                                        filament_exact::ValueRetention::Kept => initialized_bytes,
                                                    },
                                                    ValueFundingRequest::InitializeInteger {
                                                        previous_limbs32,
                                                        initialized_limbs32,
                                                    } => previous_limbs32
                                                        .checked_add(initialized_limbs32)
                                                        .and_then(|total| {
                                                            total.div_ceil(2).checked_sub(
                                                                previous_limbs32.div_ceil(2),
                                                            )
                                                        })
                                                        .and_then(|delta| delta.checked_mul(8))
                                                        .ok_or(
                                                            super::ModelKeyError::SizeOverflow,
                                                        )?,
                                                };
                                                let stored = admission.storage(initialized);
                                                admission.required(stored)
                                            },
                                        );
                                        match result {
                                            Ok(Ok(reference)) => {
                                                Ok(Some(Value::ClockReference(reference)))
                                            }
                                            Ok(Err(_original_construction_refusal)) => {
                                                invalid_identity = true;
                                                Ok(None)
                                            }
                                            Err(filament_exact::IdentityCopyError::Policy(
                                                original,
                                            )) => Err(original),
                                            Err(
                                                filament_exact::IdentityCopyError::Allocation {
                                                    requested,
                                                },
                                            ) => Err(super::ModelKeyError::Encoding(
                                                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                                    requested,
                                                },
                                            )
                                            .into()),
                                            Err(filament_exact::IdentityCopyError::Capacity {
                                                requested,
                                            }) => {
                                                Err(admission.budget.preserve_clock_copy_failure(
                                                    filament_exact::IdentityCopyError::Capacity {
                                                        requested,
                                                    },
                                                ))
                                            }
                                        }
                                    },
                                )?;
                                if invalid_identity {
                                    return Err(ClockDomainRefusal::InvalidAdmittedSeed.into());
                                }
                                match value {
                                    Some(Value::ClockReference(reference)) => reference,
                                    None => continue,
                                    Some(_) => {
                                        return Err(ClockChoiceFailure::Diagnostic(
                                            super::walk::stop(super::BROKEN),
                                        ))
                                    }
                                }
                            }
                            None => {
                                let Ok(reference) = encode_identity(&owner, &identity, limits)
                                else {
                                    continue;
                                };
                                let reference = match ClockPlaceReference::new(
                                    owner.universe().clone(),
                                    reference.object().as_str(),
                                    allocation.as_deref_mut().ok_or_else(|| {
                                        ClockChoiceFailure::Diagnostic(super::walk::stop(
                                            super::BROKEN,
                                        ))
                                    })?,
                                ) {
                                    Ok(reference) => reference,
                                    Err(
                                        filament_exact::ClockPlaceReferenceError::Construction(_),
                                    ) => continue,
                                    Err(original) => {
                                        return Err(ClockDomainRefusal::NativeConstruction(
                                            original,
                                        )
                                        .into())
                                    }
                                };
                                reference
                            }
                        };
                        let inserted = match construct {
                            Some(construct) => super::walk::prepare_native_values(
                                self,
                                construct,
                                &mut |admission| {
                                    construction::insert(
                                        &mut diagnostic_seen,
                                        &reference,
                                        &mut construction::Funded(admission),
                                    )
                                },
                            )?,
                            None => seen.insert(reference.clone()),
                        };
                        if inserted {
                            if let Some(origins) = &mut origins {
                                super::walk::fund_reference_origins(
                                    self,
                                    std::mem::size_of::<NodeKey>(),
                                    1,
                                )
                                .map_err(Walk::origin_failure)?;
                                let population =
                                    super::walk::population_choice(self, &population.key)?;
                                origins
                                    .try_reserve_exact(1)
                                    .map_err(|_| super::walk::stop(super::EXHAUSTED))?;
                                origins.push(population);
                            }
                            if let Some(construct) = construct {
                                super::walk::prepare_native_values(
                                    self,
                                    construct,
                                    &mut |admission| {
                                        let result = admission.room(&mut found, 1);
                                        result.ok_or_else(|| {
                                        admission.stopped.take().unwrap_or_else(|| {
                                            crate::simulation::model::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                                        })
                                    })
                                    },
                                )?;
                            }
                            found.push(reference);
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
                    match construct {
                        Some(construct) => super::walk::prepare_native_values(
                            self,
                            construct,
                            &mut |admission| {
                                construction::collect(
                                    value,
                                    &mut admitted,
                                    &mut charged,
                                    limit,
                                    &mut construction::Funded(admission),
                                )
                            },
                        )??,
                        None => collect_clock_references_using(
                            value,
                            &mut admitted,
                            &mut charged,
                            limit,
                            allocation.as_deref_mut().ok_or_else(|| {
                                ClockChoiceFailure::Diagnostic(super::walk::stop(super::BROKEN))
                            })?,
                        )?,
                    }
                }
            }
        }
        match construct {
            Some(construct) => {
                super::walk::prepare_native_values(self, construct, &mut |admission| {
                    construction::sort(&mut admitted, &mut construction::Funded(admission))
                })?
            }
            None => admitted.sort(),
        }
        for reference in admitted {
            let inserted = match construct {
                Some(construct) => {
                    super::walk::prepare_native_values(self, construct, &mut |admission| {
                        construction::insert(
                            &mut diagnostic_seen,
                            &reference,
                            &mut construction::Funded(admission),
                        )
                    })?
                }
                None => seen.insert(reference.clone()),
            };
            if inserted {
                if let Some(origins) = &mut origins {
                    super::walk::fund_reference_origins(self, std::mem::size_of::<NodeKey>(), 1)
                        .map_err(Walk::origin_failure)?;
                    let population_scope = PlaceIdentity::population_with(
                        reference.text(),
                        &mut NativeOriginBudget(self),
                    )
                    .map_err(|error| match error {
                        PopulationProjectionError::Denied
                        | PopulationProjectionError::Allocation { .. }
                        | PopulationProjectionError::SizeOverflow => {
                            ClockChoiceFailure::Diagnostic(super::walk::stop(super::EXHAUSTED))
                        }
                        PopulationProjectionError::Identity(_) => {
                            ClockChoiceFailure::Native(ClockDomainRefusal::InvalidAdmittedSeed)
                        }
                    })?;
                    let population = match population_scope {
                        fsl_semantics::model::clock_reference::identity::DeclarationScope::Model { identity, declaration } => {
                            let declared = filament_checked::key::DeclarationKey { package: identity, node: declaration };
                            let mut found = None;
                            for population in &self.populations {
                                super::walk::fund_reference_origins(self, 0, 1).map_err(Walk::origin_failure)?;
                                if fsl_semantics::model::key::declaration_equal_with_work(&population.key, &declared, &mut |units| super::walk::fund_reference_origins(self, 0, units)).map_err(Walk::origin_failure)? {
                                    found = Some(&population.key);
                                    break;
                                }
                            }
                            super::walk::population_choice(self, found.ok_or(ClockDomainRefusal::InvalidAdmittedSeed)?)?
                        }
                        scope @ fsl_semantics::model::clock_reference::identity::DeclarationScope::Source { .. } => {
                            let population = source.node_for_scope_with_work(&scope, &mut |units| super::walk::fund_reference_origins(self, 0, units)).map_err(Walk::origin_failure)?.ok_or(ClockDomainRefusal::InvalidAdmittedSeed)?;
                            super::walk::copied_population_choice(self, population)?
                        }
                    };
                    origins
                        .try_reserve_exact(1)
                        .map_err(|_| super::walk::stop(super::EXHAUSTED))?;
                    origins.push(population);
                }
                if let Some(construct) = construct {
                    super::walk::prepare_native_values(self, construct, &mut |admission| {
                        let result = admission.room(&mut found, 1);
                        result.ok_or_else(|| {
                            admission.stopped.take().unwrap_or_else(|| {
                                crate::simulation::model::ModelKeyExpansionError::Expansion(
                                    super::walk::stop(super::BROKEN),
                                )
                            })
                        })
                    })?;
                }
                found.push(reference);
            }
        }
        Ok(found)
    }
}

/// Gather clock references from every admitted value container. Snapshot
/// seeds are candidates even when they lie outside an exploration selector
/// maximum; converting them back to the model identity form preserves their
/// universe and canonical place id.
///
/// The values are visited in pre-order from an explicit heap stack, so a
/// value of any nesting depth uses a fixed native stack.
#[cfg(test)]
fn collect_clock_references(
    value: &Value,
    references: &mut Vec<ClockPlaceReference>,
    work: &mut u128,
    limit: u64,
) -> Result<(), ClockDomainRefusal> {
    collect_clock_references_using(
        value,
        references,
        work,
        limit,
        &mut fsl_foundation::native_allocation::NoQuotaReservation,
    )
}

#[implements("FR-1040-AC-13", "FR-226-AC-13")]
fn collect_clock_references_using(
    value: &Value,
    references: &mut Vec<ClockPlaceReference>,
    work: &mut u128,
    limit: u64,
    allocation: &mut dyn filament_exact::Reservation,
) -> Result<(), ClockDomainRefusal> {
    construction::collect(
        value,
        references,
        work,
        limit,
        &mut construction::Plain(allocation),
    )?
}

fn charge_seed(work: &mut u128, limit: u64) -> Result<(), ClockDomainRefusal> {
    *work = work.saturating_add(1);
    if *work > u128::from(limit) {
        return Err(ClockDomainRefusal::TooMany { limit });
    }
    Ok(())
}

/// The selector range of each collection entry on `path`, in path order.
fn selector_ranges(
    path: &[PathEntry],
    node: &NodeKey,
    selectors: Option<&ClockSelectorMaxima>,
) -> Result<Vec<(Decimal, u64)>, ClockDomainRefusal> {
    construction::ranges(
        path,
        node,
        selectors,
        &mut construction::Plain(&mut fsl_foundation::native_allocation::NoQuotaReservation),
    )?
}

/// Every selector tuple below the given maxima, the first slot most
/// significant, ascending.
#[implements("FR-230-AC-78")]
fn product(
    ranges: &[(Decimal, u64)],
    sparse: Option<&[Vec<u64>]>,
) -> Result<Vec<Vec<SlotIndex>>, ClockDomainRefusal> {
    construction::product(
        ranges,
        sparse,
        &mut construction::Plain(&mut fsl_foundation::native_allocation::NoQuotaReservation),
    )
}
#[cfg(test)]
mod tests {
    use filament_exact::{from_admitted_map, MapType, OptionValue, Value, ValueType};
    use ix_trace_rs::trace;

    use super::{collect_clock_references, ClockDomainRefusal};

    /// A permitted reservation still forwards the SDK's real allocation
    /// failure; no partial candidate domain is published or cached.
    #[trace("FR-1040-AC-13")]
    #[test]
    fn ordinary_clock_domain_preserves_real_allocation_and_retry() {
        let checked = crate::test_native_clock::checked();
        let package = fsl_package_base::CheckedPackage::link(checked.graph);
        let snapshots = crate::test_native_clock::snapshots();
        let system = super::super::ModelSystem::new(crate::test_native_clock_model::request(
            &package,
            &checked.packages,
            &snapshots,
        ))
        .expect("the original complete snapshot admits");
        let expected = system
            .build_clock_reference_candidates(
                None,
                &mut fsl_foundation::native_allocation::NoQuotaReservation,
            )
            .expect("the native Clock domain is available");
        assert!(
            !expected.is_empty(),
            "actual declared Clock places are produced"
        );
        assert!(system.clock_candidates.lock().expect("cache").is_empty());

        let failed = system.clock_reference_candidates_using(
            None,
            &mut crate::test_native_clock::FailNativeAllocation,
        );
        let requested =
            fsv_failing_allocator::disarm().expect("the original SDK allocator actually failed");
        assert!(matches!(failed,
            Err(ClockDomainRefusal::NativeConstruction(
                filament_exact::ClockPlaceReferenceError::Reservation(
                    filament_exact::ClockPlaceReferenceReserveError::Allocation { requested: actual }
                )
            )) if actual == requested
        ));
        assert!(system.clock_candidates.lock().expect("cache").is_empty());
        let retry = system
            .clock_reference_candidates(None)
            .expect("disarmed retry returns the complete original domain");
        assert_eq!(retry.as_ref(), &expected);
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
        let nested = OptionValue::from_admitted(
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
        let key_only = from_admitted_map(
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

        let value_only = from_admitted_map(
            MapType::new(ValueType::Boolean, ValueType::ClockReference, None)
                .expect("booleans and clock references are map types"),
            vec![(Value::Boolean(false), Value::ClockReference(value.clone()))],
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
    use super::{charge_seed, collect_clock_references, ClockDomainRefusal};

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
                references.push(reference.clone());
            }
            Value::Reference(reference) if is_clock_type(reference.object_type()) => {
                charge_seed(work, limit)?;
                references.push(
                    ClockPlaceReference::new(
                        reference.universe().clone(),
                        reference.object().as_str(),
                        &mut fsl_foundation::native_allocation::NoQuotaReservation,
                    )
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
        for _ in 0..2000 {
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
                shapes::option_chain(100_000, seed.clone()),
                shapes::sequence_chain(100_000, seed.clone()),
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
