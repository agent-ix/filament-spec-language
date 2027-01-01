// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite-domain loans from the admitted model, along with the checked
//! ranker used by the lowered action path.

use filament_exact::StorageLease;
use fsl_semantics::model::state::StatePopulation;

use super::domain::Domain;
use super::{
    BoundActionRef, DeclarationKey, EffectiveId, EvalContext, ExpansionFailure,
    ModelKeyExpansionError, ModelSystem, ObjectReference, OperationEffect, PackedLayout,
    StateField, Stop, Value, ValueType,
};

/// One immutable model's declared universes, effective fields and bound actions.
#[derive(Clone, Copy)]
pub struct FiniteDomainsRef<'model> {
    system: &'model ModelSystem<'model>,
}

/// One original population and its finite key universe when supplied.
#[derive(Clone, Copy)]
pub struct FinitePopulationRef<'model> {
    system: &'model ModelSystem<'model>,
    population: &'model StatePopulation,
}

/// One effective object type, preserving the original field and action order.
#[derive(Clone, Copy)]
pub struct FiniteTypeRef<'model> {
    system: &'model ModelSystem<'model>,
    key: &'model DeclarationKey,
    effective: &'model EffectiveId,
}

/// One effective action together with its original parameter and frame owners.
#[derive(Clone, Copy)]
pub struct FiniteActionRef<'model> {
    system: &'model ModelSystem<'model>,
    action: BoundActionRef<'model>,
}

/// The declared frame and candidate value domains for one effective action.
/// Membership, presence, reference scope, and conditional choice cardinality
/// require the parent row and are decided by the C3 relation.
#[derive(Clone, Copy)]
pub struct FiniteChoiceDomainsRef<'model> {
    action: FiniteActionRef<'model>,
}

/// A value-domain request issued by the model for a field, argument or result.
#[derive(Clone, Copy)]
pub struct FiniteDomainRef<'model> {
    system: &'model ModelSystem<'model>,
    source: DomainSource<'model>,
}

#[derive(Clone, Copy)]
enum DomainSource<'model> {
    Field(&'model DeclarationKey, &'model StateField),
    Value(&'model ValueType),
}

/// Why an exact finite rank space could not be loaned.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteDomainUnavailable {
    /// The population, type or value descriptor came from another model.
    ForeignOwner,
    /// This population has no admitted finite universe.
    UnboundedPopulation,
    /// The packed owner has no complete pool of potential object references.
    ReceiverUniverse,
    /// The checked ranker has no finite domain for this type or field.
    NoCheckedDomain,
    /// The checked ranker's count reached its saturation ceiling.
    RankCeiling,
}

/// The result of resolving a value descriptor against the model's rank space.
pub enum FiniteValueDomain {
    /// An exact domain of possible values in the model's universe.
    Ranked(FiniteValueRanks),
    /// An explicit gap, distinct from a ranked domain with zero values.
    Unavailable(FiniteDomainUnavailable),
}

/// Exact ranks in the checked domain's existing order. Reference-bearing
/// ranks use potential objects across all rows. C3 determines actual scope.
pub struct FiniteValueRanks {
    domain: Domain,
    len: u128,
}

/// The model's checked reference pool in C3 order, prepared once for use
/// by any of its field, argument or result domains.
pub struct FiniteDomainRanks<'model> {
    system: &'model ModelSystem<'model>,
    pool: Option<ReceiverPool>,
}

struct ReceiverPool {
    layout: triomphe::Arc<PackedLayout>,
    references: Vec<ObjectReference>,
    _lease: StorageLease,
}

impl ModelSystem<'_> {
    /// Lend the admitted model's field, receiver and action domain declarations.
    ///
    /// # Errors
    /// Returns the original evaluation stop if the route has stopped.
    pub fn finite_domains<'model>(
        &'model self,
        eval: &EvalContext<'_>,
    ) -> Result<FiniteDomainsRef<'model>, Stop> {
        eval.bounds().poll()?;
        Ok(FiniteDomainsRef { system: self })
    }
}

impl<'model> FiniteDomainsRef<'model> {
    /// Populations in admitted order, including those without a finite universe.
    pub fn populations(self) -> impl ExactSizeIterator<Item = FinitePopulationRef<'model>> {
        self.system
            .populations
            .iter()
            .map(move |population| FinitePopulationRef {
                system: self.system,
                population,
            })
    }

    /// Effective types with bound action tables, including empty tables.
    pub fn types(self) -> impl Iterator<Item = FiniteTypeRef<'model>> {
        self.system
            .applications
            .keys()
            .filter_map(move |effective| self.object_type(effective))
    }

    /// Resolve an effective type in the admitting model.
    pub fn object_type(self, effective: &EffectiveId) -> Option<FiniteTypeRef<'model>> {
        let (effective, _) = self.system.applications.get_key_value(effective)?;
        let key = self.system.model.type_key(effective.clone())?;
        Some(FiniteTypeRef {
            system: self.system,
            key,
            effective,
        })
    }

    /// Prepare possible receivers from the existing C1 owner. A model
    /// without a complete C1 reference pool can still expose scalar ranks.
    ///
    /// # Errors
    /// Preserves the original bound and allocation errors from preparation.
    pub fn prepare_ranks(
        self,
        eval: &EvalContext<'_>,
    ) -> Result<FiniteDomainRanks<'model>, ExpansionFailure> {
        eval.bounds().poll()?;
        let pool = self
            .system
            .native_packed_layout(eval)?
            .map(|layout| ReceiverPool::new(self.system, layout, eval))
            .transpose()?
            .flatten();
        Ok(FiniteDomainRanks {
            system: self.system,
            pool,
        })
    }
}

impl<'model> FinitePopulationRef<'model> {
    /// Original checked population and its declared type identities.
    pub const fn declaration(self) -> &'model StatePopulation {
        self.population
    }

    /// Names of potential members as admitted, including an explicit empty universe.
    ///
    /// # Errors
    /// Returns a typed gap for a population without a universe.
    pub fn keys(self) -> Result<&'model [String], FiniteDomainUnavailable> {
        self.system
            .universes
            .get(&self.population.key)
            .map(Vec::as_slice)
            .ok_or(FiniteDomainUnavailable::UnboundedPopulation)
    }
}

impl<'model> FiniteTypeRef<'model> {
    /// Original object type declaration.
    pub const fn declaration(self) -> &'model DeclarationKey {
        self.key
    }

    /// Effective identity used by receiver binding.
    pub const fn effective(self) -> &'model EffectiveId {
        self.effective
    }

    /// Effective fields in the admitted type's order.
    pub fn fields(
        self,
    ) -> impl ExactSizeIterator<Item = (&'model StateField, FiniteDomainRef<'model>)> {
        self.system.fields[self.key].iter().map(move |field| {
            (
                field,
                FiniteDomainRef {
                    system: self.system,
                    source: DomainSource::Field(self.key, field),
                },
            )
        })
    }

    /// Actions in the original effective binding order.
    pub fn actions(self) -> impl Iterator<Item = FiniteActionRef<'model>> {
        self.system
            .bound_actions(self.effective)
            .into_iter()
            .flatten()
            .map(move |action| FiniteActionRef {
                system: self.system,
                action,
            })
    }
}

impl<'model> FiniteActionRef<'model> {
    /// The original bound action, including its receiver and declaration identities.
    pub const fn binding(self) -> BoundActionRef<'model> {
        self.action
    }

    /// Argument names and domains in checked parameter order.
    pub fn arguments(
        self,
    ) -> impl ExactSizeIterator<Item = (&'model str, FiniteDomainRef<'model>)> {
        self.action
            .declaration()
            .parameters()
            .iter()
            .map(move |(name, ty)| (name.as_str(), self.value_domain(ty)))
    }

    /// The checked result domain if the action returns a value.
    pub fn result(self) -> Option<FiniteDomainRef<'model>> {
        self.action
            .declaration()
            .result()
            .map(|ty| self.value_domain(ty))
    }

    /// Borrow the frame and the fields on which it can make choices.
    pub const fn choices(self) -> FiniteChoiceDomainsRef<'model> {
        FiniteChoiceDomainsRef { action: self }
    }

    fn value_domain(self, value_type: &'model ValueType) -> FiniteDomainRef<'model> {
        FiniteDomainRef {
            system: self.system,
            source: DomainSource::Value(value_type),
        }
    }
}

impl<'model> FiniteChoiceDomainsRef<'model> {
    /// Original effect grants, including receiver/argument deletes and creates.
    pub fn frame(self) -> &'model OperationEffect {
        self.action.action.declaration().effect()
    }

    /// All candidate field value domains for new objects and permitted writes
    /// against the specified effective type. Bind membership and individual
    /// receiver writes against the parent row before using them as choices.
    ///
    /// # Errors
    /// Preserves the stop of the original checked creation-conformance query.
    pub fn fields(
        self,
        object_type: FiniteTypeRef<'model>,
        eval: &EvalContext<'_>,
    ) -> Result<
        Result<
            impl Iterator<Item = (&'model StateField, FiniteDomainRef<'model>)>,
            FiniteDomainUnavailable,
        >,
        Stop,
    > {
        let system = self.action.system;
        if !std::ptr::eq(system, object_type.system) {
            return Ok(Err(FiniteDomainUnavailable::ForeignOwner));
        }
        let frame = self.frame();
        let creates_type = !frame.creates.is_empty()
            && system
                .creatable_types(frame, eval.bounds(), eval.builder())?
                .contains(object_type.key);
        let receiver_type = object_type.effective == self.action.action.receiver_type();
        Ok(Ok(object_type.fields().filter(move |(field, _)| {
            creates_type
                || frame.modifies.contains(&field.key)
                || receiver_type && frame.receiver_modifies.contains(&field.key)
        })))
    }
}

impl<'model> FiniteDomainRef<'model> {
    /// The declared type. Bounds inferred for a field are applied by the ranker.
    pub fn value_type(self) -> &'model ValueType {
        match self.source {
            DomainSource::Field(_, field) => &field.value_type,
            DomainSource::Value(value_type) => value_type,
        }
    }

    /// Whether the owner permits a missing field as a separate choice from
    /// any present value, including a value of option type.
    pub fn allows_absence(self) -> bool {
        matches!(self.source, DomainSource::Field(_, field) if field.optional)
    }
}

impl<'model> FiniteDomainRanks<'model> {
    /// Potential receivers in C3 order. A receiver may be absent in any one row.
    ///
    /// # Errors
    /// Returns a typed gap if a complete receiver universe cannot be loaned.
    pub fn receivers(
        &self,
        population: FinitePopulationRef<'model>,
    ) -> Result<&[ObjectReference], FiniteDomainUnavailable> {
        if !std::ptr::eq(self.system, population.system) {
            return Err(FiniteDomainUnavailable::ForeignOwner);
        }
        let keys = population.keys()?;
        if keys.is_empty() || population.population.member_types.is_empty() {
            return Ok(&[]);
        }
        let pool = self
            .pool
            .as_ref()
            .ok_or(FiniteDomainUnavailable::ReceiverUniverse)?;
        let populations = pool.layout.population_references();
        let start = populations
            .range(..&population.population.key)
            .map(|(_, references)| references.len())
            .sum::<usize>();
        let len = populations[&population.population.key].len();
        Ok(&pool.references[start..start + len])
    }

    /// Resolve the descriptor through the same checked ranker as C3.
    ///
    /// # Errors
    /// Preserves the original preparation or rank-count failure.
    pub fn rank(
        &self,
        descriptor: FiniteDomainRef<'model>,
        eval: &EvalContext<'_>,
    ) -> Result<FiniteValueDomain, ModelKeyExpansionError> {
        use super::super::runtime_contract::RowLayoutErrorCode;

        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        if !std::ptr::eq(self.system, descriptor.system) {
            return Ok(FiniteValueDomain::Unavailable(
                FiniteDomainUnavailable::ForeignOwner,
            ));
        }
        let references = if let Some(pool) = &self.pool {
            pool.references.as_slice()
        } else {
            match super::packed::checked_type_has_references(
                descriptor.value_type(),
                self.system.types,
                eval.bounds(),
            ) {
                Ok(false) => &[],
                Ok(true) => {
                    return Ok(FiniteValueDomain::Unavailable(
                        FiniteDomainUnavailable::ReceiverUniverse,
                    ));
                }
                Err(error) => {
                    if let Some(stop) = error.stop {
                        return Err(ExpansionFailure::from_stop(stop).into());
                    }
                    if error.code == RowLayoutErrorCode::Allocation {
                        return Err(
                            ExpansionFailure::allocation(std::mem::size_of::<Value>()).into()
                        );
                    }
                    return Ok(FiniteValueDomain::Unavailable(
                        FiniteDomainUnavailable::NoCheckedDomain,
                    ));
                }
            }
        };
        let domain = match descriptor.source {
            DomainSource::Field(key, field) => self
                .system
                .lowered_field_domain(key, field, references, eval),
            DomainSource::Value(ty) => self.system.lowered_value_domain(ty, references, eval),
        }?;
        let Some(domain) = domain else {
            return Ok(FiniteValueDomain::Unavailable(
                FiniteDomainUnavailable::NoCheckedDomain,
            ));
        };
        let len = domain.len(eval)?;
        if len == u128::MAX {
            return Ok(FiniteValueDomain::Unavailable(
                FiniteDomainUnavailable::RankCeiling,
            ));
        }
        Ok(FiniteValueDomain::Ranked(FiniteValueRanks { domain, len }))
    }
}

impl FiniteValueRanks {
    /// The exact number of present values.
    pub const fn len(&self) -> u128 {
        self.len
    }

    /// Whether the checked domain contains no present values.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The value at the specified rank, or absence beyond the domain.
    ///
    /// # Errors
    /// The original ranker's failure under the supplied evaluation bounds.
    pub fn nth(
        &self,
        rank: u128,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Value>, ModelKeyExpansionError> {
        if rank >= self.len {
            return Ok(None);
        }
        self.domain.nth(rank, eval)
    }
}

impl ReceiverPool {
    fn new(
        system: &ModelSystem<'_>,
        layout: triomphe::Arc<PackedLayout>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Self>, ExpansionFailure> {
        let populations = layout.population_references();
        for population in &system.populations {
            eval.bounds().poll()?;
            let Some(keys) = system.universes.get(&population.key) else {
                return Ok(None);
            };
            let expected = keys.len().checked_mul(population.member_types.len());
            let actual = populations.get(&population.key).map_or(0, Vec::len);
            if expected != Some(actual) {
                return Ok(None);
            }
        }

        let count = populations
            .values()
            .try_fold(0_usize, |count, references| {
                count.checked_add(references.len())
            })
            .ok_or_else(|| ExpansionFailure::allocation(usize::MAX))?;
        let bytes = count
            .checked_mul(std::mem::size_of::<ObjectReference>())
            .ok_or_else(|| ExpansionFailure::allocation(usize::MAX))?;
        let lease = eval
            .builder()
            .reserve(u64::try_from(bytes).map_err(|_| ExpansionFailure::allocation(bytes))?)?;
        let mut references = Vec::new();
        references
            .try_reserve_exact(count)
            .map_err(|_| ExpansionFailure::allocation(bytes))?;
        for population in populations.values() {
            eval.bounds().poll()?;
            let start = references.len();
            references.extend(population.iter().cloned());
            references[start..].sort_unstable_by(|left, right| {
                left.object()
                    .as_str()
                    .cmp(right.object().as_str())
                    .then_with(|| left.object_type().cmp(right.object_type()))
            });
        }
        Ok(Some(Self {
            layout,
            references,
            _lease: lease,
        }))
    }
}
