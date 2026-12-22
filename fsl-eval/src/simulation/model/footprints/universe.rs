// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original static universe/instance metadata queries under the caller's
//! construction admission. This does not read a diagnostic runtime state.

use ix_trace_rs::implements;

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::BTreeSet;

use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, EffectiveId, Stop, StorageBudget, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::state::StatePopulation;

use super::{FootprintBuildError, ModelSystem};
use crate::model_subject::ModelInstance;
use crate::simulation::model::domain::values::Values;
use crate::simulation::model::key_budget::KeyBounds;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError, SelectedKeys};
use crate::simulation::NotSimulated;

/// Native metadata inability is the original conservative widening case;
/// construction resources remain the distinct original diagnostic failure.
#[derive(Debug)]
pub(crate) enum UniverseError {
    Native(NotSimulated),
    Build(FootprintBuildError),
}
impl From<NotSimulated> for UniverseError {
    fn from(original: NotSimulated) -> Self {
        Self::Native(original)
    }
}
impl From<FootprintBuildError> for UniverseError {
    fn from(original: FootprintBuildError) -> Self {
        Self::Build(original)
    }
}
impl From<ModelKeyExpansionError> for UniverseError {
    fn from(original: ModelKeyExpansionError) -> Self {
        Self::Build(original.into())
    }
}
impl From<ModelKeyError> for UniverseError {
    fn from(original: ModelKeyError) -> Self {
        Self::Build(original.into())
    }
}

/// Stable in-place merge sort with a caller-owned cancellation poll.
///
/// Binary cuts and rotations keep auxiliary storage constant while preserving
/// the left-before-right order of equal values.
fn stable_sort_by<T, E>(
    values: &mut [T],
    mut compare: impl FnMut(&T, &T) -> Result<Ordering, E>,
    mut poll: impl FnMut() -> Result<(), E>,
) -> Result<(), E> {
    fn reverse<T, E>(
        values: &mut [T],
        mut first: usize,
        mut last: usize,
        poll: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<(), E> {
        while first < last {
            last -= 1;
            if first >= last {
                break;
            }
            poll()?;
            values.swap(first, last);
            first += 1;
        }
        Ok(())
    }

    fn merge<T, E>(
        values: &mut [T],
        first: usize,
        middle: usize,
        last: usize,
        compare: &mut impl FnMut(&T, &T) -> Result<Ordering, E>,
        poll: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<(), E> {
        if first == middle || middle == last {
            return Ok(());
        }
        if last - first == 2 {
            poll()?;
            if compare(&values[middle], &values[first])?.is_lt() {
                values.swap(first, middle);
            }
            return Ok(());
        }

        let (first_cut, second_cut) = if middle - first > last - middle {
            let first_cut = first + (middle - first) / 2;
            let mut low = middle;
            let mut high = last;
            while low < high {
                poll()?;
                let candidate = low + (high - low) / 2;
                if compare(&values[candidate], &values[first_cut])?.is_lt() {
                    low = candidate + 1;
                } else {
                    high = candidate;
                }
            }
            (first_cut, low)
        } else {
            let second_cut = middle + (last - middle) / 2;
            let mut low = first;
            let mut high = middle;
            while low < high {
                poll()?;
                let candidate = low + (high - low) / 2;
                if !compare(&values[second_cut], &values[candidate])?.is_lt() {
                    low = candidate + 1;
                } else {
                    high = candidate;
                }
            }
            (low, second_cut)
        };

        let new_middle = first_cut + (second_cut - middle);
        reverse(values, first_cut, middle, poll)?;
        reverse(values, middle, second_cut, poll)?;
        reverse(values, first_cut, second_cut, poll)?;
        merge(values, first, first_cut, new_middle, compare, poll)?;
        merge(values, new_middle, second_cut, last, compare, poll)
    }

    fn sort<T, E>(
        values: &mut [T],
        first: usize,
        last: usize,
        compare: &mut impl FnMut(&T, &T) -> Result<Ordering, E>,
        poll: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<(), E> {
        if last - first < 2 {
            return Ok(());
        }
        poll()?;
        let middle = first + (last - first) / 2;
        sort(values, first, middle, compare, poll)?;
        sort(values, middle, last, compare, poll)?;
        merge(values, first, middle, last, compare, poll)
    }

    let len = values.len();
    sort(values, 0, len, &mut compare, &mut poll)
}

/// Primitive policy for the same admitted population/instance rules.
pub(in crate::simulation::model) trait Provision {
    type Error: From<NotSimulated>;
    type Keys<'key>;
    fn poll(&self) -> Result<(), Self::Error>;
    fn new_keys<'key>(&self) -> Self::Keys<'key>;
    fn contains_key(&self, keys: &Self::Keys<'_>, key: &str) -> Result<bool, Self::Error>;
    fn insert_key<'key>(
        &self,
        keys: &mut Self::Keys<'key>,
        key: &'key str,
    ) -> Result<bool, Self::Error>;
    fn fixed(&self, bytes: usize) -> Result<(), Self::Error>;
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
    fn text(&self, value: &str) -> Result<String, Self::Error>;
    fn declaration_text(&self, key: &DeclarationKey) -> Result<String, Self::Error>;
    fn declarations_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        self.poll()?;
        Ok(left == right)
    }
    fn text_order(&self, left: &str, right: &str) -> Result<Ordering, Self::Error> {
        for (left, right) in left.bytes().zip(right.bytes()) {
            self.poll()?;
            let order = left.cmp(&right);
            if !order.is_eq() {
                return Ok(order);
            }
        }
        self.poll()?;
        Ok(left.len().cmp(&right.len()))
    }
    fn conforms(
        &self,
        system: &ModelSystem<'_>,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, Self::Error>;
    fn extent(&self, keys: &[&DeclarationKey], system: &ModelSystem<'_>)
        -> Result<(), Self::Error>;
    fn sort(&self, rows: &mut [(String, &DeclarationKey)]) -> Result<(), Self::Error> {
        stable_sort_by(
            rows,
            |left, right| self.text_order(&left.0, &right.0),
            || self.poll(),
        )
    }
    fn declaration(&self, key: &DeclarationKey) -> Result<DeclarationKey, Self::Error> {
        Ok(DeclarationKey {
            package: self.text(&key.package)?,
            node: self.text(&key.node)?,
        })
    }
}

/// The ordinary provision: kernel queries run under the caller's bounds and
/// storage, and its own lists and texts are plain copies.
pub(in crate::simulation::model) struct Legacy<'b> {
    pub(in crate::simulation::model) bounds: &'b Bounds,
    pub(in crate::simulation::model) storage: &'b StorageBudget,
}
impl Provision for Legacy<'_> {
    type Error = NotSimulated;
    type Keys<'key> = BTreeSet<&'key str>;
    fn poll(&self) -> Result<(), Self::Error> {
        self.bounds.poll().map_err(NotSimulated::from)
    }
    fn new_keys<'key>(&self) -> Self::Keys<'key> {
        BTreeSet::new()
    }
    fn contains_key(&self, keys: &Self::Keys<'_>, key: &str) -> Result<bool, Self::Error> {
        self.poll()?;
        Ok(keys.contains(key))
    }
    fn insert_key<'key>(
        &self,
        keys: &mut Self::Keys<'key>,
        key: &'key str,
    ) -> Result<bool, Self::Error> {
        self.poll()?;
        if BTreeSet::contains(keys, key) {
            return Ok(false);
        }
        Ok(keys.insert(key))
    }
    fn fixed(&self, _bytes: usize) -> Result<(), Self::Error> {
        self.poll()
    }
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        self.poll()?;
        list.push(value);
        Ok(())
    }
    fn text(&self, value: &str) -> Result<String, Self::Error> {
        self.poll()?;
        Ok(value.to_owned())
    }
    fn declaration_text(&self, key: &DeclarationKey) -> Result<String, Self::Error> {
        self.poll()?;
        super::super::encode::declaration_text(key, filament_canonical::Limits::new(u64::MAX))
            .map_err(|_| extent_fault("population-identity-text"))
    }
    fn conforms(
        &self,
        system: &ModelSystem<'_>,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, Self::Error> {
        system
            .types
            .conforms(left, right, self.bounds, self.storage)
            .map_err(NotSimulated::from)
    }
    fn extent(
        &self,
        keys: &[&DeclarationKey],
        system: &ModelSystem<'_>,
    ) -> Result<(), Self::Error> {
        let mut unbounded = Vec::new();
        for key in keys {
            self.poll()?;
            let node =
                fsl_semantics::model::key::population_node_key(key, self.bounds, self.storage)?;
            unbounded.push((node, ValueType::Population(None)));
        }
        let roots: Vec<_> = unbounded
            .iter()
            .map(|(key, value_type)| (key.clone(), value_type))
            .collect();
        crate::simulation::not_simulated::check_requires_bound(
            &roots,
            system.types,
            u64::MAX,
            self.bounds,
            self.storage,
        )
    }
}

fn extent_fault(invariant: &'static str) -> NotSimulated {
    NotSimulated::Extent(fsl_semantics::family::ClassifyFailure::Fault(
        filament_semantic_value::catalog::InternalFault::new("model-simulation", invariant),
    ))
}

pub(super) struct Paid<'value, 'owner> {
    values: RefCell<&'value mut Values<'owner>>,
    identity: IdentityLimits,
}
impl<'value, 'owner> Paid<'value, 'owner> {
    pub(super) fn new(values: &'value mut Values<'owner>, identity: IdentityLimits) -> Self {
        Self {
            values: RefCell::new(values),
            identity,
        }
    }
    /// Observe cancellation and the deadline before more work.
    fn poll(&self) -> Result<(), UniverseError> {
        let mut values = self.values.borrow_mut();
        let polled = values.poll();
        Ok(values.required(polled)?)
    }
    fn reference(
        &self,
        type_key: &DeclarationKey,
        key: &str,
        system: &ModelSystem<'_>,
    ) -> Result<filament_exact::ObjectReference, UniverseError> {
        let mut values = self.values.borrow_mut();
        let output = values.object_reference(&system.model, type_key, key);
        Ok(values.required(output)?)
    }
}
impl Provision for Paid<'_, '_> {
    type Error = UniverseError;
    type Keys<'key> = Vec<&'key str>;
    fn poll(&self) -> Result<(), Self::Error> {
        Paid::poll(self)
    }
    #[implements("FR-226-AC-13")]
    fn new_keys<'key>(&self) -> Self::Keys<'key> {
        Vec::new()
    }
    #[implements("FR-226-AC-13")]
    fn contains_key(&self, keys: &Self::Keys<'_>, key: &str) -> Result<bool, Self::Error> {
        self.poll()?;
        Ok(keys.contains(&key))
    }
    #[implements("FR-226-AC-13")]
    fn insert_key<'key>(
        &self,
        keys: &mut Self::Keys<'key>,
        key: &'key str,
    ) -> Result<bool, Self::Error> {
        if self.contains_key(keys, key)? {
            return Ok(false);
        }
        // This actual Vec slot owns only the borrowed pointer/length. No
        // string/Arc copy or inherited tree-entry/reference fee is added.
        self.push(keys, key)?;
        Ok(true)
    }
    #[implements("FR-226-AC-13")]
    fn fixed(&self, bytes: usize) -> Result<(), Self::Error> {
        let mut values = self.values.borrow_mut();
        let admitted = values.storage(bytes);
        values.required(admitted)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        let mut values = self.values.borrow_mut();
        let pushed = values.push(list, value);
        values.required(pushed)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&self, value: &str) -> Result<String, Self::Error> {
        let mut values = self.values.borrow_mut();
        let text = values.text(value);
        Ok(values.required(text)?)
    }
    #[implements("FR-226-AC-13")]
    fn declaration_text(&self, key: &DeclarationKey) -> Result<String, Self::Error> {
        let mut values = self.values.borrow_mut();
        let admitted = values.storage(8);
        values.required(admitted)?;
        super::super::encode::declaration_text_with_budget(
            key,
            self.identity,
            &KeyBounds::new(values.bounds(), values.budget()),
        )
        .map_err(Into::into)
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn conforms(
        &self,
        system: &ModelSystem<'_>,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, Self::Error> {
        let mut values = self.values.borrow_mut();
        let conforms = values.conforms(system.types, left, right);
        Ok(values.required(conforms)?)
    }
    #[implements("FR-226-AC-13")]
    fn extent(
        &self,
        keys: &[&DeclarationKey],
        _system: &ModelSystem<'_>,
    ) -> Result<(), Self::Error> {
        let extent = {
            let mut values = self.values.borrow_mut();
            let extent = fsl_semantics::family::classify_unbounded_populations_with(
                keys,
                values.bounds(),
                values.budget(),
            );
            let extent = values.bounded(extent);
            values.required(extent)?
        };
        if let fsl_semantics::family::ClaimExtent::Unbounded(domains) = extent {
            return Err(
                NotSimulated::RequiresBound(crate::simulation::RequiresBound {
                    domains: Some(domains),
                    capacities: Vec::new(),
                    clock_references: Vec::new(),
                })
                .into(),
            );
        }
        Ok(())
    }
}

#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn universe<'model, P: Provision>(
    system: &'model ModelSystem<'_>,
    population: &DeclarationKey,
    provision: &P,
) -> Result<Option<&'model Vec<String>>, P::Error> {
    for (candidate, keys) in &system.universes {
        if provision.declarations_equal(candidate, population)? {
            return Ok(Some(keys));
        }
    }
    Ok(None)
}

#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn overlaps<P: Provision>(
    system: &ModelSystem<'_>,
    population: &StatePopulation,
    parameter: &EffectiveId,
    provision: &P,
) -> Result<bool, P::Error> {
    for member in &population.member_types {
        provision.poll()?;
        let Some(member) = system.model.type_identity(member) else {
            continue;
        };
        if provision.conforms(system, &member, parameter)?
            || provision.conforms(system, parameter, &member)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn admitting<'model, P: Provision>(
    system: &'model ModelSystem<'_>,
    admits: &mut impl FnMut(&StatePopulation) -> Result<bool, P::Error>,
    provision: &P,
) -> Result<Vec<(String, &'model DeclarationKey)>, P::Error> {
    let mut admitting = Vec::new();
    for population in &system.populations {
        provision.poll()?;
        if admits(population)? {
            let text = provision.declaration_text(&population.key)?;
            provision.push(&mut admitting, (text, &population.key))?;
        }
    }
    let mut unbounded = Vec::new();
    for (_, population) in &admitting {
        if universe(system, population, provision)?.is_none() {
            provision.push(&mut unbounded, *population)?;
        }
    }
    provision.extent(&unbounded, system)?;
    provision.sort(&mut admitting)?;
    Ok(admitting)
}

#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn conflict<P: Provision>(
    system: &ModelSystem<'_>,
    among: &mut impl FnMut(&DeclarationKey) -> Result<bool, P::Error>,
    provision: &P,
) -> Result<Option<crate::simulation::ConflictingIdentity>, P::Error> {
    for ((_, key), records) in &system.split_identities {
        provision.poll()?;
        let mut first: Option<&DeclarationKey> = None;
        for (population, object_type) in records {
            provision.poll()?;
            if !among(population)? {
                continue;
            }
            match first {
                None => first = Some(object_type),
                Some(first) if !provision.declarations_equal(object_type, first)? => {
                    return Ok(Some(crate::simulation::ConflictingIdentity {
                        key: provision.text(key)?,
                        first_type: provision.text(&first.node)?,
                        second_type: provision.text(&object_type.node)?,
                    }));
                }
                Some(_) => {}
            }
        }
    }
    Ok(None)
}

#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn conflict_for<P: Provision>(
    system: &ModelSystem<'_>,
    parameter: &EffectiveId,
    provision: &P,
) -> Result<Option<crate::simulation::ConflictingIdentity>, P::Error> {
    if system.split_identities.is_empty() {
        return Ok(None);
    }
    let mut overlapping = Vec::new();
    for population in &system.populations {
        provision.poll()?;
        if overlaps(system, population, parameter, provision)? {
            provision.push(&mut overlapping, &population.key)?;
        }
    }
    conflict(
        system,
        &mut |population| {
            for candidate in &overlapping {
                if provision.declarations_equal(candidate, population)? {
                    return Ok(true);
                }
            }
            Ok(false)
        },
        provision,
    )
}

struct LegacyKeys<'key> {
    keys: BTreeSet<&'key str>,
}
impl<'key> SelectedKeys<'key> for LegacyKeys<'key> {
    type Stop = NotSimulated;
    fn inspect_state(&mut self) -> Result<(), Self::Stop> {
        Ok(())
    }
    fn select(&mut self, key: &'key str) -> Result<bool, Self::Stop> {
        Ok(self.keys.insert(key))
    }
}
struct PaidKeys<'key, 'budget, 'value, 'owner> {
    budget: &'budget Paid<'value, 'owner>,
    keys: Vec<&'key str>,
}
impl<'key> SelectedKeys<'key> for PaidKeys<'key, '_, '_, '_> {
    type Stop = UniverseError;
    fn inspect_state(&mut self) -> Result<(), Self::Stop> {
        self.budget.poll()
    }
    #[implements("FR-226-AC-13")]
    fn select(&mut self, key: &'key str) -> Result<bool, Self::Stop> {
        self.budget.insert_key(&mut self.keys, key)
    }
}

#[implements("FR-125-AC-19", "FR-125-AC-20", "FR-226-AC-13")]
fn instances_using<'model, P: Provision, S: SelectedKeys<'model, Stop = P::Error>>(
    system: &'model ModelSystem<'_>,
    parameter: &EffectiveId,
    provision: &P,
    selected: &mut S,
) -> Result<Vec<ModelInstance>, P::Error> {
    let admitting = admitting(
        system,
        &mut |population| overlaps(system, population, parameter, provision),
        provision,
    )?;
    // Original instance failure order: bound/extent, then conflicting identity.
    if let Some(original) = conflict_for(system, parameter, provision)? {
        provision.fixed(8)?;
        return Err(NotSimulated::ConflictingIdentity(Box::new(original)).into());
    }
    let mut found = Vec::new();
    for (_, population) in admitting {
        provision.poll()?;
        let Some(keys) = universe(system, population, provision)? else {
            continue;
        };
        for key in keys {
            provision.poll()?;
            if system.selects_instance(population, key, selected)? {
                let population = provision.declaration(population)?;
                let key = provision.text(key)?;
                provision.push(&mut found, ModelInstance { population, key })?;
            }
        }
    }
    Ok(found)
}

pub(in crate::simulation::model) fn instances_legacy(
    system: &ModelSystem<'_>,
    parameter: &EffectiveId,
    provision: &Legacy<'_>,
) -> Result<Vec<ModelInstance>, NotSimulated> {
    instances_using(
        system,
        parameter,
        provision,
        &mut LegacyKeys {
            keys: BTreeSet::new(),
        },
    )
}
#[implements("FR-226-AC-13")]
fn instances_paid(
    system: &ModelSystem<'_>,
    parameter: &EffectiveId,
    provision: &Paid<'_, '_>,
) -> Result<Vec<ModelInstance>, UniverseError> {
    instances_using(
        system,
        parameter,
        provision,
        &mut PaidKeys {
            budget: provision,
            keys: provision.new_keys(),
        },
    )
}

/// Lend the existing private Paid policy only inside its original owner.
/// The returned native error is unchanged; no partial/ordinary fallback.
#[implements("FR-125-AC-19", "FR-125-AC-20", "FR-226-AC-13")]
pub(in crate::simulation::model) fn instances_with_values(
    system: &ModelSystem<'_>,
    parameter: &EffectiveId,
    values: &mut Values<'_>,
    identity: IdentityLimits,
) -> Result<Vec<ModelInstance>, UniverseError> {
    let provision = Paid::new(values, identity);
    instances_paid(system, parameter, &provision)
}

#[implements("FR-125-AC-19", "FR-125-AC-20", "FR-226-AC-13")]
fn excluded_using<P: Provision>(
    system: &ModelSystem<'_>,
    parameter: &EffectiveId,
    instances: &[ModelInstance],
    provision: &P,
) -> Result<Vec<String>, P::Error> {
    let mut admitted = provision.new_keys();
    for instance in instances {
        provision.insert_key(&mut admitted, &instance.key)?;
    }
    // Extent/conflict were already checked by the original instances query.
    let mut populations = Vec::new();
    for population in &system.populations {
        provision.poll()?;
        if overlaps(system, population, parameter, provision)? {
            let text = provision.declaration_text(&population.key)?;
            provision.push(&mut populations, (text, &population.key))?;
        }
    }
    provision.sort(&mut populations)?;
    let mut seen = provision.new_keys();
    let mut excluded = Vec::new();
    for (_, population) in populations {
        provision.poll()?;
        let Some(keys) = universe(system, population, provision)? else {
            continue;
        };
        for key in keys {
            if !provision.contains_key(&admitted, key)? && provision.insert_key(&mut seen, key)? {
                let key = provision.text(key)?;
                provision.push(&mut excluded, key)?;
            }
        }
    }
    Ok(excluded)
}

pub(in crate::simulation::model) fn excluded_legacy(
    system: &ModelSystem<'_>,
    parameter: &EffectiveId,
    provision: &Legacy<'_>,
) -> Result<Vec<String>, NotSimulated> {
    let instances = instances_legacy(system, parameter, provision)?;
    excluded_using(system, parameter, &instances, provision)
}

/// Same original declared-universe field expansion. Native semantic inability
/// keeps the existing wider AnyField behavior; diagnostic resource failure
/// propagates instead of being mistaken for a native missing universe.
#[implements("FR-226-AC-13")]
pub(super) fn declaring(
    system: &ModelSystem<'_>,
    field: &DeclarationKey,
    values: &mut Values<'_>,
    identity: IdentityLimits,
) -> Result<Option<Vec<filament_exact::ObjectReference>>, FootprintBuildError> {
    let budget = Paid::new(values, identity);
    let build = || -> Result<_, UniverseError> {
        let mut objects = Vec::new();
        for (type_key, fields) in &system.fields {
            budget.poll()?;
            let mut declared = false;
            for candidate in fields.iter() {
                if budget.declarations_equal(&candidate.key, field)? {
                    declared = true;
                    break;
                }
            }
            if !declared {
                continue;
            }
            let effective = system
                .model
                .type_identity(type_key)
                .ok_or_else(|| UniverseError::Native(extent_fault("type-fields")))?;
            let instances = instances_paid(system, &effective, &budget)?;
            for instance in &instances {
                // Original bound_reference uses the declared type, not an
                // observed member type inferred from the current state.
                let reference = budget.reference(type_key, &instance.key, system)?;
                budget.push(&mut objects, reference)?;
            }
            // excluded_keys independently reuses the original instances query.
            let instances = instances_paid(system, &effective, &budget)?;
            for key in excluded_using(system, &effective, &instances, &budget)? {
                let reference = budget.reference(type_key, &key, system)?;
                budget.push(&mut objects, reference)?;
            }
        }
        stable_sort_by(
            &mut objects,
            |left, right| Ok(left.cmp(right)),
            || budget.poll(),
        )?;
        let mut unique = Vec::new();
        for object in objects {
            budget.poll()?;
            if unique.last() == Some(&object) {
                continue;
            }
            budget.push(&mut unique, object)?;
        }
        Ok((!unique.is_empty()).then_some(unique))
    };
    match build() {
        Err(UniverseError::Native(_original)) => Ok(None),
        Err(UniverseError::Build(original)) => Err(original),
        Ok(found) => Ok(found),
    }
}

/// Admission for the SAME original bound/written reference recipe. The
/// ordinary input remains owned; the diagnostic input borrows the real type.
pub(in crate::simulation::model) trait ReferenceProvision<Input> {
    type Error;
    type Query<'query>;
    fn query<'query>(
        &self,
        declared: &'query filament_exact::ObjectReference,
        instance: &'query ModelInstance,
    ) -> Result<Self::Query<'query>, Self::Error>;
    fn lookup<'index, T>(
        &self,
        index: &'index std::collections::BTreeMap<(filament_exact::UniverseId, String), T>,
        query: &Self::Query<'_>,
    ) -> Result<Option<&'index T>, Self::Error>;
    fn type_key<'model>(
        &self,
        system: &'model ModelSystem<'_>,
        over: Input,
    ) -> Result<Option<&'model DeclarationKey>, Self::Error>;
    fn reference(
        &self,
        system: &ModelSystem<'_>,
        type_key: &DeclarationKey,
        key: &str,
    ) -> Result<Option<filament_exact::ObjectReference>, Self::Error>;
    fn population_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error>;
}

impl ReferenceProvision<EffectiveId> for Legacy<'_> {
    type Error = filament_exact::StopRecord;
    type Query<'query> = (filament_exact::UniverseId, String);
    #[implements("FR-125-AC-9")]
    fn query<'query>(
        &self,
        declared: &'query filament_exact::ObjectReference,
        instance: &'query ModelInstance,
    ) -> Result<Self::Query<'query>, Self::Error> {
        Ok((declared.universe().clone(), instance.key.clone()))
    }
    #[implements("FR-125-AC-9")]
    fn lookup<'index, T>(
        &self,
        index: &'index std::collections::BTreeMap<(filament_exact::UniverseId, String), T>,
        query: &Self::Query<'_>,
    ) -> Result<Option<&'index T>, Self::Error> {
        Ok(index.get(query))
    }
    #[implements("FR-125-AC-9")]
    fn type_key<'model>(
        &self,
        system: &'model ModelSystem<'_>,
        over: EffectiveId,
    ) -> Result<Option<&'model DeclarationKey>, Self::Error> {
        Ok(system.model.type_key(over))
    }
    #[implements("FR-125-AC-9")]
    fn reference(
        &self,
        system: &ModelSystem<'_>,
        type_key: &DeclarationKey,
        key: &str,
    ) -> Result<Option<filament_exact::ObjectReference>, Self::Error> {
        // The public wrapper classifies a native construction refusal as its
        // InternalFault; a kernel stop is returned as the stop it is.
        match system
            .model
            .object_reference(type_key, key, self.bounds, self.storage)
        {
            Ok(reference) => Ok(Some(reference)),
            Err(AdmissionFailure::Stopped(stop)) => Err(stop),
            Err(_) => Ok(None),
        }
    }
    #[implements("FR-125-AC-9")]
    fn population_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        Ok(left == right)
    }
}

impl<'input> ReferenceProvision<&'input EffectiveId> for RefCell<&mut Values<'_>> {
    type Error = ModelKeyExpansionError;
    type Query<'query> = (&'query filament_exact::UniverseId, &'query str);
    #[implements("FR-125-AC-9")]
    fn query<'query>(
        &self,
        declared: &'query filament_exact::ObjectReference,
        instance: &'query ModelInstance,
    ) -> Result<Self::Query<'query>, Self::Error> {
        Ok((declared.universe(), instance.key.as_str()))
    }
    #[implements("FR-125-AC-9", "FR-226-AC-13")]
    fn lookup<'index, T>(
        &self,
        index: &'index std::collections::BTreeMap<(filament_exact::UniverseId, String), T>,
        query: &Self::Query<'_>,
    ) -> Result<Option<&'index T>, Self::Error> {
        identity_lookup(index, query.0, query.1, self)
    }
    #[implements("FR-125-AC-9", "FR-226-AC-13")]
    fn type_key<'model>(
        &self,
        system: &'model ModelSystem<'_>,
        over: &'input EffectiveId,
    ) -> Result<Option<&'model DeclarationKey>, Self::Error> {
        Ok(system.model.type_key(over.clone()))
    }
    #[implements("FR-125-AC-9", "FR-226-AC-13")]
    fn reference(
        &self,
        system: &ModelSystem<'_>,
        type_key: &DeclarationKey,
        key: &str,
    ) -> Result<Option<filament_exact::ObjectReference>, Self::Error> {
        let mut values = self.borrow_mut();
        let reference = values.object_reference(&system.model, type_key, key);
        if let Some(original) = values.stopped.take() {
            return Err(original);
        }
        Ok(reference)
    }
    #[implements("FR-125-AC-9", "FR-226-AC-13")]
    fn population_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        Ok(left == right)
    }
}

/// Lookup in the retained index by a borrowed universe and key, so no identity is
/// copied to build an owned query. The index is ordered, so the scan ends at the
/// first entry past the query.
fn identity_lookup<'index, T>(
    index: &'index std::collections::BTreeMap<(filament_exact::UniverseId, String), T>,
    universe: &filament_exact::UniverseId,
    key: &str,
    values: &RefCell<&mut Values<'_>>,
) -> Result<Option<&'index T>, ModelKeyExpansionError> {
    for ((candidate, candidate_key), value) in index {
        {
            let mut values = values.borrow_mut();
            let polled = values.poll();
            values.required(polled)?;
        }
        let universe_order = {
            let mut values = values.borrow_mut();
            let order = values.node_order(candidate.root_type(), universe.root_type());
            values.required(order)?
        };
        let order = if universe_order.is_eq() {
            let mut order = Ordering::Equal;
            for (left, right) in candidate_key.as_bytes().iter().zip(key.as_bytes()) {
                let mut values = values.borrow_mut();
                let polled = values.poll();
                values.required(polled)?;
                order = left.cmp(right);
                if !order.is_eq() {
                    break;
                }
            }
            if order.is_eq() {
                let mut values = values.borrow_mut();
                let polled = values.poll();
                values.required(polled)?;
                order = candidate_key.len().cmp(&key.len());
            }
            order
        } else {
            universe_order
        };
        match order {
            Ordering::Less => {}
            Ordering::Equal => return Ok(Some(value)),
            Ordering::Greater => return Ok(None),
        }
    }
    Ok(None)
}
