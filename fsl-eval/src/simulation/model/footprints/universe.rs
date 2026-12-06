// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original static universe/instance metadata queries under the caller's
//! construction admission. This does not read a diagnostic runtime state.

use ix_trace_rs::implements;

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::BTreeSet;

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::state::StatePopulation;

use super::{FootprintBuildError, ModelSystem};
use crate::model_subject::ModelInstance;
use crate::simulation::model::domain::values::Values;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError, SelectedKeys};
use crate::simulation::{EncodingRefusal, NotSimulated};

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

/// Primitive policy for the same admitted population/instance rules.
pub(in crate::simulation::model) trait Provision {
    type Error: From<NotSimulated>;
    type Keys<'key>;
    fn new_keys<'key>(&self) -> Self::Keys<'key>;
    fn contains_key(&self, keys: &Self::Keys<'_>, key: &str) -> Result<bool, Self::Error>;
    fn insert_key<'key>(
        &self,
        keys: &mut Self::Keys<'key>,
        key: &'key str,
    ) -> Result<bool, Self::Error>;
    #[implements("FR-226-AC-13")]
    fn iter<I: IntoIterator>(&self, source: I) -> Result<I::IntoIter, Self::Error> {
        self.work(1)?;
        Ok(source.into_iter())
    }
    #[implements("FR-226-AC-13")]
    fn next<I: Iterator>(&self, source: &mut I) -> Result<Option<I::Item>, Self::Error> {
        self.work(1)?;
        Ok(source.next())
    }
    fn work(&self, units: usize) -> Result<(), Self::Error>;
    fn fixed(&self, bytes: usize) -> Result<(), Self::Error>;
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
    fn text(&self, value: &str) -> Result<String, Self::Error>;
    fn declaration_text(&self, key: &DeclarationKey) -> Result<String, Self::Error>;
    fn declarations_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error>;
    fn conforms(
        &self,
        system: &ModelSystem<'_>,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, Self::Error>;
    fn text_order(&self, left: &str, right: &str) -> Result<Ordering, Self::Error>;
    fn extent(&self, keys: &[&DeclarationKey], system: &ModelSystem<'_>)
        -> Result<(), Self::Error>;
    fn sort<'model>(
        &self,
        rows: &mut [(String, &'model DeclarationKey)],
    ) -> Result<(), Self::Error> {
        for position in 1..rows.len() {
            let mut at = position;
            while at > 0 {
                if self.text_order(&rows[at - 1].0, &rows[at].0)? != Ordering::Greater {
                    break;
                }
                self.work(1)?;
                rows.swap(at - 1, at);
                at -= 1;
            }
        }
        Ok(())
    }
    fn declaration(&self, key: &DeclarationKey) -> Result<DeclarationKey, Self::Error> {
        Ok(DeclarationKey {
            package: self.text(&key.package)?,
            node: self.text(&key.node)?,
        })
    }
}

pub(in crate::simulation::model) struct Legacy;
impl Provision for Legacy {
    type Error = NotSimulated;
    type Keys<'key> = BTreeSet<&'key str>;
    fn new_keys<'key>(&self) -> Self::Keys<'key> {
        BTreeSet::new()
    }
    fn contains_key(&self, keys: &Self::Keys<'_>, key: &str) -> Result<bool, Self::Error> {
        Ok(keys.contains(key))
    }
    fn insert_key<'key>(
        &self,
        keys: &mut Self::Keys<'key>,
        key: &'key str,
    ) -> Result<bool, Self::Error> {
        if BTreeSet::contains(keys, key) {
            return Ok(false);
        }
        Ok(keys.insert(key))
    }
    fn work(&self, _units: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn fixed(&self, _bytes: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        list.push(value);
        Ok(())
    }
    fn text(&self, value: &str) -> Result<String, Self::Error> {
        Ok(value.to_owned())
    }
    fn declaration_text(&self, key: &DeclarationKey) -> Result<String, Self::Error> {
        super::super::encode::declaration_text(key, filament_canonical::Limits::new(u64::MAX))
            .map_err(|_| extent_fault("population-identity-text"))
    }
    fn declarations_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        Ok(left == right)
    }
    fn conforms(
        &self,
        system: &ModelSystem<'_>,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, Self::Error> {
        Ok(system.types.conforms(left.clone(), right.clone()))
    }
    fn text_order(&self, left: &str, right: &str) -> Result<Ordering, Self::Error> {
        Ok(left.cmp(right))
    }
    fn sort<'model>(
        &self,
        rows: &mut [(String, &'model DeclarationKey)],
    ) -> Result<(), Self::Error> {
        rows.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(())
    }
    fn extent(
        &self,
        keys: &[&DeclarationKey],
        system: &ModelSystem<'_>,
    ) -> Result<(), Self::Error> {
        let mut unbounded = Vec::new();
        for key in keys {
            let node = fsl_semantics::model::key::population_node_key(key)
                .map_err(|_| extent_fault("population-root-node"))?;
            unbounded.push((node, ValueType::Population(None)));
        }
        let roots: Vec<_> = unbounded
            .iter()
            .map(|(key, value_type)| (key.clone(), value_type))
            .collect();
        crate::simulation::not_simulated::check_requires_bound(&roots, system.types, u64::MAX)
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
    #[implements("FR-226-AC-13")]
    fn new_keys<'key>(&self) -> Self::Keys<'key> {
        Vec::new()
    }
    #[implements("FR-226-AC-13")]
    fn contains_key(&self, keys: &Self::Keys<'_>, key: &str) -> Result<bool, Self::Error> {
        let mut keys = self.iter(keys)?;
        while let Some(candidate) = self.next(&mut keys)? {
            if self.text_order(candidate, key)? == Ordering::Equal {
                return Ok(true);
            }
        }
        Ok(false)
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
    fn work(&self, units: usize) -> Result<(), Self::Error> {
        let units = u64::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?;
        let mut values = self.values.borrow_mut();
        let work = values.work(units);
        values.required(work)?;
        Ok(())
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
        let cancel = values
            .meter
            .cancel()
            .ok_or_else(|| {
                UniverseError::Build(FootprintBuildError::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "diagnostic-footprint",
                        "invocation-has-original-cancellation-authority",
                    ),
                ))
            })?
            .clone();
        let result = super::super::encode::declaration_text_with_budget(
            key,
            self.identity,
            &mut **values,
            &cancel,
        );
        if let Some(original) = values.stopped.take() {
            return Err(original.into());
        }
        result.map_err(Into::into)
    }
    #[implements("FR-226-AC-13")]
    fn declarations_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        for key in [left, right] {
            self.work(1)?;
            self.work(key.package.len())?;
            self.work(key.node.len())?;
        }
        Ok(left == right)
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
    fn text_order(&self, left: &str, right: &str) -> Result<Ordering, Self::Error> {
        text_order_using(left, right, &mut |units| self.work(units))
    }
    #[implements("FR-226-AC-13")]
    fn extent(
        &self,
        keys: &[&DeclarationKey],
        _system: &ModelSystem<'_>,
    ) -> Result<(), Self::Error> {
        let extent = fsl_semantics::family::classify_unbounded_populations_with(
            keys,
            &mut |units| {
                self.work(usize::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?)
            },
            &mut |bytes| {
                let mut values = self.values.borrow_mut();
                let admitted = values.storage(bytes);
                values.required(admitted).map_err(Into::into)
            },
        )
        .map_err(|error| match error {
            filament_exact::NodeKeyConstructionError::Policy(original) => original,
            filament_exact::NodeKeyConstructionError::Construction(
                filament_exact::InvalidNodeKey::Allocation { requested },
            ) => ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }).into(),
            filament_exact::NodeKeyConstructionError::Construction(_) => {
                UniverseError::Native(extent_fault("population-root-node"))
            }
        })?;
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
    let mut universes = provision.iter(&system.universes)?;
    while let Some((candidate, keys)) = provision.next(&mut universes)? {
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
    let mut members = provision.iter(&population.member_types)?;
    while let Some(member) = provision.next(&mut members)? {
        let Some(member) =
            system
                .model
                .type_identity_with_work::<P::Error>(member, &mut |units| {
                    for _ in 0..units {
                        provision.work(1)?;
                    }
                    Ok(())
                })?
        else {
            continue;
        };
        if provision.conforms(system, member, parameter)?
            || provision.conforms(system, parameter, member)?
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
    let mut populations = provision.iter(&system.populations)?;
    while let Some(population) = provision.next(&mut populations)? {
        if admits(population)? {
            let text = provision.declaration_text(&population.key)?;
            provision.push(&mut admitting, (text, &population.key))?;
        }
    }
    let mut unbounded = Vec::new();
    let mut populations = provision.iter(&admitting)?;
    while let Some((_, population)) = provision.next(&mut populations)? {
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
    let mut identities = provision.iter(&system.split_identities)?;
    while let Some(((_, key), records)) = provision.next(&mut identities)? {
        let mut first: Option<&DeclarationKey> = None;
        let mut records = provision.iter(records)?;
        while let Some((population, object_type)) = provision.next(&mut records)? {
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
    let mut populations = provision.iter(&system.populations)?;
    while let Some(population) = provision.next(&mut populations)? {
        if overlaps(system, population, parameter, provision)? {
            provision.push(&mut overlapping, &population.key)?;
        }
    }
    conflict(
        system,
        &mut |population| {
            let mut candidates = provision.iter(&overlapping)?;
            while let Some(candidate) = provision.next(&mut candidates)? {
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
    #[implements("FR-226-AC-13")]
    fn inspect_state(&mut self) -> Result<(), Self::Stop> {
        self.budget.work(1)
    }
    #[implements("FR-226-AC-13")]
    fn states<'state>(
        &mut self,
        states: &'state [super::super::ModelSimState],
    ) -> Result<std::slice::Iter<'state, super::super::ModelSimState>, Self::Stop> {
        self.budget.iter(states)
    }
    #[implements("FR-226-AC-13")]
    fn next_state<'state>(
        &mut self,
        states: &mut std::slice::Iter<'state, super::super::ModelSimState>,
    ) -> Result<Option<&'state super::super::ModelSimState>, Self::Stop> {
        self.inspect_state()?;
        Ok(states.next())
    }
    #[implements("FR-226-AC-13")]
    fn select(&mut self, key: &'key str) -> Result<bool, Self::Stop> {
        self.budget.insert_key(&mut self.keys, key)
    }
    #[implements("FR-226-AC-13")]
    fn contains(
        &mut self,
        state: &fsl_semantics::model::state::ModelState,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<bool, Self::Stop> {
        let mut populations = self.budget.iter(&state.populations)?;
        while let Some((candidate, objects)) = self.budget.next(&mut populations)? {
            if !self.budget.declarations_equal(candidate, population)? {
                continue;
            }
            self.budget.work(1)?;
            let mut keys = objects.keys();
            while let Some(candidate) = self.budget.next(&mut keys)? {
                if self.budget.text_order(candidate, key)? == Ordering::Equal {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        Ok(false)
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
    let mut populations = provision.iter(admitting)?;
    while let Some((_, population)) = provision.next(&mut populations)? {
        let Some(keys) = universe(system, population, provision)? else {
            continue;
        };
        let mut keys = provision.iter(keys)?;
        while let Some(key) = provision.next(&mut keys)? {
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
) -> Result<Vec<ModelInstance>, NotSimulated> {
    instances_using(
        system,
        parameter,
        &Legacy,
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
fn excluded_using<'model, P: Provision>(
    system: &'model ModelSystem<'_>,
    parameter: &EffectiveId,
    instances: &[ModelInstance],
    provision: &P,
) -> Result<Vec<String>, P::Error> {
    let mut admitted = provision.new_keys();
    let mut instances = provision.iter(instances)?;
    while let Some(instance) = provision.next(&mut instances)? {
        provision.insert_key(&mut admitted, &instance.key)?;
    }
    // Extent/conflict were already checked by the original instances query.
    let mut populations = Vec::new();
    let mut population_rows = provision.iter(&system.populations)?;
    while let Some(population) = provision.next(&mut population_rows)? {
        if overlaps(system, population, parameter, provision)? {
            let text = provision.declaration_text(&population.key)?;
            provision.push(&mut populations, (text, &population.key))?;
        }
    }
    provision.sort(&mut populations)?;
    let mut seen = provision.new_keys();
    let mut excluded = Vec::new();
    let mut populations = provision.iter(populations)?;
    while let Some((_, population)) = provision.next(&mut populations)? {
        let Some(keys) = universe(system, population, provision)? else {
            continue;
        };
        let mut keys = provision.iter(keys)?;
        while let Some(key) = provision.next(&mut keys)? {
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
) -> Result<Vec<String>, NotSimulated> {
    let instances = instances_legacy(system, parameter)?;
    excluded_using(system, parameter, &instances, &Legacy)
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
            budget.work(1)?;
            let mut declared = false;
            for candidate in fields.iter() {
                budget.work(1)?;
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
                .type_identity_with_work::<UniverseError>(type_key, &mut |units| {
                    for _ in 0..units {
                        budget.work(1)?;
                    }
                    Ok(())
                })?
                .ok_or_else(|| UniverseError::Native(extent_fault("type-fields")))?;
            let instances = instances_paid(system, effective, &budget)?;
            for instance in &instances {
                // Original bound_reference uses the declared type, not an
                // observed member type inferred from the current state.
                let reference = budget.reference(type_key, &instance.key, system)?;
                budget.push(&mut objects, reference)?;
            }
            // excluded_keys independently reuses the original instances query.
            let instances = instances_paid(system, effective, &budget)?;
            for key in excluded_using(system, effective, &instances, &budget)? {
                let reference = budget.reference(type_key, &key, system)?;
                budget.push(&mut objects, reference)?;
            }
        }
        for position in 1..objects.len() {
            let mut at = position;
            while at > 0 {
                {
                    let mut values = budget.values.borrow_mut();
                    super::object_order_admission(&objects[at - 1], &objects[at], &mut values)?;
                }
                if objects[at - 1].cmp(&objects[at]) != Ordering::Greater {
                    break;
                }
                budget.work(1)?;
                objects.swap(at - 1, at);
                at -= 1;
            }
        }
        let mut unique = Vec::new();
        for object in objects {
            if let Some(previous) = unique.last() {
                {
                    let mut values = budget.values.borrow_mut();
                    super::object_order_admission(previous, &object, &mut values)?;
                }
                if *previous == object {
                    continue;
                }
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
    fn visit(&self) -> Result<(), Self::Error>;
    fn population_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error>;
}

impl ReferenceProvision<EffectiveId> for Legacy {
    type Error = std::convert::Infallible;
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
        // The original public wrapper classifies native construction failure
        // as its existing InternalFault; no diagnostic cause is handled here.
        Ok(match system.model.object_reference(type_key, key) {
            Ok(reference) => Some(reference),
            Err(_original) => None,
        })
    }
    fn visit(&self) -> Result<(), Self::Error> {
        Ok(())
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
        let mut values = self.borrow_mut();
        system.model.declaration_key_with_work(over, &mut |units| {
            let work = values.work(units);
            values.required(work)
        })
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
    #[implements("FR-226-AC-13")]
    fn visit(&self) -> Result<(), Self::Error> {
        paid_reference_visit(self)
    }

    #[implements("FR-125-AC-9", "FR-226-AC-13")]
    fn population_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        let mut values = self.borrow_mut();
        for (left, right) in [(&left.package, &right.package), (&left.node, &right.node)] {
            let compared = values.text_comparison_work(left, right);
            values.required(compared)?;
        }
        Ok(left == right)
    }
}

/// Paid lookup in the ORIGINAL retained index, admitting each actual visit
/// and comparison. Legacy keeps its original owned query/native BTree.get.
#[implements("FR-125-AC-9", "FR-226-AC-13")]
fn identity_lookup<'index, T>(
    index: &'index std::collections::BTreeMap<(filament_exact::UniverseId, String), T>,
    universe: &filament_exact::UniverseId,
    key: &str,
    values: &RefCell<&mut Values<'_>>,
) -> Result<Option<&'index T>, ModelKeyExpansionError> {
    paid_reference_visit(values)?;
    let mut entries = index.iter();
    loop {
        paid_reference_visit(values)?;
        let Some((candidate, value)) = entries.next() else {
            return Ok(None);
        };
        match paid_identity_order(values, candidate, universe, key)? {
            Ordering::Less => {}
            Ordering::Equal => return Ok(Some(value)),
            Ordering::Greater => return Ok(None),
        }
    }
}

#[implements("FR-226-AC-13")]
fn paid_reference_visit(values: &RefCell<&mut Values<'_>>) -> Result<(), ModelKeyExpansionError> {
    let mut values = values.borrow_mut();
    let work = values.work(1);
    values.required(work)
}

#[implements("FR-226-AC-13")]
fn paid_identity_order(
    values: &RefCell<&mut Values<'_>>,
    left: &(filament_exact::UniverseId, String),
    universe: &filament_exact::UniverseId,
    key: &str,
) -> Result<Ordering, ModelKeyExpansionError> {
    let order = {
        let mut values = values.borrow_mut();
        // UniverseId::Ord delegates to these actual native root nodes.
        let order = values.node_order(left.0.root_type(), universe.root_type());
        values.required(order)?
    };
    if order != Ordering::Equal {
        return Ok(order);
    }
    text_order_using(&left.1, key, &mut |units| {
        let mut values = values.borrow_mut();
        let work = values.work(u64::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?);
        values.required(work)
    })
}

/// The original byte-order loop, also used by Paid's native universe sorting.
#[implements("FR-226-AC-13")]
fn text_order_using<E>(
    left: &str,
    right: &str,
    work: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Ordering, E> {
    for index in 0..left.len().min(right.len()) {
        work(1)?;
        let order = left.as_bytes()[index].cmp(&right.as_bytes()[index]);
        if order != Ordering::Equal {
            return Ok(order);
        }
    }
    work(1)?;
    Ok(left.len().cmp(&right.len()))
}
