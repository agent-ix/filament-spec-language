// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local ownership operations of the original state observer.

use ix_trace_rs::implements;

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{
    EffectiveId, FieldValue, ObjectReference, UniverseId, Value, ValueFundingRequest,
};
use fsl_foundation::budget::{admit_effective_copy_work, DiagnosticPreparationBudget};

use super::super::extents::RelationshipExtents;
use super::super::helpers::{
    object_reference_with_universe, object_reference_with_universe_with_budget,
};
use super::super::{AdmissionFailure, ObservationPreparationError};
use crate::model::clock_reference::DeclaredClockPlaces;
use crate::model::footprint::FootprintBudget;
use crate::model::key::PopulationKey;
use crate::model::normalize::ObjectUniverse;
use crate::model::object_environment::ObjectEnvironment;
use filament_checked::key::DeclarationKey;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::relationship_extent::{RelationshipExtent, RelationshipInstance};

fn key_population_map<T>(values: BTreeMap<String, T>) -> BTreeMap<PopulationKey, T> {
    values
        .into_iter()
        .map(|(key, value)| (PopulationKey::decode(key), value))
        .collect()
}

/// This is an implementation policy of ONE original observer, not an admission
/// owner or an alternative observation. Only Caller lends the real request.
pub(in crate::model::observation) trait Provision {
    type Error: From<AdmissionFailure>;

    fn units(&mut self, amount: u64) -> Result<(), Self::Error>;
    #[implements("FR-226-AC-13")]
    fn step(&mut self) -> Result<(), Self::Error> {
        self.units(1)
    }
    fn new_universe(
        &mut self,
        universe: &ObjectUniverse,
        invariant: &'static str,
    ) -> Result<UniverseId, Self::Error>;
    fn clock_references<'a>(
        &mut self,
        values: impl IntoIterator<Item = &'a Value>,
    ) -> Result<Vec<&'a ObjectReference>, Self::Error>;
    fn list<T>(&mut self, length: usize) -> Result<Vec<T>, Self::Error>;
    fn slot<T>(&mut self, target: &mut Vec<T>) -> Result<(), Self::Error>;
    fn entry(&mut self) -> Result<(), Self::Error>;
    fn is_object_type(
        &mut self,
        types: &TypeEnvironment,
        identity: &EffectiveId,
    ) -> Result<bool, Self::Error>;
    fn clock_contains(
        &mut self,
        places: &DeclaredClockPlaces,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &TypeEnvironment,
    ) -> Result<bool, Self::Error>;
    fn closure(
        &mut self,
        types: &TypeEnvironment,
        objects: Vec<(ObjectReference, Vec<(&str, FieldValue)>)>,
        tolerated: &[ObjectReference],
    ) -> Result<ObjectClosure, Self::Error>;
    fn environment(
        &mut self,
        closure: ObjectClosure,
        extents: RelationshipExtents,
        sizes: BTreeMap<String, u64>,
        members: BTreeMap<String, Vec<ObjectReference>>,
        completeness: BTreeMap<String, bool>,
    ) -> Result<ObjectEnvironment, Self::Error>;
    fn text(&mut self, text: &str) -> Result<String, Self::Error>;
    fn value(&mut self, value: &Value) -> Result<Value, Self::Error>;
    fn effective(&mut self, value: &EffectiveId) -> Result<EffectiveId, Self::Error>;
    fn universe(&mut self, value: &UniverseId) -> Result<UniverseId, Self::Error>;
    fn reference(&mut self, value: &ObjectReference) -> Result<ObjectReference, Self::Error>;
    fn object_reference(
        &mut self,
        identity: EffectiveId,
        key: &str,
        universe: UniverseId,
    ) -> Result<ObjectReference, Self::Error>;
    fn text_match(&mut self, left: &str, right: &str) -> Result<(), Self::Error>;
    fn effective_match(
        &mut self,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<(), Self::Error>;
    fn reference_match(
        &mut self,
        left: &ObjectReference,
        right: &ObjectReference,
    ) -> Result<(), Self::Error>;

    #[implements("FR-226-AC-13")]

    fn extents(
        &mut self,
        supplied: &[RelationshipExtent<DeclarationKey>],
    ) -> Result<Vec<RelationshipExtent<DeclarationKey>>, Self::Error> {
        let mut extents = Vec::new();
        self.step()?;
        for extent in supplied {
            self.step()?;
            self.slot(&mut extents)?;
            let relationship = self.key(&extent.relationship)?;
            let mut instances = Vec::new();
            self.step()?;
            for instance in &extent.instances {
                self.step()?;
                self.slot(&mut instances)?;
                let source = self.reference(&instance.source)?;
                let target = self.reference(&instance.target)?;
                instances.push(RelationshipInstance {
                    source,
                    target,
                    positions: instance.positions,
                });
            }
            extents.push(RelationshipExtent {
                relationship,
                complete: extent.complete,
                instances,
            });
        }
        Ok(extents)
    }

    #[implements("FR-226-AC-13")]

    fn sort_keyed<T>(
        &mut self,
        values: &mut [T],
        key: impl Fn(&T) -> &DeclarationKey,
    ) -> Result<(), Self::Error> {
        // Paid stable insertion ordering: before each ORIGINAL key cmp and
        // before each move. No opaque sort allocation or comparator replica.
        for end in 1..values.len() {
            self.step()?;
            let mut at = end;
            while at != 0 {
                self.step()?;
                self.key_match(key(&values[at - 1]), key(&values[at]))?;
                if key(&values[at - 1]).cmp(key(&values[at])) != std::cmp::Ordering::Greater {
                    break;
                }
                self.step()?;
                values.swap(at - 1, at);
                at -= 1;
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]

    fn key(&mut self, key: &DeclarationKey) -> Result<DeclarationKey, Self::Error> {
        Ok(DeclarationKey {
            package: self.text(&key.package)?,
            node: self.text(&key.node)?,
        })
    }

    #[implements("FR-226-AC-13")]

    fn key_match(
        &mut self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        self.text_match(&left.package, &right.package)?;
        self.text_match(&left.node, &right.node)
    }

    #[implements("FR-226-AC-13")]

    fn string_map<V>(&mut self, map: &BTreeMap<String, V>, key: &str) -> Result<(), Self::Error> {
        self.step()?;
        for held in map.keys() {
            self.step()?;
            self.text_match(held, key)?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]

    fn string_entry<V>(&mut self, map: &BTreeMap<String, V>, key: &str) -> Result<(), Self::Error> {
        self.string_map(map, key)?;
        if !map.contains_key(key) {
            self.entry()?;
        }
        self.string_map(map, key)
    }

    #[implements("FR-226-AC-13")]

    fn key_map<V>(
        &mut self,
        map: &BTreeMap<DeclarationKey, V>,
        key: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        self.step()?;
        for held in map.keys() {
            self.step()?;
            self.key_match(held, key)?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]

    fn effective_map<V>(
        &mut self,
        map: &BTreeMap<EffectiveId, V>,
        key: &EffectiveId,
    ) -> Result<(), Self::Error> {
        self.step()?;
        for held in map.keys() {
            self.step()?;
            self.effective_match(held, key)?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]

    fn reference_set(
        &mut self,
        set: &BTreeSet<ObjectReference>,
        key: &ObjectReference,
    ) -> Result<(), Self::Error> {
        self.step()?;
        for held in set {
            self.step()?;
            self.reference_match(held, key)?;
        }
        Ok(())
    }
}

pub(in crate::model::observation) struct Legacy;

impl Provision for Legacy {
    type Error = AdmissionFailure;
    fn is_object_type(
        &mut self,
        types: &TypeEnvironment,
        identity: &EffectiveId,
    ) -> Result<bool, Self::Error> {
        Ok(types.object_type(identity.clone()).is_some())
    }
    #[implements("FR-226-AC-13")]
    fn sort_keyed<T>(
        &mut self,
        values: &mut [T],
        key: impl Fn(&T) -> &DeclarationKey,
    ) -> Result<(), Self::Error> {
        values.sort_by(|left, right| key(left).cmp(key(right)));
        Ok(())
    }
    fn clock_contains(
        &mut self,
        places: &DeclaredClockPlaces,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &TypeEnvironment,
    ) -> Result<bool, Self::Error> {
        Ok(places.contains(reference, owner, types))
    }
    #[implements("FR-120-AC-29")]
    fn closure(
        &mut self,
        types: &TypeEnvironment,
        objects: Vec<(ObjectReference, Vec<(&str, FieldValue)>)>,
        tolerated: &[ObjectReference],
    ) -> Result<ObjectClosure, Self::Error> {
        ObjectClosure::new(types, objects, tolerated)
            .map_err(super::super::document::map_environment_refusal)
    }
    fn environment(
        &mut self,
        closure: ObjectClosure,
        extents: RelationshipExtents,
        sizes: BTreeMap<String, u64>,
        members: BTreeMap<String, Vec<ObjectReference>>,
        completeness: BTreeMap<String, bool>,
    ) -> Result<ObjectEnvironment, Self::Error> {
        Ok(ObjectEnvironment::new(closure)
            .with_extents(extents)
            .with_population_sizes(key_population_map(sizes))
            .with_population_members(key_population_map(members))
            .with_population_completeness(key_population_map(completeness)))
    }
    fn clock_references<'a>(
        &mut self,
        values: impl IntoIterator<Item = &'a Value>,
    ) -> Result<Vec<&'a ObjectReference>, Self::Error> {
        Ok(crate::model::clock_reference::references_in(values))
    }
    fn units(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    fn new_universe(
        &mut self,
        universe: &ObjectUniverse,
        invariant: &'static str,
    ) -> Result<UniverseId, Self::Error> {
        Ok(universe
            .identity()
            .map_err(|_| super::super::fault(invariant))?
            .clone())
    }
    fn list<T>(&mut self, length: usize) -> Result<Vec<T>, Self::Error> {
        Ok(Vec::with_capacity(length))
    }
    fn slot<T>(&mut self, _: &mut Vec<T>) -> Result<(), Self::Error> {
        Ok(())
    }
    fn entry(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        Ok(value.to_owned())
    }
    fn value(&mut self, value: &Value) -> Result<Value, Self::Error> {
        Ok(value.clone())
    }
    fn effective(&mut self, value: &EffectiveId) -> Result<EffectiveId, Self::Error> {
        Ok(value.clone())
    }
    fn universe(&mut self, value: &UniverseId) -> Result<UniverseId, Self::Error> {
        Ok(value.clone())
    }
    fn reference(&mut self, value: &ObjectReference) -> Result<ObjectReference, Self::Error> {
        Ok(value.clone())
    }
    fn object_reference(
        &mut self,
        identity: EffectiveId,
        key: &str,
        universe: UniverseId,
    ) -> Result<ObjectReference, Self::Error> {
        object_reference_with_universe(identity, key, universe)
    }
    fn text_match(&mut self, _: &str, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn effective_match(&mut self, _: &EffectiveId, _: &EffectiveId) -> Result<(), Self::Error> {
        Ok(())
    }
    fn reference_match(
        &mut self,
        _: &ObjectReference,
        _: &ObjectReference,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
}

pub(in crate::model::observation) struct Caller<'a, B: ?Sized> {
    pub(in crate::model::observation) budget: &'a mut B,
}

type Error = ObservationPreparationError;

impl<B: DiagnosticPreparationBudget + FootprintBudget + ?Sized> Caller<'_, B> {
    /// Forward actual native units: physical reserve is permission only;
    /// initialized payload excludes existing/moved children and native slots.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn closure_request(&mut self, request: ValueFundingRequest) -> Result<(), Error> {
        fsl_foundation::budget::admit_value_funding_request(
            request,
            self.budget,
            &mut || Error::Denied,
            &mut || Error::SizeOverflow,
        )
    }

    #[implements("FR-226-AC-13")]
    fn work(&mut self, amount: usize) -> Result<(), Error> {
        let amount = u64::try_from(amount).map_err(|_| Error::SizeOverflow)?;
        self.budget.work(amount).map_err(|_| Error::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn storage(&mut self, amount: usize) -> Result<(), Error> {
        self.budget.reserve(amount).map_err(|_| Error::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn effective_work(&mut self, value: &EffectiveId) -> Result<(), Error> {
        self.step()?;
        for part in value.owner_chain() {
            self.step()?;
            self.work(part.package().len())?;
            self.work(part.node().len())?;
        }
        Ok(())
    }
}

impl<B: DiagnosticPreparationBudget + FootprintBudget + ?Sized> Provision for Caller<'_, B> {
    type Error = Error;
    #[implements("FR-226-AC-13")]
    fn is_object_type(
        &mut self,
        types: &TypeEnvironment,
        identity: &EffectiveId,
    ) -> Result<bool, Error> {
        self.step()?;
        let mut declarations = types.object_types();
        loop {
            self.step()?;
            let Some(declaration) = declarations.next() else {
                break;
            };
            self.effective_match(declaration.key_ref(), identity)?;
        }
        Ok(types.object_type_ref(identity).is_some())
    }
    #[implements("FR-226-AC-13")]
    fn clock_contains(
        &mut self,
        places: &DeclaredClockPlaces,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &TypeEnvironment,
    ) -> Result<bool, Error> {
        places.contains_with_budget(reference, owner, types, self.budget)
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn closure(
        &mut self,
        types: &TypeEnvironment,
        objects: Vec<(ObjectReference, Vec<(&str, FieldValue)>)>,
        tolerated: &[ObjectReference],
    ) -> Result<ObjectClosure, Self::Error> {
        ObjectClosure::new_with_funding(types, objects, tolerated, &mut |request| {
            self.closure_request(request)
        })
        .map_err(Error::from)
    }
    #[implements("FR-226-AC-13")]
    fn environment(
        &mut self,
        closure: ObjectClosure,
        extents: RelationshipExtents,
        sizes: BTreeMap<String, u64>,
        members: BTreeMap<String, Vec<ObjectReference>>,
        completeness: BTreeMap<String, bool>,
    ) -> Result<ObjectEnvironment, Error> {
        ObjectEnvironment::new_with_budget(closure, self.budget)
            .and_then(|environment| environment.with_extents_with_budget(extents, self.budget))
            .and_then(|environment| {
                environment
                    .with_population_sizes_with_budget(key_population_map(sizes), self.budget)
            })
            .and_then(|environment| {
                environment
                    .with_population_members_with_budget(key_population_map(members), self.budget)
            })
            .and_then(|environment| {
                environment.with_population_completeness_with_budget(
                    key_population_map(completeness),
                    self.budget,
                )
            })
            .map_err(|_| Error::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn clock_references<'a>(
        &mut self,
        values: impl IntoIterator<Item = &'a Value>,
    ) -> Result<Vec<&'a ObjectReference>, Error> {
        crate::model::clock_reference::references_in_with_budget(values, self.budget)
    }
    #[implements("FR-226-AC-13")]
    fn units(&mut self, amount: u64) -> Result<(), Error> {
        self.budget.work(amount).map_err(|_| Error::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn new_universe(
        &mut self,
        universe: &ObjectUniverse,
        invariant: &'static str,
    ) -> Result<UniverseId, Error> {
        use filament_exact::{InvalidNodeKey, NodeKeyConstructionError};
        self.step()?;
        let view = universe
            .identity_view()
            .map_err(|_| Error::Native(super::super::fault(invariant)))?;
        let node = view.try_to_node_key_prepared_with(
            self.budget,
            &mut |original| match original {
                NodeKeyConstructionError::Policy(_) => Error::Denied,
                NodeKeyConstructionError::Construction(InvalidNodeKey::Allocation {
                    requested,
                }) => Error::Allocation { requested },
                NodeKeyConstructionError::Construction(_) => {
                    Error::Native(super::super::fault(invariant))
                }
            },
            &mut || Error::SizeOverflow,
        )?;
        // The already admitted first NodeKey holder MOVES into the original
        // UniverseId Box; it is not a second initialized handle/reference.
        self.budget
            .permit_allocation(std::mem::size_of::<filament_exact::NodeKey>())
            .map_err(|_| Error::Denied)?;
        Ok(UniverseId::new(node))
    }
    #[implements("FR-226-AC-13")]
    fn list<T>(&mut self, length: usize) -> Result<Vec<T>, Error> {
        let requested = length
            .checked_mul(std::mem::size_of::<T>())
            .ok_or(Error::SizeOverflow)?;
        let mut values = Vec::new();
        if requested != 0 {
            self.budget
                .permit_allocation(requested)
                .map_err(|_| Error::Denied)?;
            values
                .try_reserve_exact(length)
                .map_err(|_| Error::Allocation { requested })?;
        }
        // Capacity permission does not initialize any retained slot. Each
        // actual push owes the separate logical slot admitted by slot().
        Ok(values)
    }
    #[implements("FR-226-AC-13")]
    fn slot<T>(&mut self, target: &mut Vec<T>) -> Result<(), Error> {
        // Logical ownership is initialized length, including spare-capacity
        // pushes. Physical requested bytes are permission, not retained debit.
        self.storage(std::mem::size_of::<T>())?;
        if target.len() == target.capacity() {
            let requested = target
                .len()
                .checked_add(1)
                .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
                .ok_or(Error::SizeOverflow)?;
            self.budget
                .permit_allocation(requested)
                .map_err(|_| Error::Denied)?;
            target
                .try_reserve_exact(1)
                .map_err(|_| Error::Allocation { requested })?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn entry(&mut self) -> Result<(), Error> {
        self.storage(256)
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, value: &str) -> Result<String, Error> {
        self.work(value.len())?;
        self.storage(value.len())?;
        self.budget
            .permit_allocation(value.len())
            .map_err(|_| Error::Denied)?;
        let mut result = String::new();
        result
            .try_reserve_exact(value.len())
            .map_err(|_| Error::Allocation {
                requested: value.len(),
            })?;
        result.push_str(value);
        Ok(result)
    }
    #[implements("FR-226-AC-13")]
    fn value(&mut self, value: &Value) -> Result<Value, Error> {
        self.budget
            .retain_value_input(value)
            .map_err(|_| Error::Denied)?;
        Ok(value.clone())
    }
    #[implements("FR-226-AC-13")]
    fn effective(&mut self, value: &EffectiveId) -> Result<EffectiveId, Error> {
        self.budget
            .retain_effective_input(value)
            .map_err(|_| Error::Denied)?;
        // Same original whole-copy work schedule, with logical ownership
        // already admitted. Clone keeps its original native allocator contract.
        admit_effective_copy_work(value, self.budget, &mut || Error::Denied, &mut || {
            Error::SizeOverflow
        })?;
        Ok(value.clone())
    }
    #[implements("FR-226-AC-13")]
    fn universe(&mut self, value: &UniverseId) -> Result<UniverseId, Error> {
        self.budget
            .retain_node_input(value.root_type())
            .map_err(|_| Error::Denied)?;
        self.storage(8)?;
        self.step()?;
        Ok(value.clone())
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self, value: &ObjectReference) -> Result<ObjectReference, Error> {
        self.budget
            .retain_reference_input(value)
            .map_err(|_| Error::Denied)?;
        Ok(value.clone())
    }
    #[implements("FR-226-AC-13")]
    fn object_reference(
        &mut self,
        identity: EffectiveId,
        key: &str,
        universe: UniverseId,
    ) -> Result<ObjectReference, Error> {
        object_reference_with_universe_with_budget(identity, key, universe, self.budget)
    }
    #[implements("FR-226-AC-13")]
    fn text_match(&mut self, left: &str, right: &str) -> Result<(), Error> {
        self.step()?;
        self.work(left.len())?;
        self.work(right.len())
    }
    #[implements("FR-226-AC-13")]
    fn effective_match(&mut self, left: &EffectiveId, right: &EffectiveId) -> Result<(), Error> {
        self.effective_work(left)?;
        self.effective_work(right)
    }
    #[implements("FR-226-AC-13")]
    fn reference_match(
        &mut self,
        left: &ObjectReference,
        right: &ObjectReference,
    ) -> Result<(), Error> {
        self.budget
            .admit_node_comparisons(left.universe().root_type(), right.universe().root_type(), 1)
            .map_err(|_| Error::Denied)?;
        self.effective_match(left.object_type(), right.object_type())?;
        self.text_match(left.object().as_str(), right.object().as_str())
    }
}
