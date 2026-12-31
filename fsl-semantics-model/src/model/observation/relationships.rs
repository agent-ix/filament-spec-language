// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106's `relationships` member: the read of a snapshot's entries, the
//! checks 6.6 to 6.9 over them, the instance ends checks 7 and 8 decide, and
//! the hand-off of the admitted entries to the extent store (FR-364).
//!
//! A defect in the shape of an entry or an instance is kept with the entry
//! at read and refused when the check walk reaches it, so an earlier object's
//! defect (checks 6.1 to 6.5) is reported before a later entry's, as FR-106's
//! walk order says.

use super::{admission_record, AdmissionRecordExt};
use ix_trace_rs::implements;
use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::mem::size_of;
use std::sync::Arc;

use filament_exact::{
    Bounds, EffectiveId, ObjectReference, PopulationId, Stop, StorageBudget, UniverseId,
};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::relationship_extent::{
    EndSide, NavigationRelationship, PopulationEntry, PopulationEnumerator, RelationshipEnd,
    RelationshipExtent, RelationshipInstance, RelationshipPositions,
};
use fsl_foundation::diagnostic::Code;

use super::document::{find_declaration, RawPopulation};
use super::extents::{
    build_population_rows, end_name, PopulationEnumerationFailure, RelationshipExtents,
};
use super::helpers::object_reference;
use super::tree::{Json, Object};
use super::{
    fault, incomplete, refuse, AdmissionFailure, AdmissionRecord, LinkDifference, ModelView,
    PopulationKey, ReadSteps, SelectedObject,
};
use crate::model::domain_package::DomainPackageRecord;
use crate::model::state::StateField;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::OperationEffect;

// ---------------------------------------------------------------------------
// The read
// ---------------------------------------------------------------------------

/// One end of a snapshot instance: `{"population": ..., "key": ...}`.
pub(super) type RawEnd = SelectedObject;

/// One instance of an entry, or the defect in its shape.
#[derive(Clone, Debug)]
pub(super) struct RawInstance {
    source: RawEnd,
    target: RawEnd,
    positions: RelationshipPositions,
}

/// One entry of a snapshot's `relationships` member that has the three
/// members of FR-106 in their kinds.
#[derive(Clone, Debug)]
pub(super) struct RawRelationship {
    relationship: String,
    complete: bool,
    instances: Vec<Result<RawInstance, AdmissionRecord>>,
}

/// One entry, or the shape defect check 6.6 refuses it for.
#[derive(Clone, Debug)]
pub(super) struct RawEntry(Result<RawRelationship, AdmissionRecord>);

/// A member the entry names, converted once at read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum EntryMember {
    Relationship,
    Complete,
    Instances,
}

impl EntryMember {
    const ALL: [Self; 3] = [Self::Relationship, Self::Complete, Self::Instances];

    #[ix_trace_rs::string_edge]
    fn read(name: &str) -> Option<Self> {
        match name {
            "relationship" => Some(Self::Relationship),
            "complete" => Some(Self::Complete),
            "instances" => Some(Self::Instances),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Relationship => "relationship",
            Self::Complete => "complete",
            Self::Instances => "instances",
        }
    }
}

/// A member of an instance, converted once at read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InstanceMember {
    Source,
    Target,
    Positions,
}

impl InstanceMember {
    const ALL: [Self; 2] = [Self::Source, Self::Target];

    #[ix_trace_rs::string_edge]
    fn read(name: &str) -> Option<Self> {
        match name {
            "source" => Some(Self::Source),
            "target" => Some(Self::Target),
            "positions" => Some(Self::Positions),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Target => "target",
            Self::Positions => "positions",
        }
    }
}

/// A member of an end, converted once at read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum EndMember {
    Population,
    Key,
}

impl EndMember {
    const ALL: [Self; 2] = [Self::Population, Self::Key];

    #[ix_trace_rs::string_edge]
    fn read(name: &str) -> Option<Self> {
        match name {
            "population" => Some(Self::Population),
            "key" => Some(Self::Key),
            _ => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Population => "population",
            Self::Key => "key",
        }
    }
}

fn defect(cause: &'static str, member: &'static str) -> AdmissionRecord {
    admission_record(Code::InvalidRuntimeInput, cause).with("member", member)
}

/// Reads a snapshot's optional `relationships` member, charging one value per
/// instance against `observation.values`.
///
/// # Errors
///
/// A limit refusal, or a `relationships` member that is not an array.
pub(super) fn read_relationships(
    object: Object<'_>,
    meter: &mut ReadSteps,
) -> Result<Vec<RawEntry>, AdmissionFailure> {
    let Some(member) = object.member("relationships") else {
        return Ok(Vec::new());
    };
    let items = member.as_array().ok_or_else(|| {
        refuse(
            admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                .with("field", "relationships"),
        )
    })?;
    let mut entries = Vec::with_capacity(items.len());
    for item in items {
        entries.push(read_entry(item, meter)?);
    }
    Ok(entries)
}

fn read_entry(item: Json<'_>, meter: &mut ReadSteps) -> Result<RawEntry, AdmissionFailure> {
    let Some(entry) = item.as_object() else {
        return Ok(RawEntry(Err(admission_record(
            Code::InvalidRuntimeInput,
            "wrong-value-kind",
        )
        .with("field", "relationships"))));
    };
    for member in EntryMember::ALL {
        if !entry.contains_key(member.name()) {
            return Ok(RawEntry(Err(defect("missing-member", member.name()))));
        }
    }
    for (name, _) in entry.iter() {
        if EntryMember::read(name).is_none() {
            return Ok(RawEntry(Err(admission_record(
                Code::InvalidRuntimeInput,
                "unknown-member",
            )
            .with("member", name))));
        }
    }
    let relationship = entry
        .member(EntryMember::Relationship.name())
        .and_then(Json::as_str);
    let complete = entry
        .member(EntryMember::Complete.name())
        .and_then(Json::as_bool);
    let instances = entry
        .member(EntryMember::Instances.name())
        .and_then(Json::as_array);
    let present = [
        (EntryMember::Relationship, relationship.is_some()),
        (EntryMember::Complete, complete.is_some()),
        (EntryMember::Instances, instances.is_some()),
    ];
    let (Some(relationship), Some(complete), Some(instances)) = (relationship, complete, instances)
    else {
        let wrong = present
            .into_iter()
            .find_map(|(member, ok)| (!ok).then_some(member))
            .map_or("relationship", EntryMember::name);
        let mut record = defect("wrong-value-kind", wrong);
        if let Some(name) = entry
            .member(EntryMember::Relationship.name())
            .and_then(Json::as_str)
        {
            record = record.with("relationship", name);
        }
        return Ok(RawEntry(Err(record)));
    };
    let mut read = Vec::with_capacity(instances.len());
    for instance in instances {
        meter.value()?;
        read.push(read_instance(instance));
    }
    Ok(RawEntry(Ok(RawRelationship {
        relationship: relationship.to_owned(),
        complete,
        instances: read,
    })))
}

fn read_instance(value: Json<'_>) -> Result<RawInstance, AdmissionRecord> {
    let Some(instance) = value.as_object() else {
        return Err(admission_record(
            Code::InvalidRuntimeInput,
            "wrong-value-kind",
        ));
    };
    for member in InstanceMember::ALL {
        if !instance.contains_key(member.name()) {
            return Err(defect("missing-member", member.name()));
        }
    }
    for (name, _) in instance.iter() {
        if InstanceMember::read(name).is_none() {
            return Err(
                admission_record(Code::InvalidRuntimeInput, "unknown-member").with("member", name),
            );
        }
    }
    let end = |member: InstanceMember| {
        let value = instance
            .member(member.name())
            .ok_or_else(|| defect("missing-member", member.name()))?;
        read_end(value).map_err(|record| record.with("end", member.name()))
    };
    Ok(RawInstance {
        source: end(InstanceMember::Source)?,
        target: end(InstanceMember::Target)?,
        positions: read_positions(instance.member(InstanceMember::Positions.name()))?,
    })
}

#[ix_trace_rs::string_edge]
fn read_positions(value: Option<Json<'_>>) -> Result<RelationshipPositions, AdmissionRecord> {
    let Some(value) = value else {
        return Ok(RelationshipPositions::default());
    };
    let Some(object) = value.as_object() else {
        return Err(defect("wrong-value-kind", "positions").with("member", "positions"));
    };
    let mut positions = RelationshipPositions::default();
    for (name, value) in object.iter() {
        match name {
            "source" | "target" => {
                let text = value.as_str().ok_or_else(|| {
                    defect("wrong-value-kind", "positions")
                        .with("member", format!("positions.{name}"))
                })?;
                let position = text
                    .parse::<u64>()
                    .ok()
                    .filter(|parsed| parsed.to_string() == text)
                    .ok_or_else(|| {
                        defect("invalid-value", "positions")
                            .with("member", format!("positions.{name}"))
                    })?;
                if name == "source" {
                    positions.source = Some(position);
                } else {
                    positions.target = Some(position);
                }
            }
            _ => {
                return Err(
                    admission_record(Code::InvalidRuntimeInput, "unknown-member")
                        .with("member", format!("positions.{name}")),
                )
            }
        }
    }
    Ok(positions)
}

fn read_end(value: Json<'_>) -> Result<RawEnd, AdmissionRecord> {
    let Some(end) = value.as_object() else {
        return Err(admission_record(
            Code::InvalidRuntimeInput,
            "wrong-value-kind",
        ));
    };
    for member in EndMember::ALL {
        if !end.contains_key(member.name()) {
            return Err(defect("missing-member", member.name()));
        }
    }
    for (name, _) in end.iter() {
        if EndMember::read(name).is_none() {
            return Err(
                admission_record(Code::InvalidRuntimeInput, "unknown-member").with("member", name),
            );
        }
    }
    let text = |member: EndMember| {
        end.member(member.name())
            .and_then(Json::as_str)
            .map(str::to_owned)
            .ok_or_else(|| defect("wrong-value-kind", member.name()))
    };
    Ok(SelectedObject {
        population: PopulationKey::decode(text(EndMember::Population)?),
        key: text(EndMember::Key)?,
    })
}

// ---------------------------------------------------------------------------
// The model's facts
// ---------------------------------------------------------------------------

/// A population declaration of the package, as the manifest reads it.
#[derive(Clone, Debug)]
pub(super) struct PopulationDeclaration {
    key: DeclarationKey,
    covered: Vec<EffectiveId>,
    member_types: Vec<(EffectiveId, UniverseId)>,
}

/// The original prepared observation facts, including its exact native
/// universe roots. Fields and construction remain private to this owner.
///
/// A caller may keep the product returned by the paid observer by move so
/// its observation and these original facts share their actual native keys.
/// Equal declarations or a reconstructed table are not ownership evidence.
#[derive(Clone, Debug)]
pub struct ModelFacts {
    navigation: Vec<NavigationRelationship<DeclarationKey>>,
    populations: Vec<PopulationDeclaration>,
    object_types: BTreeMap<DeclarationKey, ObjectObservationFacts>,
    static_rows: Arc<Vec<PopulationEntry<DeclarationKey>>>,
}

/// The resolved object-type metadata an observation reuses for every state.
#[derive(Clone, Debug)]
pub(super) struct ObjectObservationFacts {
    pub(super) effective: EffectiveId,
    pub(super) universe: UniverseId,
    pub(super) fields: Arc<Vec<StateField>>,
}

/// The navigation relationships (both ends object types of the model) and the
/// population declarations of every admitted domain package, with each
/// object type's fields read from the views.
#[implements("FR-120-AC-29")]
pub(super) fn model_facts(
    views: &[ModelView],
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelFacts, AdmissionFailure> {
    model_facts_from(
        views,
        types,
        &mut |key| {
            super::state_fields(views, types, key, bounds, storage)
                .map(|fields| fields.map(Arc::new))
        },
        bounds,
        storage,
    )
}

/// [`model_facts`] with each object type's fields shared from `owner`'s
/// prepared field cache.
#[implements("FR-120-AC-29")]
pub(super) fn model_facts_for_state(
    owner: &crate::model::state::StateModel,
    views: &[ModelView],
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelFacts, AdmissionFailure> {
    model_facts_from(
        views,
        types,
        &mut |key| owner.fields_shared(key, bounds, storage),
        bounds,
        storage,
    )
}

type FieldsOf<'f> =
    dyn FnMut(&DeclarationKey) -> Result<Option<Arc<Vec<StateField>>>, AdmissionFailure> + 'f;

/// The identity of an admitted universe: a universe normalization
/// admitted always names one, so a missing or malformed root is a fault.
fn universe_identity(
    universe: &crate::model::normalize::ObjectUniverse,
    invariant: &'static str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UniverseId, AdmissionFailure> {
    use crate::model::normalize::UniverseIdentityError;
    universe
        .identity(bounds, storage)
        .map_err(|error| match error {
            UniverseIdentityError::Stopped(stop) => AdmissionFailure::Stopped(stop),
            UniverseIdentityError::NoRootType | UniverseIdentityError::Key(_) => fault(invariant),
        })
}

#[implements("FR-120-AC-29")]
fn model_facts_from(
    views: &[ModelView],
    types: &TypeEnvironment,
    fields: &mut FieldsOf<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelFacts, AdmissionFailure> {
    let mut navigation = Vec::new();
    let mut populations = Vec::new();
    for view in views {
        bounds.poll()?;
        let identities = view.view.type_identities();
        let object = |key: &DeclarationKey| -> Option<EffectiveId> {
            identities
                .get(key)
                .filter(|id| types.object_type_ref(id).is_some())
                .cloned()
        };
        for record in &view.view.domain_package().records {
            bounds.poll()?;
            match record {
                DomainPackageRecord::Relationship(relationship) => {
                    let (Some(source), Some(target)) = (
                        object(&relationship.source.type_identity),
                        object(&relationship.target.type_identity),
                    ) else {
                        continue;
                    };
                    // An end that declares no multiplicity declares no
                    // `unique: false`, so it is unique (FR-364 condition 4).
                    let end =
                        |end: &crate::model::domain_package::RelationshipEnd,
                         object_type: EffectiveId| RelationshipEnd {
                            object_type,
                            unique: end.multiplicity.is_none_or(|bound| bound.unique),
                            ordered: end.multiplicity.is_some_and(|bound| bound.ordered),
                            multi_valued: end
                                .multiplicity
                                .is_some_and(|bound| bound.upper.is_none_or(|upper| upper > 1)),
                        };
                    navigation.push(NavigationRelationship {
                        key: relationship.key.clone(),
                        source: end(&relationship.source, source),
                        target: end(&relationship.target, target),
                    });
                }
                DomainPackageRecord::Population(population) => {
                    let mut member_types = Vec::new();
                    let mut covered = Vec::new();
                    for member in &population.member_types {
                        bounds.poll()?;
                        let Some(effective) = identities.get(member) else {
                            continue;
                        };
                        covered.push(effective.clone());
                        let Some(universe) = view.view.object_universe_of(member) else {
                            continue;
                        };
                        let universe = universe_identity(
                            universe,
                            "population-member-universe-identity",
                            bounds,
                            storage,
                        )?;
                        member_types.push((effective.clone(), universe));
                    }
                    populations.push(PopulationDeclaration {
                        key: population.key.clone(),
                        covered,
                        member_types,
                    });
                }
                _ => {}
            }
        }
    }
    populations.sort_by(|left, right| left.key.cmp(&right.key));
    let mut object_types = BTreeMap::new();
    for view in views {
        for (key, effective) in view.view.type_identities() {
            bounds.poll()?;
            let Some(universe) = view.view.object_universe_of(key) else {
                continue;
            };
            let fields =
                fields(key)?.ok_or_else(|| fault("state-object-type-has-no-checked-attributes"))?;
            let universe =
                universe_identity(universe, "object-universe-unresolved", bounds, storage)?;
            object_types.insert(
                key.clone(),
                ObjectObservationFacts {
                    effective: effective.clone(),
                    universe,
                    fields,
                },
            );
        }
    }
    let completeness = BTreeMap::new();
    let mut enumerator = PackagePopulations {
        rows: populations.iter(),
        completeness: &completeness,
        bounds,
        storage,
    };
    let static_rows =
        build_population_rows(types, &mut enumerator, populations.len(), bounds, storage)?;
    Ok(ModelFacts {
        navigation,
        populations,
        object_types,
        static_rows,
    })
}

impl ModelFacts {
    /// Lend the native universe nodes of this exact original facts product.
    ///
    /// Work precedes acquiring each original iterator and every `next`,
    /// including exhaustion. This performs no lookup, comparison, clone,
    /// initialization, root admission or SDK closure traversal. The caller
    /// funds any new root-reference slots before retaining these borrows.
    ///
    /// Object facts provide the exact universes copied into observation
    /// self-references. Population member universes also remain original
    /// inputs of the manifest/catalog built from this same facts product.
    /// Existing field products keep their own separately visited Arc roots.
    ///
    /// # Errors
    /// Returns the first original callback error without another traversal.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn try_for_each_node_with_work<'facts, E>(
        &'facts self,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        visit: &mut impl FnMut(&'facts filament_exact::NodeKey) -> Result<(), E>,
    ) -> Result<(), E> {
        work(1)?;
        let mut objects = self.object_types.values();
        loop {
            work(1)?;
            let Some(object) = objects.next() else { break };
            visit(object.universe.root_type())?;
        }
        work(1)?;
        let mut populations = self.populations.iter();
        loop {
            work(1)?;
            let Some(population) = populations.next() else {
                return Ok(());
            };
            work(1)?;
            let mut members = population.member_types.iter();
            loop {
                work(1)?;
                let Some((_, universe)) = members.next() else {
                    break;
                };
                visit(universe.root_type())?;
            }
        }
    }

    pub(super) fn object_type(&self, key: &DeclarationKey) -> Option<&ObjectObservationFacts> {
        self.object_types.get(key)
    }

    pub(super) fn population_identities(&self) -> impl Iterator<Item = &str> {
        self.populations
            .iter()
            .map(|population| population.key.node.as_str())
    }

    pub(in crate::model) fn population_provenance(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<crate::model::object_environment::PopulationProvenance>, AdmissionFailure> {
        self.populations
            .iter()
            .map(|population| {
                let node =
                    crate::model::key::population_node_key(&population.key, bounds, storage)?;
                let population_id = PopulationId::construct(node);
                Ok(crate::model::object_environment::PopulationProvenance::new(
                    population.key.clone(),
                    population_id,
                    population.member_types.clone(),
                ))
            })
            .collect()
    }

    fn relationship(&self, node: &str) -> Option<&NavigationRelationship<DeclarationKey>> {
        self.navigation
            .iter()
            .find(|relationship| relationship.key.node == node)
    }
}

/// The declared endpoint populations connected to `population` by admitted
/// relationship instances, in their original instance and end order.
pub(super) fn related_population_ids(extents: &[CheckedExtent], population: &str) -> Vec<String> {
    let mut related = Vec::new();
    for extent in extents {
        for instance in &extent.instances {
            if instance.source.population == population {
                related.push(instance.target.population.clone());
            }
            if instance.target.population == population {
                related.push(instance.source.population.clone());
            }
        }
    }
    related
}

/// The traversal of the package's population declarations: one row per
/// declaration, `complete` as the snapshot lists it.
struct PackagePopulations<'a> {
    rows: std::slice::Iter<'a, PopulationDeclaration>,
    completeness: &'a BTreeMap<String, bool>,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl PopulationEnumerator<DeclarationKey> for PackagePopulations<'_> {
    type Error = PopulationEnumerationFailure;

    fn next_row(
        &mut self,
    ) -> Result<Option<PopulationEntry<DeclarationKey>>, PopulationEnumerationFailure> {
        let Some(declaration) = self.rows.next() else {
            return Ok(None);
        };
        let complete = self.completeness.get(&declaration.key.node) == Some(&true);
        PopulationEntry::try_new(
            declaration.key.clone(),
            declaration.covered.iter().cloned(),
            complete,
            self.bounds,
            self.storage,
        )
        .map(Some)
        .map_err(|_| PopulationEnumerationFailure {
            declaration: declaration.key.clone(),
        })
    }
}

// ---------------------------------------------------------------------------
// Check 6.6 to 6.9
// ---------------------------------------------------------------------------

/// One end of an admitted instance: the document's name for it, and the
/// reference when the snapshot lists the object.
#[derive(Clone, Debug)]
pub(super) struct CheckedEnd {
    population: String,
    key: String,
    reference: Option<ObjectReference>,
}

/// One admitted instance of an entry.
#[derive(Clone, Debug)]
pub(super) struct CheckedInstance {
    source: CheckedEnd,
    target: CheckedEnd,
    positions: RelationshipPositions,
}

/// One entry that passed checks 6.6 to 6.9.
#[derive(Clone, Debug)]
pub(super) struct CheckedExtent {
    relationship: DeclarationKey,
    complete: bool,
    instances: Vec<CheckedInstance>,
}

/// The checked relationship entries in their original document order.
#[derive(Debug)]
pub(super) struct SnapshotRelationshipRows {
    entries: Vec<CheckedExtent>,
    _storage: filament_exact::StorageLease,
}

impl SnapshotRelationshipRows {
    pub(super) fn retain(
        entries: Vec<CheckedExtent>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut bytes = entries.capacity() as u128 * size_of::<CheckedExtent>() as u128;
        for entry in &entries {
            bounds.poll()?;
            bytes += entry.relationship.node.capacity() as u128;
            bytes += entry.relationship.package.capacity() as u128;
            bytes += entry.instances.capacity() as u128 * size_of::<CheckedInstance>() as u128;
            for instance in &entry.instances {
                bounds.poll()?;
                for end in [&instance.source, &instance.target] {
                    bytes += end.population.capacity() as u128;
                    bytes += end.key.capacity() as u128;
                }
            }
        }
        let bytes = u64::try_from(bytes).map_err(|_| {
            Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        let lease = storage.reserve(bytes)?;
        Ok(Self {
            entries,
            _storage: lease,
        })
    }

    pub(super) fn extent(
        &self,
        declaration: &DeclarationKey,
        bounds: &Bounds,
    ) -> Result<Option<DocumentRelationshipExtent<'_>>, Stop> {
        for entry in &self.entries {
            bounds.poll()?;
            if &entry.relationship == declaration {
                return Ok(Some(DocumentRelationshipExtent(entry)));
            }
        }
        Ok(None)
    }
}

/// One original checked relationship extent, with its document-specific end
/// names. A full object reference can occur in multiple populations.
#[derive(Clone, Copy, Debug)]
pub struct DocumentRelationshipExtent<'a>(&'a CheckedExtent);

/// One checked document link with both native references and the actual
/// population-qualified names that the document used.
#[derive(Clone, Copy, Debug)]
pub struct DocumentRelationshipLink<'a> {
    /// Whole source and target references in document side order.
    pub ends: [&'a ObjectReference; 2],
    /// Authored population and object key at each end.
    pub authored: [super::EnvironmentRelationshipEnd<'a>; 2],
    /// Original source and target positions.
    pub positions: RelationshipPositions,
}

impl<'a> DocumentRelationshipExtent<'a> {
    /// Whether the document listed a complete extent.
    pub fn complete(self) -> bool {
        self.0.complete
    }

    /// Every validated link in document order.
    pub fn links(self) -> impl Iterator<Item = DocumentRelationshipLink<'a>> {
        self.0.instances.iter().filter_map(|instance| {
            let source = &instance.source;
            let target = &instance.target;
            Some(DocumentRelationshipLink {
                ends: [source.reference.as_ref()?, target.reference.as_ref()?],
                authored: [source, target].map(|end| super::EnvironmentRelationshipEnd {
                    population: &end.population,
                    key: &end.key,
                }),
                positions: instance.positions,
            })
        })
    }
}

/// The objects a snapshot lists, by population and key.
pub(super) type Listed<K = String> = BTreeMap<K, BTreeMap<K, ObjectReference>>;

fn record(cause: &'static str, relationship: &str, instance: usize) -> AdmissionRecord {
    admission_record(Code::InvalidRuntimeInput, cause)
        .with("relationship", relationship)
        .with("instance", instance.to_string())
}

fn escape_pointer_segment(segment: &str) -> String {
    segment.replace('~', "~0").replace('/', "~1")
}

/// FR-106 checks 6.6 to 6.9, entry by entry and instance by instance, over a
/// snapshot's entries. `listed` is the objects checks 6.1 to 6.5 admitted.
///
/// # Errors
///
/// The first failing condition in walk order.
#[ix_trace_rs::string_edge]
pub(super) fn check_entries<K: Borrow<str> + Ord>(
    types: &TypeEnvironment,
    facts: &ModelFacts,
    entries: &[RawEntry],
    listed: &Listed<K>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<CheckedExtent>, AdmissionFailure> {
    let mut admitted: Vec<CheckedExtent> = Vec::with_capacity(entries.len());
    let declared_populations: BTreeSet<&str> = facts
        .populations
        .iter()
        .map(|population| population.key.node.as_str())
        .collect();
    for (entry_index, entry) in entries.iter().enumerate() {
        // 6.6: the entry's shape.
        let raw = entry.0.as_ref().map_err(|record| {
            let mut record = record.clone();
            if let Some(member) = record.fields.get("member").map(String::as_str) {
                let suffix = if member == "positions" {
                    "/positions".to_owned()
                } else if let Some(position_member) = member.strip_prefix("positions.") {
                    format!("/positions/{position_member}")
                } else {
                    String::new()
                };
                if !suffix.is_empty() {
                    record = record.with(
                        "document_pointer",
                        format!("/relationships/{entry_index}{suffix}"),
                    );
                }
            }
            refuse(record)
        })?;
        // 6.7: a navigation relationship of the package, listed once.
        let Some(declared) = facts.relationship(&raw.relationship) else {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "wrong-role-mapping")
                    .with("relationship", raw.relationship.clone()),
            ));
        };
        if admitted
            .iter()
            .any(|held| held.relationship == declared.key)
        {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "conflicting-identity")
                    .with("relationship", raw.relationship.clone()),
            ));
        }
        let repeatable = !declared.source.unique && !declared.target.unique;
        let mut instances: Vec<CheckedInstance> = Vec::with_capacity(raw.instances.len());
        let mut seen: BTreeSet<[&str; 4]> = BTreeSet::new();
        for (index, instance) in raw.instances.iter().enumerate() {
            let instance = instance.as_ref().map_err(|defect| {
                let member = defect.fields.get("member").map(String::as_str);
                let suffix = match member {
                    Some("positions") => "/positions".to_owned(),
                    Some(member) => member
                        .strip_prefix("positions.")
                        .map(|name| format!("/positions/{}", escape_pointer_segment(name)))
                        .unwrap_or_default(),
                    _ => String::new(),
                };
                refuse(
                    defect
                        .clone()
                        .with("relationship", raw.relationship.clone())
                        .with("instance", index.to_string())
                        .with(
                            "document_pointer",
                            format!("/relationships/{entry_index}/instances/{index}{suffix}"),
                        ),
                )
            })?;
            // 6.8: the ends name populations of the package, and a listed
            // object conforms to its end's type.
            for (side, end) in [
                (EndSide::Source, &instance.source),
                (EndSide::Target, &instance.target),
            ] {
                if !declared_populations.contains(end.population.as_str()) {
                    return Err(refuse(
                        record("wrong-role-mapping", &raw.relationship, index)
                            .with("end", end_name(side))
                            .with("population", end.population.as_str()),
                    ));
                }
            }
            let source = checked_end(&instance.source, listed);
            let target = checked_end(&instance.target, listed);
            for (side, end, declared_end) in [
                (EndSide::Source, &source, &declared.source),
                (EndSide::Target, &target, &declared.target),
            ] {
                let Some(reference) = &end.reference else {
                    continue;
                };
                if !types.conforms(
                    reference.object_type(),
                    &declared_end.object_type,
                    bounds,
                    storage,
                )? {
                    return Err(refuse(
                        record("wrong-value-kind", &raw.relationship, index)
                            .with("end", end_name(side))
                            .with("object", end.key.clone())
                            .with("population", end.population.clone()),
                    ));
                }
            }
            // 6.9: a repeat of an earlier instance of the entry.
            if !repeatable
                && !seen.insert([
                    instance.source.population.as_str(),
                    instance.source.key.as_str(),
                    instance.target.population.as_str(),
                    instance.target.key.as_str(),
                ])
            {
                return Err(refuse(record(
                    "conflicting-identity",
                    &raw.relationship,
                    index,
                )));
            }
            // FR-364 condition 5: validate the positions belonging to this
            // instance before admitting the next one.
            for (side, end, position) in [
                (EndSide::Source, &declared.source, instance.positions.source),
                (EndSide::Target, &declared.target, instance.positions.target),
            ] {
                let required = end.ordered && end.multi_valued;
                let member_pointer = format!(
                    "/relationships/{entry_index}/instances/{index}/positions/{}",
                    end_name(side)
                );
                let record = |pointer: String| {
                    admission_record(Code::InvalidRuntimeInput, "invalid-value")
                        .with("relationship", raw.relationship.clone())
                        .with("end", end_name(side))
                        .with("document_pointer", pointer)
                };
                match (required, position) {
                    (true, None) => {
                        return Err(refuse(record(format!(
                            "/relationships/{entry_index}/instances/{index}"
                        ))));
                    }
                    (false, Some(_)) => return Err(refuse(record(member_pointer))),
                    (true, Some(position)) => {
                        let repeated = instances.iter().any(|prior| {
                            let same_group = match side {
                                EndSide::Source => {
                                    prior.target.population == instance.target.population.as_str()
                                        && prior.target.key == instance.target.key
                                }
                                EndSide::Target => {
                                    prior.source.population == instance.source.population.as_str()
                                        && prior.source.key == instance.source.key
                                }
                            };
                            let same_position = match side {
                                EndSide::Source => prior.positions.source == Some(position),
                                EndSide::Target => prior.positions.target == Some(position),
                            };
                            same_group && same_position
                        });
                        if repeated {
                            return Err(refuse(record(member_pointer)));
                        }
                    }
                    (false, None) => {}
                }
            }
            instances.push(CheckedInstance {
                source,
                target,
                positions: instance.positions,
            });
        }
        admitted.push(CheckedExtent {
            relationship: declared.key.clone(),
            complete: raw.complete,
            instances,
        });
    }
    Ok(admitted)
}

fn checked_end<K: Borrow<str> + Ord>(end: &RawEnd, listed: &Listed<K>) -> CheckedEnd {
    CheckedEnd {
        population: end.population.as_str().to_owned(),
        key: end.key.clone(),
        reference: listed
            .get(end.population.as_str())
            .and_then(|objects| objects.get(end.key.as_str()))
            .cloned(),
    }
}

// ---------------------------------------------------------------------------
// Checks 7 and 8
// ---------------------------------------------------------------------------

/// The populations an instance of an entry makes required: the population of
/// an end whose other end is in a required population (FR-106 "required
/// population").
pub(super) fn extend_required(
    required: &mut std::collections::BTreeSet<String>,
    extents: &[CheckedExtent],
) -> bool {
    let mut grew = false;
    for extent in extents {
        for instance in &extent.instances {
            let (source, target) = (&instance.source.population, &instance.target.population);
            if required.contains(source) && required.insert(target.clone()) {
                grew = true;
            }
            if required.contains(target) && required.insert(source.clone()) {
                grew = true;
            }
        }
    }
    grew
}

/// The population of every instance end, in walk order.
pub(super) fn end_populations(extents: &[CheckedExtent]) -> impl Iterator<Item = &str> {
    extents.iter().flat_map(|extent| {
        extent.instances.iter().flat_map(|instance| {
            [
                instance.source.population.as_str(),
                instance.target.population.as_str(),
            ]
        })
    })
}

fn ends_of(instance: &CheckedInstance) -> [(EndSide, &CheckedEnd); 2] {
    [
        (EndSide::Source, &instance.source),
        (EndSide::Target, &instance.target),
    ]
}

fn end_record(
    record: AdmissionRecord,
    extent: &CheckedExtent,
    index: usize,
    side: EndSide,
    end: &CheckedEnd,
) -> AdmissionRecord {
    record
        .with("relationship", extent.relationship.node.clone())
        .with("instance", index.to_string())
        .with("end", end_name(side))
        .with("population", end.population.clone())
        .with("object", end.key.clone())
}

/// FR-106 check 7, last rule: an instance end that names a key its
/// population does not list, where the population is not complete, has no
/// object to give its reference key a type, so the observation is incomplete.
///
/// # Errors
///
/// `Incomplete` naming the first such end's population.
pub(super) fn check_unlisted_ends<K: Borrow<str> + Ord>(
    extents: &[CheckedExtent],
    completeness: &BTreeMap<K, bool>,
) -> Result<(), AdmissionFailure> {
    for extent in extents {
        for (index, instance) in extent.instances.iter().enumerate() {
            for (side, end) in ends_of(instance) {
                if end.reference.is_none()
                    && completeness.get(end.population.as_str()) != Some(&true)
                {
                    return Err(incomplete(end_record(
                        admission_record(Code::IncompletePopulation, "incomplete-scope"),
                        extent,
                        index,
                        side,
                        end,
                    )));
                }
            }
        }
    }
    Ok(())
}

/// FR-106 check 8, instance ends: an end that names a key absent from its
/// complete population is a dangling reference.
///
/// # Errors
///
/// `dangling_reference` naming the relationship, the instance, the end, the
/// key and the population.
pub(super) fn check_dangling_ends(extents: &[CheckedExtent]) -> Result<(), AdmissionFailure> {
    for extent in extents {
        for (index, instance) in extent.instances.iter().enumerate() {
            for (side, end) in ends_of(instance) {
                if end.reference.is_none() {
                    return Err(refuse(end_record(
                        admission_record(
                            Code::DanglingReference,
                            "absent-target-in-complete-population",
                        ),
                        extent,
                        index,
                        side,
                        end,
                    )));
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// The hand-off to the store
// ---------------------------------------------------------------------------

/// Hands the admitted entries to the extent store (FR-364), with the
/// traversal of the package's population declarations.
///
/// # Errors
///
/// The store's own refusal of a condition, or a `Fault` when an end of an
/// admitted instance still names no object, which checks 7 and 8 exclude.
pub(super) fn build_extents(
    types: &TypeEnvironment,
    facts: ModelFacts,
    extents: &[CheckedExtent],
    completeness: &BTreeMap<String, bool>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<RelationshipExtents, AdmissionFailure> {
    let complete_populations = facts
        .populations
        .iter()
        .filter(|population| completeness.get(&population.key.node) == Some(&true))
        .map(|population| population.key.clone())
        .collect();
    admit_supplied_extents(
        types,
        &facts,
        supplied_extents(extents)?,
        complete_populations,
        bounds,
        storage,
    )
}

/// Pass typed candidate relationship rows through the original document
/// instance checks and the same admitted extent store.
pub(super) fn admit_native_candidate_extents(
    types: &TypeEnvironment,
    facts: &ModelFacts,
    entries: &[super::EnvironmentRelationship<'_>],
    listed: &Listed<&str>,
    completeness: &BTreeMap<PopulationKey, bool>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<RelationshipExtents, AdmissionFailure> {
    use super::native_candidate::{capacity, reserve};

    let mut raw = Vec::new();
    let mut staging = reserve(&mut raw, entries.len(), storage)?;
    let mut amount = entries.len() as u128;
    for entry in entries {
        bounds.poll()?;
        amount += entry.instances.len() as u128;
        bounds.check(
            filament_exact::LimitKind::ValueOccurrences,
            u64::try_from(amount).map_err(|_| capacity())?,
        )?;
        let mut instances = Vec::new();
        let slots = reserve(&mut instances, entry.instances.len(), storage)?;
        staging.merge(slots).map_err(|_| capacity())?;
        let mut copy = |text: &str| -> Result<String, Stop> {
            let bytes = u64::try_from(text.len()).map_err(|_| capacity())?;
            staging.resize(staging.bytes().checked_add(bytes).ok_or_else(capacity)?)?;
            let mut copy = String::new();
            copy.try_reserve_exact(text.len()).map_err(|_| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: text.len(),
                })
            })?;
            copy.push_str(text);
            Ok(copy)
        };
        for instance in entry.instances {
            bounds.poll()?;
            let mut end = |value: super::EnvironmentRelationshipEnd<'_>| {
                Ok::<_, Stop>(SelectedObject {
                    population: PopulationKey::decode(copy(value.population)?),
                    key: copy(value.key)?,
                })
            };
            instances.push(Ok(RawInstance {
                source: end(instance.ends[0])?,
                target: end(instance.ends[1])?,
                positions: RelationshipPositions {
                    source: instance.positions[0],
                    target: instance.positions[1],
                },
            }));
        }
        raw.push(RawEntry(Ok(RawRelationship {
            relationship: copy(entry.relationship)?,
            complete: entry.complete,
            instances,
        })));
    }
    let checked = check_entries(types, facts, &raw, listed, bounds, storage)?;
    check_unlisted_ends(&checked, completeness)?;
    check_dangling_ends(&checked)?;

    let complete = facts
        .populations
        .iter()
        .filter(|population| completeness.get(population.key.node.as_str()) == Some(&true))
        .map(|population| population.key.clone())
        .collect();
    let extents = admit_supplied_extents(
        types,
        facts,
        supplied_extents(&checked)?,
        complete,
        bounds,
        storage,
    )?;
    extents.with_document_rows(checked, bounds, storage)
}

/// `extents` as the supplied extents the store admits, every instance end
/// resolved.
pub(super) fn supplied_extents(
    extents: &[CheckedExtent],
) -> Result<Vec<RelationshipExtent<DeclarationKey>>, AdmissionFailure> {
    let mut supplied = Vec::with_capacity(extents.len());
    for extent in extents {
        let mut instances = Vec::with_capacity(extent.instances.len());
        for instance in &extent.instances {
            let (Some(source), Some(target)) =
                (&instance.source.reference, &instance.target.reference)
            else {
                return Err(fault("instance-end-unresolved-after-checks-7-and-8"));
            };
            instances.push(RelationshipInstance {
                source: source.clone(),
                target: target.clone(),
                positions: instance.positions,
            });
        }
        supplied.push(RelationshipExtent {
            relationship: extent.relationship.clone(),
            complete: extent.complete,
            instances,
        });
    }
    Ok(supplied)
}

/// The store over already supplied extents.
#[implements("FR-120-AC-29")]
pub(super) fn admit_supplied_extents(
    types: &TypeEnvironment,
    facts: &ModelFacts,
    supplied: Vec<RelationshipExtent<DeclarationKey>>,
    complete_populations: Vec<DeclarationKey>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<RelationshipExtents, AdmissionFailure> {
    RelationshipExtents::admit_with_rows(
        types,
        facts.navigation.iter().cloned(),
        supplied,
        facts.static_rows.clone(),
        complete_populations,
        bounds,
        storage,
    )
}

// ---------------------------------------------------------------------------
// Check 11.5: the frame over relationship instances
// ---------------------------------------------------------------------------

/// The instance FR-106 check 11.5 found changed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct LinkFinding {
    pub(super) relationship: DeclarationKey,
    pub(super) difference: LinkDifference,
    pub(super) source: SelectedObject,
    pub(super) target: SelectedObject,
}

/// One instance of an extent as the frame compares it: its ends by
/// reference key, with the document's names for them.
type Link = (
    (ObjectReference, SelectedObject),
    (ObjectReference, SelectedObject),
);

/// The extents one snapshot lists, by relationship, with whether each is
/// complete.
type Extents = BTreeMap<DeclarationKey, (bool, Vec<Link>)>;

fn side_extents(
    views: &[ModelView],
    facts: &ModelFacts,
    populations: &[RawPopulation],
    entries: &[RawEntry],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Extents, AdmissionFailure> {
    let mut listed: BTreeMap<(&str, &str), EffectiveId> = BTreeMap::new();
    for population in populations {
        for object in &population.objects {
            let (view, declaration) = find_declaration(views, object.type_identity.as_str())
                .ok_or_else(|| fault("frame-link-object-type-unresolved"))?;
            let effective_type = view
                .view
                .type_identities()
                .get(&declaration)
                .ok_or_else(|| fault("frame-link-object-type-has-no-effective-id"))?
                .clone();
            listed.insert(
                (population.population.as_str(), object.key.as_str()),
                effective_type,
            );
        }
    }
    let end = |raw: &RawEnd| -> Result<(ObjectReference, SelectedObject), AdmissionFailure> {
        // Only an object an instance end names needs a reference: a
        // state-machine context object has no object universe.
        let effective_type = listed
            .get(&(raw.population.as_str(), raw.key.as_str()))
            .ok_or_else(|| fault("frame-link-end-unlisted"))?
            .clone();
        Ok((
            object_reference(views, effective_type, &raw.key, bounds, storage)?,
            raw.clone(),
        ))
    };
    let mut extents = Extents::new();
    for entry in entries {
        let raw = entry
            .0
            .as_ref()
            .map_err(|_| fault("frame-link-entry-unreadable"))?;
        let Some(declared) = facts.relationship(&raw.relationship) else {
            return Err(fault("frame-link-relationship-undeclared"));
        };
        let mut links = Vec::with_capacity(raw.instances.len());
        for instance in &raw.instances {
            let instance = instance
                .as_ref()
                .map_err(|_| fault("frame-link-instance-unreadable"))?;
            links.push((end(&instance.source)?, end(&instance.target)?));
        }
        extents.insert(declared.key.clone(), (raw.complete, links));
    }
    Ok(extents)
}

/// FR-106 check 11.5: of a relationship both snapshots list complete and the
/// frame's `modifies` does not name, the first instance, in ascending order
/// of source then target reference key, whose count differs between the pre
/// and the post extent. Relationships are walked in ascending
/// `DeclarationKey` order; an instance with an end at an object the
/// invocation deletes is left out.
///
/// # Errors
///
/// A `Fault` when an admitted snapshot's entry cannot be read again.
pub(super) fn first_link_change(
    views: &[ModelView],
    types: &TypeEnvironment,
    pre: (&[RawPopulation], &[RawEntry]),
    post: (&[RawPopulation], &[RawEntry]),
    effect: &OperationEffect,
    deleted: &[SelectedObject],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<LinkFinding>, AdmissionFailure> {
    // A pair of snapshots that list no relationship has no link to compare.
    if pre.1.is_empty() && post.1.is_empty() {
        return Ok(None);
    }
    let facts = model_facts(views, types, bounds, storage)?;
    let pre = side_extents(views, &facts, pre.0, pre.1, bounds, storage)?;
    let post = side_extents(views, &facts, post.0, post.1, bounds, storage)?;
    let deleted: BTreeSet<(&str, &str)> = deleted
        .iter()
        .map(|object| (object.population.as_str(), object.key.as_str()))
        .collect();
    let is_deleted =
        |end: &SelectedObject| deleted.contains(&(end.population.as_str(), end.key.as_str()));
    for (relationship, (pre_complete, pre_links)) in &pre {
        let Some((post_complete, post_links)) = post.get(relationship) else {
            continue;
        };
        if !(*pre_complete && *post_complete) || effect.modifies.contains(relationship) {
            continue;
        }
        // Per instance: its count before and after, and the ends' names.
        let mut counts: BTreeMap<(&ObjectReference, &ObjectReference), (usize, usize, &Link)> =
            BTreeMap::new();
        for (links, after) in [(pre_links, false), (post_links, true)] {
            for link in links {
                let ((source, source_name), (target, target_name)) = link;
                if is_deleted(source_name) || is_deleted(target_name) {
                    continue;
                }
                let held = counts.entry((source, target)).or_insert((0, 0, link));
                if after {
                    held.1 += 1;
                } else {
                    held.0 += 1;
                }
            }
        }
        for (before, after, link) in counts.values() {
            if before == after {
                continue;
            }
            let ((_, source), (_, target)) = link;
            return Ok(Some(LinkFinding {
                relationship: relationship.clone(),
                difference: if after > before {
                    LinkDifference::Added
                } else {
                    LinkDifference::Removed
                },
                source: source.clone(),
                target: target.clone(),
            }));
        }
    }
    Ok(None)
}
