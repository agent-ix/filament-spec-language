// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-364: the relationship instances an observation holds, the population
//! manifest that decides `resolve`, and the bundle that binds them.
//!
//! The extent store, the manifest and `resolve` are `filament-semantic-value`'s
//! (FR-119). This module is the model layer's side of that boundary: the one
//! entry that builds an observation's extents from full references (FR-106's
//! snapshot admission goes through the same entry), the typed refusals
//! mapped to the admission catalog, and the bundle key of FR-364 "One bundle
//! binds the manifest, the observation and the type environment".

use super::{admission_record, AdmissionRecordExt};
use filament_exact::{Bounds, NodeKey, ObjectReference, Stop, StorageBox, StorageBudget};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::relationship_extent::{
    ClosedPopulationManifest, EndSide, ExtentRefusal, ExtentState, ManifestFailure,
    ManifestOutcome, NavigationRelationship, NavigationRelationshipTable,
    ObservedRelationshipExtent, PopulationEntry, PopulationEnumerator, RelationshipExtent,
    RelationshipExtentStore, Resolution, StopReason, TableRefusal,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::eval_storage::{LeasedVec, BUILDER_BYTES_SETTING};
use fsl_foundation::exec::StorageOwner;
use fsl_foundation::source::provenance::RawSourceRef;
use ix_trace_rs::implements;
use std::sync::Arc;

use super::document::ObservationRole;
use super::relationships::{CheckedExtent, DocumentRelationshipExtent, SnapshotRelationshipRows};
use super::{fault, refuse, AdmissionFailure, AdmissionRecord, DocumentRef};
use crate::model::object_environment::ObjectEnvironment;
use filament_checked::key::DeclarationKey;

/// Why the population enumerator stopped before normal exhaustion: it could
/// not read the population declaration `declaration`. This is the only way a
/// manifest is partial (FR-364 "The population manifest").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PopulationEnumerationFailure {
    /// The population declaration the enumerator could not read.
    pub declaration: DeclarationKey,
}

/// What the traversal of the package's population declarations left behind:
/// the rows it read and, when it stopped early, the failure. The FSV
/// manifest state is rebuilt from this evidence on demand, because the FSV
/// manifest borrows the type environment of the reader.
#[derive(Clone, Debug)]
struct RetainedTraversal {
    rows: Vec<PopulationEntry<DeclarationKey>>,
    failure: Option<PopulationEnumerationFailure>,
    row_limit: usize,
}

/// The enumerator over the retained traversal: its rows, then its failure or
/// normal exhaustion.
struct Replay {
    rows: std::vec::IntoIter<PopulationEntry<DeclarationKey>>,
    failure: Option<PopulationEnumerationFailure>,
}

impl PopulationEnumerator<DeclarationKey> for Replay {
    type Error = PopulationEnumerationFailure;

    fn next_row(
        &mut self,
    ) -> Result<Option<PopulationEntry<DeclarationKey>>, PopulationEnumerationFailure> {
        match self.rows.next() {
            Some(row) => Ok(Some(row)),
            None => match self.failure.take() {
                Some(failure) => Err(failure),
                None => Ok(None),
            },
        }
    }
}

/// A population manifest as `resolve` reads it: closed by an exhausted
/// traversal, or partial with the failure.
pub type PopulationManifest<'t> = ManifestOutcome<'t, DeclarationKey, PopulationEnumerationFailure>;

/// Validate the package's population rows in ascending declaration order.
/// Each state replays them with its own completeness when a reader requests
/// a manifest.
///
/// # Errors
///
/// A `Fault` when the traversal does not close, or the kernel stop.
#[implements("NFR-141-AC-32")]
pub(super) fn build_population_rows<E>(
    types: &TypeEnvironment,
    enumerator: &mut E,
    row_limit: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Arc<Vec<PopulationEntry<DeclarationKey>>>, AdmissionFailure>
where
    E: PopulationEnumerator<DeclarationKey, Error = PopulationEnumerationFailure>,
{
    bounds.poll()?;
    let owner = StorageOwner::new(storage.clone(), BUILDER_BYTES_SETTING);
    let mut rows = LeasedVec::<PopulationEntry<DeclarationKey>>::new(&owner)?;
    loop {
        bounds.poll()?;
        let row = match enumerator.next_row() {
            Ok(Some(row)) if rows.len() < row_limit => row,
            Ok(None) => return Ok(Arc::new(rows.into_vec())),
            _ => return Err(fault("population-catalog-incomplete")),
        };
        if let Some(prior) = rows.last() {
            match prior.population().cmp(row.population()) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    return Err(fault("population-manifest-duplicate-row"));
                }
                std::cmp::Ordering::Greater => {
                    return Err(fault("population-catalog-out-of-order"));
                }
            }
        }
        for covered in row.covered_types() {
            bounds.poll()?;
            if types.object_type_ref(covered).is_none() {
                return Err(fault("population-manifest-unknown-covered-type"));
            }
        }
        rows.push(row)?;
    }
}

/// FR-364: the extents of every navigation relationship an observation lists,
/// and the evidence of the traversal of the package's populations that
/// `resolve` classifies a missing object by.
#[derive(Clone, Debug)]
pub struct RelationshipExtents {
    store: RelationshipExtentStore<DeclarationKey>,
    document_rows: Option<StorageBox<SnapshotRelationshipRows>>,
    traversal: RetainedTraversal,
    static_rows: Option<Arc<Vec<PopulationEntry<DeclarationKey>>>>,
    complete_populations: Vec<DeclarationKey>,
}

impl RelationshipExtents {
    /// FR-364 "Extent admission is the same for every way of building an
    /// extent": admit `extents` (full references, in the order supplied)
    /// against the navigation relationships `navigation`, and traverse the
    /// package's population declarations with `enumerator`, whose row limit
    /// is `row_limit`, the number of population declarations of the package.
    ///
    /// # Errors
    ///
    /// The first failing condition of FR-364 conditions 1 to 4 as
    /// `Refused`, with the relationship, the zero-based instance and the end
    /// it names; a navigation table or a manifest the store cannot hold is a
    /// `Fault`, because both come from the authenticated declarations; the
    /// kernel stop as `Stopped`.
    pub fn admit<E>(
        types: &TypeEnvironment,
        navigation: impl IntoIterator<Item = NavigationRelationship<DeclarationKey>>,
        extents: impl IntoIterator<Item = RelationshipExtent<DeclarationKey>>,
        enumerator: &mut E,
        row_limit: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure>
    where
        E: PopulationEnumerator<DeclarationKey, Error = PopulationEnumerationFailure>,
    {
        let table = NavigationRelationshipTable::new(types, navigation, bounds, storage)
            .map_err(table_fault)?;
        let store = RelationshipExtentStore::new(types, &table, extents, bounds, storage)
            .map_err(|refusal| extent_refusal(types, refusal, bounds, storage))?;
        let outcome = ClosedPopulationManifest::from_enumerator(
            types, enumerator, row_limit, bounds, storage,
        )
        .map_err(manifest_fault)?;
        let failure = match outcome.stop() {
            None => None,
            Some(StopReason::EnumeratorError(failure)) => Some(failure.clone()),
            Some(StopReason::RowLimit { .. }) => return Err(fault("population-row-limit-reached")),
        };
        Ok(Self {
            store,
            document_rows: None,
            traversal: RetainedTraversal {
                rows: outcome.rows().cloned().collect(),
                failure,
                row_limit,
            },
            static_rows: None,
            complete_populations: Vec::new(),
        })
    }

    /// Admit extents against the package's retained population rows and
    /// this state's completeness set: every complete population is a row of
    /// the package, listed once.
    #[implements("FR-120-AC-29")]
    #[implements("NFR-141-AC-32")]
    pub(super) fn admit_with_rows(
        types: &TypeEnvironment,
        navigation: impl IntoIterator<Item = NavigationRelationship<DeclarationKey>>,
        extents: impl IntoIterator<Item = RelationshipExtent<DeclarationKey>>,
        static_rows: Arc<Vec<PopulationEntry<DeclarationKey>>>,
        mut complete_populations: Vec<DeclarationKey>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        let table = NavigationRelationshipTable::new(types, navigation, bounds, storage)
            .map_err(table_fault)?;
        let store = RelationshipExtentStore::new(types, &table, extents, bounds, storage)
            .map_err(|refusal| extent_refusal(types, refusal, bounds, storage))?;
        complete_populations.sort();
        for (index, population) in complete_populations.iter().enumerate() {
            bounds.poll()?;
            if static_rows
                .binary_search_by(|row| row.population().cmp(population))
                .is_err()
            {
                return Err(fault("population-state-unknown-complete"));
            }
            if index > 0 && complete_populations[index - 1] == *population {
                return Err(fault("population-state-duplicate-complete"));
            }
        }
        Ok(Self {
            store,
            document_rows: None,
            traversal: RetainedTraversal {
                rows: Vec::new(),
                failure: None,
                row_limit: 0,
            },
            static_rows: Some(static_rows),
            complete_populations,
        })
    }

    /// The listed state of `relationship`: unlisted, incomplete or complete.
    pub fn state(&self, relationship: &DeclarationKey) -> ExtentState {
        self.store.state(relationship)
    }

    /// Borrow the original listed links and their positions at both ends.
    pub fn observed_extent(
        &self,
        relationship: &DeclarationKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ObservedRelationshipExtent<'_>>, Stop> {
        self.store.observed_extent(relationship, bounds, storage)
    }

    pub(super) fn with_document_rows(
        mut self,
        entries: Vec<CheckedExtent>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        if !entries.is_empty() {
            self.document_rows = Some(StorageBox::admitted(
                SnapshotRelationshipRows::retain(entries, bounds, storage)?,
                bounds,
                storage,
            )?);
        }
        Ok(self)
    }

    /// Borrow a checked document's population-qualified endpoints and
    /// original link order. Native state extents have no document names.
    pub fn document_extent(
        &self,
        relationship: &DeclarationKey,
        bounds: &Bounds,
    ) -> Result<Option<DocumentRelationshipExtent<'_>>, Stop> {
        match &self.document_rows {
            Some(rows) => rows.extent(relationship, bounds),
            None => Ok(None),
        }
    }

    /// FR-364 `complete(R)`: `true` exactly when a complete extent of
    /// `relationship` is held.
    pub fn complete(&self, relationship: &DeclarationKey) -> bool {
        self.store.complete(relationship)
    }

    /// FR-364 `targets(R, r)`: the target of every instance of
    /// `relationship` whose source is `source`, in ascending reference-key
    /// order.
    pub fn targets<'a>(
        &'a self,
        relationship: &DeclarationKey,
        source: &ObjectReference,
    ) -> impl Iterator<Item = &'a ObjectReference> {
        self.store.targets(relationship, source)
    }

    /// FR-364 `sources(R, r)`: the source of every instance of
    /// `relationship` whose target is `target`, in ascending reference-key
    /// order.
    pub fn sources<'a>(
        &'a self,
        relationship: &DeclarationKey,
        target: &ObjectReference,
    ) -> impl Iterator<Item = &'a ObjectReference> {
        self.store.sources(relationship, target)
    }

    /// The population manifest, rebuilt from the retained traversal over
    /// `types`: closed exactly when the traversal reached normal exhaustion.
    ///
    /// # Errors
    ///
    /// A `Fault` when the store cannot hold the retained rows, which the
    /// admitted traversal already held; the kernel stop as `Stopped`.
    pub fn manifest<'t>(
        &self,
        types: &'t TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<PopulationManifest<'t>, AdmissionFailure> {
        if let Some(rows) = &self.static_rows {
            let mut replay = CatalogReplay {
                rows: rows.iter(),
                complete: &self.complete_populations,
                bounds,
                storage,
            };
            return ClosedPopulationManifest::from_enumerator(
                types,
                &mut replay,
                rows.len(),
                bounds,
                storage,
            )
            .map_err(manifest_fault);
        }
        let mut replay = Replay {
            rows: self.traversal.rows.clone().into_iter(),
            failure: self.traversal.failure.clone(),
        };
        ClosedPopulationManifest::from_enumerator(
            types,
            &mut replay,
            self.traversal.row_limit,
            bounds,
            storage,
        )
        .map_err(manifest_fault)
    }
}

/// The package's retained declarations with completeness supplied by one
/// state. `complete` is sorted.
struct CatalogReplay<'a> {
    rows: std::slice::Iter<'a, PopulationEntry<DeclarationKey>>,
    complete: &'a [DeclarationKey],
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl PopulationEnumerator<DeclarationKey> for CatalogReplay<'_> {
    type Error = PopulationEnumerationFailure;

    fn next_row(
        &mut self,
    ) -> Result<Option<PopulationEntry<DeclarationKey>>, PopulationEnumerationFailure> {
        let Some(row) = self.rows.next() else {
            return Ok(None);
        };
        let key = row.population().clone();
        let is_complete = self.complete.binary_search(&key).is_ok();
        PopulationEntry::try_new(
            key.clone(),
            row.covered_types().iter().cloned(),
            is_complete,
            self.bounds,
            self.storage,
        )
        .map(Some)
        .map_err(|_| PopulationEnumerationFailure { declaration: key })
    }
}

fn table_fault(refusal: TableRefusal<DeclarationKey>) -> AdmissionFailure {
    match refusal {
        TableRefusal::DuplicateRelationshipKey(_) => fault("navigation-table-duplicate-key"),
        TableRefusal::UnknownEndType { .. } => fault("navigation-table-unknown-end-type"),
        TableRefusal::Stopped(stop) => AdmissionFailure::Stopped(stop),
    }
}

fn manifest_fault(failure: ManifestFailure<DeclarationKey>) -> AdmissionFailure {
    match failure {
        ManifestFailure::DuplicatePopulation(_) => fault("population-manifest-duplicate-row"),
        ManifestFailure::UnknownCoveredType { .. } => {
            fault("population-manifest-unknown-covered-type")
        }
        ManifestFailure::Stopped(stop) => AdmissionFailure::Stopped(stop),
    }
}

/// The catalog name of `end`.
pub(super) fn end_name(end: EndSide) -> &'static str {
    match end {
        EndSide::Source => "source",
        EndSide::Target => "target",
    }
}

/// The name a type is reported under: its declared name, or its identity
/// when the model declares no object type of it.
fn type_name(
    types: &TypeEnvironment,
    id: filament_exact::EffectiveId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    match types.object_type(id.clone()) {
        Some(declared) => Ok(declared.name().to_owned()),
        None => Ok(id.to_debug_text(bounds, storage)?.as_str().to_owned()),
    }
}

/// FR-364 "Where each refusal fires": the admission record of one failed
/// extent condition.
fn extent_refusal(
    types: &TypeEnvironment,
    refusal: ExtentRefusal<DeclarationKey>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> AdmissionFailure {
    match refusal {
        ExtentRefusal::NotNavigationRelationship { relationship, .. } => refuse(
            admission_record(Code::InvalidRuntimeInput, "wrong-role-mapping")
                .with("relationship", relationship.node),
        ),
        ExtentRefusal::DuplicateExtent { relationship, .. } => refuse(
            admission_record(Code::InvalidRuntimeInput, "conflicting-identity")
                .with("relationship", relationship.node),
        ),
        ExtentRefusal::EndTypeMismatch {
            relationship,
            instance_index,
            side,
            actual_type,
            declared_type,
            ..
        } => {
            let names = type_name(types, actual_type, bounds, storage)
                .and_then(|actual| Ok((actual, type_name(types, declared_type, bounds, storage)?)));
            let (actual, declared) = match names {
                Ok(names) => names,
                Err(stop) => return AdmissionFailure::Stopped(stop),
            };
            refuse(
                admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                    .with("relationship", relationship.node)
                    .with("instance", instance_index.to_string())
                    .with("end", end_name(side))
                    .with("type", actual)
                    .with("declared", declared),
            )
        }
        ExtentRefusal::DuplicateTriple {
            relationship,
            instance_index,
            ..
        } => refuse(
            admission_record(Code::InvalidRuntimeInput, "conflicting-identity")
                .with("relationship", relationship.node)
                .with("instance", instance_index.to_string()),
        ),
        ExtentRefusal::MissingPosition {
            relationship, side, ..
        } => refuse(
            admission_record(Code::InvalidRuntimeInput, "invalid-value")
                .with("relationship", relationship.node)
                .with("end", end_name(side)),
        ),
        ExtentRefusal::UnexpectedPosition {
            relationship, side, ..
        }
        | ExtentRefusal::DuplicatePosition {
            relationship, side, ..
        } => refuse(
            admission_record(Code::InvalidRuntimeInput, "invalid-value")
                .with("relationship", relationship.node)
                .with("end", end_name(side)),
        ),
        ExtentRefusal::Stopped(stop) => AdmissionFailure::Stopped(stop),
    }
}

// ---------------------------------------------------------------------------
// The bundle
// ---------------------------------------------------------------------------

/// Where an observation's identity comes from: the labels of the snapshot
/// document it was built from, or the label the model-layer producer issued.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ObservationOrigin {
    /// A snapshot-built observation: its own document's labels.
    Document(DocumentRef),
    /// A model-layer observation: the producer's label.
    Label(String),
}

/// FR-364 "One bundle binds the manifest, the observation and the type
/// environment": the checked unit's source reference as a whole, the
/// selection, and the observation's own identity. Two keys are equal only
/// when every component is equal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BundleKey {
    /// The checked unit's source reference (authority and identity).
    pub source: RawSourceRef,
    /// The selected clause.
    pub clause: NodeKey,
    /// The labels of each selected document, for a snapshot-built selection.
    pub documents: Vec<DocumentRef>,
    /// The observation's role.
    pub role: ObservationRole,
    /// The observation's own identity.
    pub origin: ObservationOrigin,
}

/// A part of a bundle, in the order a constructor checks them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BundlePart {
    /// The population manifest.
    Manifest,
    /// The observation's object closure.
    Closure,
    /// The type environment.
    Types,
}

impl BundlePart {
    fn name(self) -> &'static str {
        match self {
            Self::Manifest => "manifest",
            Self::Closure => "closure",
            Self::Types => "types",
        }
    }
}

/// A part issued under the key it was built for.
#[derive(Clone, Debug)]
pub struct Keyed<T> {
    /// The key the producer built this part for.
    pub key: BundleKey,
    /// The part.
    pub part: T,
}

/// FR-364-AC-14: the first part whose key differs from the selected key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BundleRefusal {
    /// The first differing part, in the order manifest, closure, types.
    pub part: BundlePart,
    /// The selected key.
    pub selected: BundleKey,
    /// The key the differing part carries.
    pub differing: BundleKey,
}

impl BundleRefusal {
    /// The admission record: `invalid_runtime_input`/`conflicting-identity`
    /// naming the part.
    pub fn record(&self) -> AdmissionRecord {
        admission_record(Code::InvalidRuntimeInput, "conflicting-identity")
            .with("part", self.part.name())
    }
}

/// The population manifest, object closure and type environment of one
/// selected key: the only way to resolve a missing reference.
#[derive(Debug)]
pub struct ResolveBundle<'a, 't> {
    manifest: PopulationManifest<'t>,
    types: &'t TypeEnvironment,
    closure: &'a ObjectClosure,
}

impl<'a, 't> ResolveBundle<'a, 't> {
    /// Bind the three parts to `selected`.
    ///
    /// # Errors
    ///
    /// The first part, in the order `manifest`, `closure`, `types`, whose key
    /// differs from `selected`.
    pub fn new(
        selected: &BundleKey,
        manifest: Keyed<PopulationManifest<'t>>,
        closure: Keyed<&'a ObjectClosure>,
        types: Keyed<&'t TypeEnvironment>,
    ) -> Result<Self, Box<BundleRefusal>> {
        let differing = [
            (BundlePart::Manifest, &manifest.key),
            (BundlePart::Closure, &closure.key),
            (BundlePart::Types, &types.key),
        ]
        .into_iter()
        .find(|(_, key)| *key != selected);
        if let Some((part, key)) = differing {
            return Err(Box::new(BundleRefusal {
                part,
                selected: selected.clone(),
                differing: key.clone(),
            }));
        }
        Ok(Self {
            manifest: manifest.part,
            types: types.part,
            closure: closure.part,
        })
    }

    /// The bundle of `environment`'s own manifest, closure and `types`, all
    /// bound to `key`.
    ///
    /// # Errors
    ///
    /// A `Fault` when the environment holds no extents or the manifest
    /// cannot be rebuilt; the kernel stop as `Stopped`.
    pub fn over(
        environment: &'a ObjectEnvironment,
        key: &BundleKey,
        types: &'t TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        let extents = environment
            .extents()
            .ok_or_else(|| fault("bundle-extents-missing"))?;
        let manifest = Keyed {
            key: key.clone(),
            part: extents.manifest(types, bounds, storage)?,
        };
        let closure = Keyed {
            key: key.clone(),
            part: environment.objects(),
        };
        let held_types = Keyed {
            key: key.clone(),
            part: types,
        };
        Self::new(key, manifest, closure, held_types)
            .map_err(|_| fault("bundle-key-disagrees-with-itself"))
    }

    /// FR-364 `resolve(x)`: `present` when the observation holds the object;
    /// otherwise `dangling` or `undecidable` by the manifest alone.
    pub fn resolve(&self, reference: &ObjectReference) -> Resolution {
        self.closure.resolve(reference, self.types, &self.manifest)
    }
}

impl super::AdmittedObservations {
    /// The bundle of the `role` observation of this admission over `types`,
    /// keyed by `source` and the clause this admission was made for.
    ///
    /// # Errors
    ///
    /// A `Fault` when this admission holds no such observation or no
    /// extents, or the manifest cannot be rebuilt; the kernel stop as
    /// `Stopped`.
    pub fn bundle<'a, 't>(
        &'a self,
        role: ObservationRole,
        source: &RawSourceRef,
        types: &'t TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ResolveBundle<'a, 't>, AdmissionFailure> {
        let observation = match role {
            ObservationRole::Current => self.current.as_ref(),
            ObservationRole::Pre => self.pre.as_ref(),
            ObservationRole::Post => self.post.as_ref(),
        }
        .ok_or_else(|| fault("bundle-observation-missing"))?;
        let key = BundleKey {
            source: source.clone(),
            clause: self.clause.clone(),
            documents: [&self.current, &self.pre, &self.post]
                .into_iter()
                .flatten()
                .map(|held| held.identity.clone())
                .collect(),
            role,
            origin: ObservationOrigin::Document(observation.identity.clone()),
        };
        ResolveBundle::over(&observation.environment, &key, types, bounds, storage)
    }
}
