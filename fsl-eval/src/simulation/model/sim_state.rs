// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120: [`ModelSimState`] and the memo of its canonical key. The fields are
//! private to this module. Original typed writes preserve untouched origin
//! custody; arbitrary `state_mut` access drops that custody and the memo.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, OnceLock};

mod preparation;

use filament_checked::key::DeclarationKey;
use filament_exact::{StorageBox, Value};
use filament_semantic_value::catalog::CatalogCode;
use fsl_semantics::model::object_environment::{
    ObjectEnvironment, ReferenceOriginIndices, ReferenceOriginWrites,
};
use fsl_semantics::model::observation::SelectedAnchor;
use fsl_semantics::model::state::{ModelState, StateObjects};
use ix_trace_rs::implements;

use super::{walk, ModelStateProvenance, StepEffect};
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::StateKey;

/// A model state and its explicit provenance. Provenance is not part of its key.
#[derive(Clone)]
pub struct ModelSimState {
    state: ModelState,
    provenance: ModelStateProvenance,
    /// Original admitted indices. These are custody metadata, never key data.
    admission: Option<Arc<()>>,
    origin_indices: Option<ReferenceOriginIndices>,
    /// Exact native writes shadow only their own prior evidence.
    origin_writes: Option<Arc<ReferenceOriginWrites>>,
    /// The canonical key of `state`, shared with the clones that hold the same
    /// `state`.
    canonical_key: Arc<KeyMemo>,
}

#[derive(Debug, Default)]
struct KeyMemo {
    key: OnceLock<Arc<StateKey>>,
    encoding: Mutex<()>,
    /// The run's cache reservation for a key published as an optional
    /// cache entry, released with the last state sharing this memo.
    lease: OnceLock<filament_exact::StorageLease>,
}

/// Native identity custody that a packed snapshot must preserve verbatim.
#[derive(Clone, Debug)]
pub(super) struct PackedStateMetadata {
    admission: Option<Arc<()>>,
    origin_indices: Option<ReferenceOriginIndices>,
    origin_writes: Option<Arc<ReferenceOriginWrites>>,
    canonical_key: Arc<KeyMemo>,
}

impl std::fmt::Debug for ModelSimState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ModelSimState")
            .field("state", &self.state)
            .field("provenance", &self.provenance)
            .finish()
    }
}

/// Weak identity of an immutable state version. A write replaces the key
/// memo, so reusing a prepared row never depends on addresses or key hashes.
pub(super) struct StateVersion(std::sync::Weak<KeyMemo>);

impl StateVersion {
    pub(super) fn matches(&self, state: &ModelSimState) -> bool {
        self.0.ptr_eq(&Arc::downgrade(&state.canonical_key))
    }
}

impl ModelSimState {
    pub(super) fn version(&self) -> StateVersion {
        StateVersion(Arc::downgrade(&self.canonical_key))
    }

    #[implements("FR-226-AC-9")]
    /// Admit directly owned model state/provenance for its containing native
    /// state row. Shared populations and the key memo terminate at handles.
    #[implements("FR-895-AC-54", "FR-895-AC-55")]
    pub(crate) fn admit_prefix_ownership(
        &self,
        scope: &super::key_budget::OwnershipScope<'_>,
    ) -> Result<(), super::ModelKeyError> {
        scope.visit()?;
        super::key_budget::own_model_state(self.state(), scope)?;
        scope.visit()?; // provenance enum, no imported/restored state inference
        if let Some(anchor) = self.anchor() {
            scope.visit()?;
            scope.text(|| &anchor.name)?;
        }
        if let Some(effect) = self.reached_by() {
            super::key_budget::own_effect(effect, scope)?;
        }
        scope.shared() // canonical_key Arc; never inspect its payload/cache
    }

    pub(super) fn new(state: ModelState, provenance: ModelStateProvenance) -> Self {
        Self {
            state,
            provenance,
            admission: None,
            origin_indices: None,
            origin_writes: None,
            canonical_key: Arc::default(),
        }
    }

    #[cfg(test)]
    pub(super) fn with_provenance(mut self, provenance: ModelStateProvenance) -> Self {
        self.provenance = provenance;
        self
    }

    pub(super) fn packed_metadata(&self) -> PackedStateMetadata {
        PackedStateMetadata {
            admission: self.admission.clone(),
            origin_indices: self.origin_indices.clone(),
            origin_writes: self.origin_writes.clone(),
            canonical_key: Arc::clone(&self.canonical_key),
        }
    }

    pub(super) fn from_packed_parts_with_metadata(
        state: ModelState,
        provenance: ModelStateProvenance,
        metadata: PackedStateMetadata,
    ) -> Self {
        Self {
            state,
            provenance,
            admission: metadata.admission,
            origin_indices: metadata.origin_indices,
            origin_writes: metadata.origin_writes,
            canonical_key: metadata.canonical_key,
        }
    }

    pub(super) fn anchored(state: ModelState, anchor: SelectedAnchor) -> Self {
        Self::new(
            state,
            ModelStateProvenance::Anchored {
                anchor,
                effect: None,
            },
        )
    }

    pub(super) fn bind_initial_owner(&mut self, owner: &Arc<()>) {
        debug_assert!(self.admission.is_none());
        self.admission = Some(owner.clone());
    }

    pub(super) fn copy_initial_admission(&self) -> Self {
        debug_assert!(self.admission.is_none());
        Self {
            canonical_key: Arc::default(),
            ..self.clone()
        }
    }

    pub(super) fn admitted_by(&self, owner: &Arc<()>) -> bool {
        self.admission
            .as_ref()
            .is_some_and(|source| Arc::ptr_eq(source, owner))
    }

    /// A restored state can lack admission metadata. An existing admission
    /// belongs exclusively to the model that issued it.
    #[ix_trace_rs::implements("FR-1097-AC-7")]
    pub(super) fn admitted_elsewhere(&self, owner: &Arc<()>) -> bool {
        self.admission.is_some() && !self.admitted_by(owner)
    }

    /// The original admission is the only source of initial custody. No
    /// arbitrary ModelState constructor can attach indices by equal contents.
    #[implements("FR-226-AC-9")]
    pub(super) fn anchored_admitted(
        state: ModelState,
        anchor: SelectedAnchor,
        environment: ObjectEnvironment,
    ) -> Self {
        let mut admitted = Self::anchored(state, anchor);
        admitted.origin_indices = Some(environment.into_reference_origin_indices());
        admitted
    }

    /// Borrow original backing and the exact native negative-write root.
    /// Registration through the shared origin/value ledgers is a separate
    /// required setup step before any diagnostic outgoing clone.
    #[implements("FR-226-AC-9")]
    pub(crate) fn origin_custody(
        &self,
    ) -> Option<(&ReferenceOriginIndices, Option<&Arc<ReferenceOriginWrites>>)> {
        self.origin_indices
            .as_ref()
            .map(|indices| (indices, self.origin_writes.as_ref()))
    }

    /// Test-only borrowed view of the original index and write-mask owners.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn product_test_origin_custody(
        &self,
    ) -> Option<(&ReferenceOriginIndices, Option<&Arc<ReferenceOriginWrites>>)> {
        self.origin_custody()
    }

    /// Clone the exact unchanged original state while removing only effect
    /// metadata. This is not an authentication path for a supplied new state.
    #[implements("FR-226-AC-9")]
    pub(super) fn clone_without_effect(&self) -> Self {
        let mut cloned = self.without_effect(self.state.clone());
        cloned.origin_indices = self.origin_indices.clone();
        cloned.origin_writes = self.origin_writes.clone();
        cloned
    }

    /// Write exactly one native field under the original COW owner. Even an
    /// equal-valued replacement or removal shadows the original field's P;
    /// unchanged fields retain their actual original index, without searching
    /// references or comparing completed Values.
    #[implements("FR-226-AC-9")]
    pub(super) fn write_field(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
        value: Option<StorageBox<Value>>,
    ) -> Option<()> {
        // Preserve the old state_mut key-memo reset even for an absent object.
        self.choose_field(population, object, field, || Some(value))
    }

    /// Original staged selection: detach/reset before running native nth,
    /// and do not evaluate the chooser at all for an absent holder.
    #[implements("FR-226-AC-9")]
    pub(super) fn choose_field(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
        choose: impl FnOnce() -> Option<Option<StorageBox<Value>>>,
    ) -> Option<()> {
        match self.choose_field_using(
            population,
            object,
            field,
            &mut preparation::PlainChoice,
            || Ok(choose()),
        ) {
            Ok(written) => written,
            Err(never) => match never {},
        }
    }

    #[implements("FR-226-AC-13")]
    fn choose_field_using<C: preparation::Choice>(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
        admission: &mut C,
        choose: impl FnOnce() -> Result<Option<Option<StorageBox<Value>>>, C::Error>,
    ) -> Result<Option<()>, C::Error> {
        admission.reset(self)?;
        let Some(row) = admission.object_mut(&mut self.state, population, object)? else {
            return Ok(None);
        };
        let Some(value) = choose()? else {
            return Ok(None);
        };
        admission.prepare_write(row, field, value.is_some())?;
        match value {
            Some(value) => {
                row.fields.insert(field.clone(), value);
            }
            None => {
                row.fields.remove(field);
            }
        }
        admission.shadow(self, population, object, field)?;
        Ok(Some(()))
    }

    #[implements("FR-226-AC-9")]
    fn shadow_field(&mut self, population: &DeclarationKey, object: &str, field: &DeclarationKey) {
        if self.origin_indices.is_none() {
            return;
        }
        preparation::shadow_plain(&mut self.origin_writes, population, object, field);
    }

    /// Reset only the memo for an original typed operation that performs no
    /// field write. This does not authorize arbitrary mutable state access.
    #[implements("FR-101-AC-2")]
    pub(super) fn reset_key_memo(&mut self) {
        self.canonical_key = Arc::default();
    }

    /// `state` as restored from its canonical key.
    pub(super) fn restored(state: ModelState) -> Self {
        Self::new(
            state,
            ModelStateProvenance::RestoredFromKey { effect: None },
        )
    }

    /// A current-state read of one authenticated C3 row. The original
    /// observation supplies its origin indices and any available anchor.
    pub(super) fn materialized_observation(
        state: ModelState,
        anchor: Option<SelectedAnchor>,
        origins: Option<&ReferenceOriginIndices>,
    ) -> Self {
        let mut reading = match anchor {
            Some(anchor) => Self::anchored(state, anchor),
            None => Self::restored(state),
        };
        reading.origin_indices = origins.cloned();
        reading
    }

    /// Fresh storage owned by the read-only wrapper above the decoded row.
    /// Cloning the existing origin indices only copies their Arc handles.
    pub(super) fn materialized_observation_bytes(handler: Option<&str>) -> u64 {
        filament_exact::length_amount(
            super::retained::arc_allocation(&KeyMemo::default())
                .saturating_add(handler.map_or(0, str::len)),
        )
    }

    pub(super) fn reached(
        &self,
        owner: &Arc<()>,
        state: ModelState,
        anchor: SelectedAnchor,
        effect: StepEffect,
    ) -> Self {
        let provenance = match self.provenance {
            ModelStateProvenance::Anchored { .. } => ModelStateProvenance::Anchored {
                anchor,
                effect: Some(effect),
            },
            ModelStateProvenance::RestoredFromKey { .. } => ModelStateProvenance::RestoredFromKey {
                effect: Some(effect),
            },
        };
        let mut next = Self::new(state, provenance);
        next.admission = self.admitted_by(owner).then(|| owner.clone());
        next
    }

    /// Native assignments only add empty-origin overrides. Preserve the
    /// independent mask from generated roots even after unrelated writes.
    #[cfg(test)]
    pub(super) fn reached_native(
        &self,
        owner: &Arc<()>,
        state: ModelState,
        anchor: SelectedAnchor,
        effect: StepEffect,
        indices: ReferenceOriginIndices,
    ) -> Self {
        let mut next = self.reached_with_origins(owner, state, anchor, effect, indices);
        next.origin_writes = self.origin_writes.clone();
        next
    }

    /// An ORIGINAL native application supplies its actual post-field origin
    /// product. Ordinary state constructors and semantic key lookup cannot.
    #[implements("FR-226-AC-9")]
    pub(super) fn reached_with_origins(
        &self,
        owner: &Arc<()>,
        state: ModelState,
        anchor: SelectedAnchor,
        effect: StepEffect,
        indices: ReferenceOriginIndices,
    ) -> Self {
        let mut next = self.reached(owner, state, anchor, effect);
        next.origin_indices = Some(indices);
        next
    }

    pub(super) fn without_effect(&self, state: ModelState) -> Self {
        let provenance = match &self.provenance {
            ModelStateProvenance::Anchored { anchor, .. } => ModelStateProvenance::Anchored {
                anchor: anchor.clone(),
                effect: None,
            },
            ModelStateProvenance::RestoredFromKey { .. } => {
                ModelStateProvenance::RestoredFromKey { effect: None }
            }
        };
        let mut next = Self::new(state, provenance);
        next.admission = self.admission.clone();
        next
    }

    /// The population state, to write. The key memoized for the state before
    /// the write, and shared with its clones, is not this state's.
    #[cfg(test)]
    #[implements("FR-226-AC-9")]
    pub(super) fn state_mut(&mut self) -> &mut ModelState {
        self.admission = None;
        self.origin_indices = None;
        self.origin_writes = None;
        self.canonical_key = Arc::default();
        &mut self.state
    }

    /// The closed population state, owned.
    pub(super) fn into_state(self) -> ModelState {
        self.state
    }

    /// Access the outer directory without changing the state's metadata.
    /// The product archive is responsible for returning the original handles
    /// before publishing a restored state.
    pub(super) fn population_directory(
        &mut self,
    ) -> &mut BTreeMap<DeclarationKey, Arc<StateObjects>> {
        &mut self.state.populations
    }

    /// The memoized canonical key, made by `encode` from the state when none
    /// is held.
    ///
    /// # Errors
    ///
    /// The refusal of `encode`; nothing is memoized then.
    #[implements("FR-101-AC-2")]
    pub(super) fn memoized_key<E>(
        &self,
        encode: impl FnOnce(&ModelState) -> Result<StateKey, E>,
    ) -> Result<&StateKey, E> {
        self.memoize_key(|state| encode(state).map(|key| (key, None)))
    }

    fn memoize_key<E>(
        &self,
        encode: impl FnOnce(&ModelState) -> Result<(StateKey, Option<filament_exact::StorageLease>), E>,
    ) -> Result<&StateKey, E> {
        if let Some(key) = self.canonical_key.key.get() {
            return Ok(key.as_ref());
        }
        let _encoding = self
            .canonical_key
            .encoding
            .lock()
            .expect("state key memo lock");
        if let Some(key) = self.canonical_key.key.get() {
            return Ok(key.as_ref());
        }
        let (key, lease) = encode(&self.state)?;
        if let Some(lease) = lease {
            let _ = self.canonical_key.lease.set(lease);
        }
        Ok(self
            .canonical_key
            .key
            .get_or_init(|| Arc::new(key))
            .as_ref())
    }

    /// Whether this state and `other` hold one key memo.
    #[cfg(test)]
    pub(super) fn shares_key_memo(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.canonical_key, &other.canonical_key)
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn admit_mutation_memo(
        &self,
        policy: &dyn super::key_budget::KeyPolicy,
    ) -> Result<(), ExpansionFailure> {
        let memo = KeyMemo::default();
        let bytes = super::retained::arc_allocation(&memo);
        if bytes == usize::MAX {
            return Err(policy.fail(super::ModelKeyError::SizeOverflow));
        }
        policy.admit(bytes)
    }

    /// Current storage, including room for the canonical key's control blocks.
    /// The task memo must populate missing keys before its final admission.
    ///
    /// `None` when the state cannot be measured, so it is not retained.
    ///
    /// # Errors
    /// The stop of measuring a held value.
    #[implements("FR-277-AC-1")]
    pub fn retained_bytes(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<usize>, filament_exact::Stop> {
        let Some(metadata) = self.packed_metadata_retained_bytes(bounds, storage)? else {
            return Ok(None);
        };
        let bytes = std::mem::size_of::<Self>()
            .saturating_add(super::retained::model(&self.state, bounds, storage)?)
            .saturating_add(metadata);
        Ok((bytes != usize::MAX).then_some(bytes))
    }

    /// Retained bytes of the native model payload, excluding simulation provenance.
    #[implements("FR-101-AC-22", "FR-277-AC-1")]
    pub fn native_payload_retained_bytes(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<usize>, filament_exact::Stop> {
        let bytes = super::retained::model(&self.state, bounds, storage)?;
        Ok((bytes != usize::MAX).then_some(bytes))
    }

    /// Retained backing reachable from a packed snapshot's custody handles.
    #[implements("FR-101-AC-22", "FR-277-AC-1")]
    pub(super) fn packed_metadata_retained_bytes(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<usize>, filament_exact::Stop> {
        let custody = match self.origin_custody() {
            Some((indices, writes)) => {
                super::retained::origin_custody(indices, writes, bounds, storage)?
            }
            None => Some(0),
        };
        let Some(custody) = custody else {
            return Ok(None);
        };
        let effect = match self.reached_by() {
            Some(effect) => super::retained::effect(effect, bounds, storage)?,
            None => 0,
        };
        let bytes = custody
            .saturating_add(self.anchor().map_or(0, |anchor| anchor.name.capacity()))
            .saturating_add(effect)
            .saturating_add(std::mem::size_of::<KeyMemo>())
            .saturating_add(std::mem::size_of::<StateKey>())
            .saturating_add(6 * std::mem::size_of::<usize>())
            .saturating_add(std::mem::align_of::<std::sync::atomic::AtomicUsize>() - 1)
            .saturating_add(
                self.canonical_key
                    .key
                    .get()
                    .map_or(0, |key| key.as_bytes().len()),
            );
        Ok((bytes != usize::MAX).then_some(bytes))
    }

    /// The closed population state.
    pub fn state(&self) -> &ModelState {
        &self.state
    }

    /// The state's admitted provenance, including explicit key restoration.
    pub fn provenance(&self) -> &ModelStateProvenance {
        &self.provenance
    }

    /// The actual initialization or handler anchor. A restored state has none.
    pub fn anchor(&self) -> Option<&SelectedAnchor> {
        match &self.provenance {
            ModelStateProvenance::Anchored { anchor, .. } => Some(anchor),
            ModelStateProvenance::RestoredFromKey { .. } => None,
        }
    }

    /// Require actual observation provenance for an API that consumes an anchor.
    ///
    /// # Errors
    /// A key-restored state has no initialization or handler provenance.
    pub fn required_anchor(&self) -> Result<&SelectedAnchor, ExpansionFailure> {
        self.anchor().ok_or_else(|| {
            walk::stop(CatalogCode::new(
                "invalid_runtime_input",
                "missing-required-artifact",
            ))
        })
    }

    /// The actual step that reached the state, absent when none was executed.
    pub fn reached_by(&self) -> Option<&StepEffect> {
        match &self.provenance {
            ModelStateProvenance::Anchored { effect, .. }
            | ModelStateProvenance::RestoredFromKey { effect } => effect.as_ref(),
        }
    }
}
