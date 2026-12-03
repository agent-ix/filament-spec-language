// SPDX-License-Identifier: AGPL-3.0-or-later
//! Custody of the original admitted origin indices, without another copy of
//! the environment's semantic values, closure or population tables.

use ix_trace_rs::implements;
use std::sync::Arc;

use filament_exact::{IntegerDecimalBudget, NodeKey, ObjectReference, ReservationDenied};
use filament_semantic_value::declaration::FieldRef;

use super::{
    ContextReferenceOriginIndex, FieldReferenceOriginIndex, ObjectEnvironment,
    ReferenceOriginPopulationCatalog, ReferenceOriginStorageSink, ReferenceOriginWrites,
    ReferenceOrigins,
};

/// The actual admitted index roots, moved only by their original owner.
/// Fields are private: no independent map or inferred population can create
/// this product. An ordinary Clone shares those same allocations.
#[derive(Clone, Debug)]
pub struct ReferenceOriginIndices {
    pub(super) fields: Option<Arc<FieldReferenceOriginIndex>>,
    pub(super) delta: Option<Arc<FieldReferenceOriginIndex>>,
    pub(super) contexts: Option<Arc<ContextReferenceOriginIndex>>,
    pub(super) populations: Arc<ReferenceOriginPopulationCatalog>,
}

/// Same-owner storage admission for these original index allocations.
///
/// A fresh enter must fund/pin the actual Arc before its children are walked;
/// an already retained allocation still owes its outgoing reference. The
/// caller must roll back ALL newly acquired pins if any child walk fails.
pub trait ReferenceOriginIndexStorageSink: ReferenceOriginStorageSink {
    /// Admit the original base/delta index root. Content equality never makes
    /// a different allocation free; only actual shared storage may return false.
    fn enter_field_index(
        &mut self,
        index: &Arc<FieldReferenceOriginIndex>,
    ) -> Result<bool, Self::Error>;

    /// Admit the original context index under the same root ownership rule.
    fn enter_context_index(
        &mut self,
        index: &Arc<ContextReferenceOriginIndex>,
    ) -> Result<bool, Self::Error>;
    /// Admit the SAME original declaration/population pairing catalog.
    fn enter_population_catalog(
        &mut self,
        catalog: &Arc<ReferenceOriginPopulationCatalog>,
    ) -> Result<bool, Self::Error>;

    /// Admit the actual negative-write mask root; this creates no evidence.
    fn enter_write_mask(
        &mut self,
        writes: &Arc<ReferenceOriginWrites>,
    ) -> Result<bool, Self::Error>;
    /// Visit this original field's actual selected view. The default is the
    /// SAME original backing/locus traversal, with unchanged events. A private
    /// constructor continuation may scope its policy to this actual entry.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn field_origins(&mut self, origins: &ReferenceOrigins) -> Result<(), Self::Error>
    where
        Self: Sized,
    {
        origins.visit_retained_storage(self)
    }
}

impl ObjectEnvironment {
    /// Borrowing the original observation may share its actual metadata roots
    /// under the ordinary native policy. This never copies semantic values or
    /// authenticates a caller-built state by equality.
    #[implements("FR-226-AC-9")]
    pub fn reference_origin_indices(&self) -> ReferenceOriginIndices {
        ReferenceOriginIndices {
            fields: self.field_origins.clone(),
            delta: self.field_origin_delta.clone(),
            contexts: self.context_origins.clone(),
            populations: Arc::clone(&self.population_provenance),
        }
    }

    /// Move the admitted origin roots out of this original environment.
    /// Unrelated semantic values and closure storage are dropped normally;
    /// no second observer, normalization, index or reference search runs.
    #[implements("FR-226-AC-9")]
    pub fn into_reference_origin_indices(self) -> ReferenceOriginIndices {
        ReferenceOriginIndices {
            fields: self.field_origins,
            delta: self.field_origin_delta,
            contexts: self.context_origins,
            populations: self.population_provenance,
        }
    }

    /// Share only the actual original metadata roots with funded outgoing
    /// handles. The SAME caller must already have registered their payloads.
    ///
    /// # Errors
    /// The first original handle/work admission denial, unchanged.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn reference_origin_indices_with_budget(
        &self,
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<ReferenceOriginIndices, ReservationDenied> {
        clone_indices(
            &self.field_origins,
            &self.field_origin_delta,
            &self.context_origins,
            &self.population_provenance,
            budget,
        )
    }

    /// Borrow the actual environment's original metadata roots without
    /// extracting/cloning an index product or creating another table. The
    /// SAME original visitor drives liveness/admission, chosen by its caller.
    ///
    /// # Errors
    /// Original sink error unchanged, before any later metadata is inspected.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn visit_reference_origin_storage<S: ReferenceOriginIndexStorageSink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        visit_indices(
            self.field_origins.as_ref(),
            self.field_origin_delta.as_ref(),
            self.context_origins.as_ref(),
            &self.population_provenance,
            sink,
        )
    }

    #[implements("FR-226-AC-9")]
    pub(crate) fn with_reference_origin_indices(mut self, indices: ReferenceOriginIndices) -> Self {
        self.field_origins = indices.fields;
        self.field_origin_delta = indices.delta;
        self.context_origins = indices.contexts;
        self.population_provenance = indices.populations;
        self
    }
}

#[implements("FR-226-AC-9")]
pub(super) fn field_origins_in<'a>(
    fields: Option<&'a Arc<FieldReferenceOriginIndex>>,
    delta: Option<&'a Arc<FieldReferenceOriginIndex>>,
    population: &NodeKey,
    owner: &str,
    field: &FieldRef,
) -> Option<&'a ReferenceOrigins> {
    if let Some(origins) = delta
        .and_then(|index| index.get(population))
        .and_then(|owners| owners.get(owner))
        .and_then(|fields| fields.get(field))
    {
        return Some(origins);
    }
    fields?.get(population)?.get(owner)?.get(field)
}

impl ReferenceOriginIndices {
    /// Whether these products retain the SAME four actual native roots.
    /// Allocation-free cache discrimination only: different backing does not
    /// prove semantic inequality, and equal Values cannot establish sharing.
    #[must_use]
    #[implements("FR-226-AC-9")]
    pub fn shares_storage_with(&self, other: &Self) -> bool {
        fn same<T>(left: &Option<Arc<T>>, right: &Option<Arc<T>>) -> bool {
            match (left, right) {
                (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                (None, None) => true,
                (Some(_), None) | (None, Some(_)) => false,
            }
        }
        same(&self.fields, &other.fields)
            && same(&self.delta, &other.delta)
            && same(&self.contexts, &other.contexts)
            && Arc::ptr_eq(&self.populations, &other.populations)
    }

    /// The native delta constructor shares exactly these immutable input
    /// roots. This is actual storage identity, never equality of contents.
    #[must_use]
    #[implements("FR-226-AC-9")]
    pub fn shares_unchanged_delta_inputs_with(&self, original: &Self) -> bool {
        same_index_root(&self.fields, &original.fields)
            && same_index_root(&self.contexts, &original.contexts)
            && Arc::ptr_eq(&self.populations, &original.populations)
    }

    /// Visit ONLY this product's actual delta through the SAME original
    /// field-index traversal. This grants no provenance/admission; the caller
    /// must validate its actual controlled native constructor scope separately.
    ///
    /// # Errors
    /// The original sink's first refusal, unchanged.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn visit_delta_storage<S: ReferenceOriginIndexStorageSink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        visit_field_index(self.delta.as_ref(), sink)
    }

    /// Move this exact original-producer product onto its SAME newly observed
    /// environment. Objects, values, membership and extents are untouched.
    /// This transports metadata; a raw public environment/product is not
    /// authentication. Native consumers still require actual ModelSystem
    /// lineage and the exact retained observation authority.
    #[must_use]
    #[implements("FR-226-AC-9")]
    pub fn install(self, environment: ObjectEnvironment) -> ObjectEnvironment {
        environment.with_reference_origin_indices(self)
    }

    /// Read the original holder/field selection, including an explicit empty
    /// delta overriding the original backing. No completed Value is inspected.
    #[implements("FR-226-AC-9")]
    pub fn field_reference_origins(
        &self,
        population: &NodeKey,
        owner: &str,
        field: &FieldRef,
    ) -> Option<&ReferenceOrigins> {
        field_origins_in(
            self.fields.as_ref(),
            self.delta.as_ref(),
            population,
            owner,
            field,
        )
    }

    /// Read an original explicitly admitted context field.
    #[implements("FR-226-AC-9")]
    pub fn context_field_reference_origins(
        &self,
        owner: &ObjectReference,
        field: &FieldRef,
    ) -> Option<&ReferenceOrigins> {
        self.contexts.as_ref()?.get(owner)?.get(field)
    }

    /// Borrow the original node paired with this explicitly admitted
    /// declaration. This does not search reference values or membership.
    ///
    /// # Errors
    /// The original work callback's first refusal, unchanged.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn population_node_with_work<E>(
        &self,
        declaration: &filament_checked::key::DeclarationKey,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&NodeKey>, E> {
        let mut rows = self.populations.values();
        loop {
            work(1)?;
            let Some(row) = rows.next() else {
                return Ok(None);
            };
            if crate::model::key::declaration_equal_with_work(row.declaration(), declaration, work)?
            {
                return Ok(Some(row.node()));
            }
        }
    }

    /// Copy only the actual outgoing root handles, after their backing has
    /// been registered by the same storage sink/retainer. This does not fund
    /// an index's payload, keys, entries or nested origin backing again.
    ///
    /// # Errors
    /// The original caller denial; earlier admitted references remain charged.
    #[implements("FR-226-AC-13")]
    pub fn try_clone_with_budget(
        &self,
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<Self, ReservationDenied> {
        clone_indices(
            &self.fields,
            &self.delta,
            &self.contexts,
            &self.populations,
            budget,
        )
    }

    /// Visit the SAME full original storage, including base entries shadowed
    /// by delta rows. All four roots stay alive; an empty shadow has a real
    /// original entry and locus even when it has no selected population.
    ///
    /// # Errors
    /// The first original sink failure, unchanged and before any later step.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn visit_retained_storage<S: ReferenceOriginIndexStorageSink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        visit_indices(
            self.fields.as_ref(),
            self.delta.as_ref(),
            self.contexts.as_ref(),
            &self.populations,
            sink,
        )
    }
}

/// Visit the actual retained negative mask through the SAME original sink.
/// Every original key/string/entry is borrowed; no semantic value is read.
///
/// # Errors
/// The sink's first original failure. Fresh root pins must roll back with
/// the caller's original transaction if a later child visit is denied.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub fn visit_reference_origin_writes<S: ReferenceOriginIndexStorageSink>(
    writes: &Arc<ReferenceOriginWrites>,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.visit()?;
    if !sink.enter_write_mask(writes)? {
        return Ok(());
    }
    sink.tree_entries(
        writes.len(),
        256,
        std::alloc::Layout::new::<(
            filament_checked::key::DeclarationKey,
            String,
            filament_checked::key::DeclarationKey,
        )>(),
    )?;
    let mut entries = writes.iter();
    loop {
        sink.visit()?;
        let Some((population, owner, field)) = entries.next() else {
            break;
        };
        sink.owned_text(&population.package)?;
        sink.owned_text(&population.node)?;
        sink.owned_text(owner)?;
        sink.owned_text(&field.package)?;
        sink.owned_text(&field.node)?;
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
fn clone_indices(
    fields: &Option<Arc<FieldReferenceOriginIndex>>,
    delta: &Option<Arc<FieldReferenceOriginIndex>>,
    contexts: &Option<Arc<ContextReferenceOriginIndex>>,
    populations: &Arc<ReferenceOriginPopulationCatalog>,
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<ReferenceOriginIndices, ReservationDenied> {
    fn copy<T>(
        original: &Option<Arc<T>>,
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<Option<Arc<T>>, ReservationDenied> {
        match original {
            Some(index) => {
                budget.work(1)?;
                budget.reserve(8)?;
                Ok(Some(Arc::clone(index)))
            }
            None => Ok(None),
        }
    }
    Ok(ReferenceOriginIndices {
        fields: copy(fields, budget)?,
        delta: copy(delta, budget)?,
        contexts: copy(contexts, budget)?,
        populations: {
            budget.work(1)?;
            budget.reserve(8)?;
            Arc::clone(populations)
        },
    })
}

#[implements("FR-226-AC-9")]
fn same_index_root<T>(left: &Option<Arc<T>>, right: &Option<Arc<T>>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => Arc::ptr_eq(left, right),
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn visit_field_index<S: ReferenceOriginIndexStorageSink>(
    root: Option<&Arc<FieldReferenceOriginIndex>>,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.visit()?;
    let Some(index) = root else {
        return Ok(());
    };
    if !sink.enter_field_index(index)? {
        return Ok(());
    }
    super::retained::tree_entries(index, sink)?;
    let mut populations = index.iter();
    loop {
        sink.visit()?;
        let Some((population, objects)) = populations.next() else {
            break;
        };
        sink.node(population)?;
        super::retained::tree_entries(objects, sink)?;
        let mut objects = objects.iter();
        loop {
            sink.visit()?;
            let Some((owner, fields)) = objects.next() else {
                break;
            };
            sink.owned_text(owner)?;
            super::retained::tree_entries(fields, sink)?;
            let mut fields = fields.iter();
            loop {
                sink.visit()?;
                let Some((field, origins)) = fields.next() else {
                    break;
                };
                super::retained::visit_field(field, sink)?;
                sink.field_origins(origins)?;
            }
        }
    }
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn visit_indices<S: ReferenceOriginIndexStorageSink>(
    fields: Option<&Arc<FieldReferenceOriginIndex>>,
    delta: Option<&Arc<FieldReferenceOriginIndex>>,
    contexts: Option<&Arc<ContextReferenceOriginIndex>>,
    populations: &Arc<ReferenceOriginPopulationCatalog>,
    sink: &mut S,
) -> Result<(), S::Error> {
    visit_field_index(fields, sink)?;
    visit_field_index(delta, sink)?;
    sink.visit()?;
    if let Some(index) = contexts {
        if sink.enter_context_index(index)? {
            super::retained::tree_entries(index, sink)?;
            let mut contexts = index.iter();
            loop {
                sink.visit()?;
                let Some((owner, fields)) = contexts.next() else {
                    break;
                };
                sink.node(owner.universe().root_type())?;
                sink.effective(owner.object_type())?;
                sink.text(owner.object().as_str())?;
                super::retained::tree_entries(fields, sink)?;
                let mut fields = fields.iter();
                loop {
                    sink.visit()?;
                    let Some((field, origins)) = fields.next() else {
                        break;
                    };
                    super::retained::visit_field(field, sink)?;
                    origins.visit_retained_storage(sink)?;
                }
            }
        }
    }
    sink.visit()?;
    if sink.enter_population_catalog(populations)? {
        super::retained::tree_entries(populations, sink)?;
        let mut populations = populations.iter();
        loop {
            sink.visit()?;
            let Some((key, population)) = populations.next() else {
                break;
            };
            sink.node(key)?;
            sink.owned_text(&population.declaration().package)?;
            sink.owned_text(&population.declaration().node)?;
            sink.node(population.node())?;
            sink.sequence(
                population.member_types.len(),
                population.member_types.capacity(),
                std::mem::size_of::<(filament_exact::EffectiveId, filament_exact::UniverseId)>(),
            )?;
            let mut members = population.member_types().iter();
            loop {
                sink.visit()?;
                let Some((identity, universe)) = members.next() else {
                    break;
                };
                sink.effective(identity)?;
                sink.node(universe.root_type())?;
            }
        }
    }
    Ok(())
}
