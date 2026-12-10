// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native productions and their jointly readable ancestor projection.

use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{Charge, ChargePoint, Integer, ObjectReference, Value};
use fsl_foundation::budget::DiagnosticBudget;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::origins::LogicalOriginRetention;
use super::values::{NativeValues, ValueIndex};
use crate::simulation::model::ModelKeyError;
use crate::simulation::EncodingRefusal;

/// A private evidence reference, never a runtime occurrence ordinal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ProducerIndex(pub(super) usize);

/// The native root that actually produced a binding. A capture is identified
/// by its authored position, not by the captured value or a population guess.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Site {
    Over,
    Activation,
    Start,
    Capture(usize),
    RoleObject { role: usize, object: usize },
    RegistrationCapture { template: usize, index: usize },
    ActivationCapture { template: usize, index: usize },
    CompensationRecord { template: usize },
    RecoveryRecord { template: usize },
    Control(ProtocolNodeId),
}

/// One actual production. Parents are the exact readable projection supplied
/// to that invocation, so an alternative cannot acquire an ancestor from a
/// different invocation after promotion. Rebinding creates another entry;
/// fork inheritance copies the index and keeps this entry unchanged.
struct Producer {
    site: Site,
    value: Option<ValueIndex>,
    origins: ReferenceOrigins,
    parents: Vec<Binding>,
}

/// Shared by all compatible and alternative configurations in one request.
/// Both ledgers borrow the same owner; neither a frame nor an item can reset
/// the grant or substitute its own accounting counter.
pub(super) struct Producers<'owner> {
    owner: &'owner DiagnosticBudget,
    values: NativeValues<'owner>,
    origins: LogicalOriginRetention<'owner>,
    produced: Vec<Option<Producer>>,
}

impl<'owner> Producers<'owner> {
    #[implements("FR-226-AC-13")]
    pub(super) fn shares_owner_with(&self, owner: &DiagnosticBudget) -> bool {
        self.owner.shares_owner_with(owner)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn new(owner: &'owner DiagnosticBudget) -> Self {
        Self {
            owner,
            values: NativeValues::new(owner),
            origins: LogicalOriginRetention::new(owner),
            produced: Vec::new(),
        }
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_reference(
        &mut self,
        value: &ObjectReference,
    ) -> Result<(), ProjectionStop> {
        self.values.retain_prepared_reference(value)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn retain_contracts(
        &mut self,
        contracts: &std::sync::Arc<std::collections::BTreeSet<filament_exact::NodeKey>>,
    ) -> Result<(), ProjectionStop> {
        self.values.retain_contracts(contracts)
    }

    /// Lend an actual prepared node to the same borrowed-root storage walker,
    /// without charging a native outgoing copy that this collector never makes.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_node(
        &mut self,
        node: &filament_exact::NodeKey,
    ) -> Result<(), ProjectionStop> {
        self.values.retain_prepared_node(node)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_value(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        self.values.retain_prepared_value(value)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_type(
        &mut self,
        value: &filament_exact::ValueType,
    ) -> Result<(), ProjectionStop> {
        self.values.retain_prepared_type(value)
    }

    /// Register only actual origin metadata held by the original O.
    pub(super) fn retain_origin_environment(
        &mut self,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    ) -> Result<(), ProjectionStop> {
        self.origins
            .register_environment_inputs(environment, self.values.retained_inputs())
    }

    /// Register actual original observation custody before a paid observer
    /// shares its metadata roots. No origin evidence is inferred or copied.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn retain_origin_indices(
        &mut self,
        indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        writes: Option<
            &std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        >,
    ) -> Result<(), ProjectionStop> {
        self.origins
            .register_indices_with_retainer(indices, writes, self.values.retained_inputs())
    }

    /// Move the actual evaluator's result and metadata. The caller supplies
    /// only native data and readable roots, never a claimed byte estimate.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn promote(
        &mut self,
        site: Site,
        value: Option<Value>,
        origins: ReferenceOrigins,
        parents: &[Binding],
    ) -> Result<ProducerIndex, ProjectionStop> {
        work(self.owner)?;
        self.origins.retain(&origins, &mut self.values)?;
        let value = value.map(|value| self.values.promote(value)).transpose()?;
        self.insert(site, value, origins, parents)
    }

    /// Retain the original native reference and the caller's actual origins.
    /// A role-universe binding neither infers population provenance from its
    /// reference nor creates a temporary native copy before admission.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn promote_reference(
        &mut self,
        site: Site,
        reference: &ObjectReference,
        origins: ReferenceOrigins,
        parents: &[Binding],
    ) -> Result<ProducerIndex, ProjectionStop> {
        work(self.owner)?;
        self.origins.retain(&origins, &mut self.values)?;
        let value = self.values.copy_reference(reference)?;
        self.insert(site, Some(value), origins, parents)
    }

    /// Consume the actual model choice callback by move. Both its Value and
    /// origins came directly from THIS request's controlled constructors; no
    /// new owned payload or origins handle is copied at this handoff.
    #[implements("FR-226-AC-13")]
    pub(super) fn promote_choice(
        &mut self,
        site: Site,
        value: Value,
        origins: ReferenceOrigins,
        parents: &[Binding],
    ) -> Result<ProducerIndex, ProjectionStop> {
        work(self.owner)?;
        let value = self.values.accept_constructed_choice(value)?;
        self.insert(site, Some(value), origins, parents)
    }

    /// Borrowed native operation results are copied only after the SAME arena
    /// admits their original representation. Void results stay genuinely absent.
    pub(super) fn promote_borrowed(
        &mut self,
        site: Site,
        value: Option<&Value>,
        origins: &ReferenceOrigins,
        parents: &[Binding],
    ) -> Result<ProducerIndex, ProjectionStop> {
        work(self.owner)?;
        self.origins.retain(origins, &mut self.values)?;
        let value = value
            .map(|value| self.values.copy_from(value))
            .transpose()?;
        self.insert(site, value, origins.clone(), parents)
    }

    /// This callback owns the original raw chooser-to-backing construction.
    /// Only this path may adopt its actual newly built backing as already paid.
    pub(super) fn construct_origins(
        &mut self,
        occurrences: Vec<fsl_semantics::model::object_environment::ReferenceOccurrence>,
    ) -> Result<ReferenceOrigins, ProjectionStop> {
        self.origins.construct(occurrences, &mut self.values)
    }

    pub(super) fn receiver_origins(
        &mut self,
        population: &filament_exact::NodeKey,
    ) -> Result<ReferenceOrigins, ProjectionStop> {
        self.origins
            .construct_receiver(population, &mut self.values)
    }

    pub(super) fn construct_value(
        &mut self,
        build: &mut crate::simulation::model::DiagnosticValueBuild<'_>,
        session: filament_eval::SessionLimits,
    ) -> Result<Option<Value>, super::values::ValueConstructionStop> {
        self.values
            .construct_value_with_origins(&mut self.origins, build, session)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn with_metadata_admission<T>(
        &mut self,
        build: impl FnOnce(&mut dyn crate::simulation::model::DiagnosticValueAdmission) -> T,
    ) -> Result<T, ProjectionStop> {
        self.values
            .with_metadata_admission(&mut self.origins, build)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn with_copy_inputs<T>(
        &mut self,
        build: impl FnOnce(&mut dyn fsl_foundation::budget::DiagnosticPreparationBudget) -> T,
    ) -> Result<T, ProjectionStop> {
        self.values.with_copy_inputs(build)
    }

    pub(super) fn retain_prepared_enum_members(
        &mut self,
        index: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), ProjectionStop> {
        self.values.retain_prepared_enum_members(index)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn types_equal(
        &self,
        left: &filament_exact::ValueType,
        right: &filament_exact::ValueType,
    ) -> Result<bool, ProjectionStop> {
        self.values.types_equal(left, right)
    }

    pub(super) fn copy_effective(
        &mut self,
        identity: &filament_exact::EffectiveId,
    ) -> Result<filament_exact::EffectiveId, ProjectionStop> {
        self.values.retain_origin_effective(identity)?;
        Ok(identity.clone())
    }

    /// The actual runtime frame copier uses this SAME full native retainer
    /// before cloning an existing Value; no copy or output adoption occurs.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_state_fields(
        &mut self,
        fields: &std::sync::Arc<Vec<fsl_semantics::model::state::StateField>>,
    ) -> Result<(), ProjectionStop> {
        self.values.retain_state_fields(fields)
    }

    pub(super) fn admit_value_copy(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        self.values.admit_value_copy(value)
    }

    /// Copy the caller's actual origin view, backing and locus after SAME
    /// owner admission. No population is inferred or replaced by this copy.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn copy_origins(
        &mut self,
        origins: &ReferenceOrigins,
    ) -> Result<ReferenceOrigins, ProjectionStop> {
        self.origins.copy(origins, &mut self.values)
    }

    fn insert(
        &mut self,
        site: Site,
        value: Option<ValueIndex>,
        origins: ReferenceOrigins,
        parents: &[Binding],
    ) -> Result<ProducerIndex, ProjectionStop> {
        let parent_bytes = u64::try_from(parents.len())
            .ok()
            .and_then(|n| n.checked_mul(16))
            .and_then(|n| n.checked_add(256 + 8 + 8 + 8))
            .ok_or_else(overflow)?;
        self.owner
            .retain(parent_bytes)
            .map_err(ProjectionStop::Owned)?;
        let mut readable = Vec::new();
        readable
            .try_reserve_exact(parents.len())
            .map_err(|_| allocation(parent_bytes))?;
        self.produced
            .try_reserve_exact(1)
            .map_err(|_| allocation(parent_bytes))?;
        readable.extend_from_slice(parents);
        let index = ProducerIndex(self.produced.len());
        self.produced.push(Some(Producer {
            site,
            value,
            origins,
            parents: readable,
        }));
        Ok(index)
    }

    /// Rebind the exact immutable datum and origin backing of a queued send.
    /// A new receive occurrence has its own parents, including that send, even
    /// when the sender's visible binding has since changed or been retired.
    pub(super) fn derive(
        &mut self,
        site: Site,
        source: ProducerIndex,
        parents: &[Binding],
    ) -> Result<Option<ProducerIndex>, ProjectionStop> {
        work(self.owner)?;
        let Some(source) = self.produced.get(source.0).and_then(Option::as_ref) else {
            return Ok(None);
        };
        let value = source.value;
        self.origins.retain(&source.origins, &mut self.values)?;
        let origins = source.origins.clone();
        self.insert(site, value, origins, parents).map(Some)
    }

    /// Build one native frame datum from its actual producer. The caller may
    /// not replace missing or rejected producers by a stale prior value.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn frame_value(
        &mut self,
        index: ProducerIndex,
    ) -> Result<Option<(Option<Value>, ReferenceOrigins)>, ProjectionStop> {
        work(self.owner)?;
        let Some(producer) = self.produced.get(index.0).and_then(Option::as_ref) else {
            return Ok(None);
        };
        self.origins
            .copy_with(&producer.origins, &mut self.values, |values| {
                producer
                    .value
                    .map(|index| values.frame_value(index))
                    .transpose()
                    .map(Option::flatten)
            })
            .map(Some)
    }

    /// Borrow the exact native datum through a separately paid strong holder.
    /// This lets a static owner inspect it while the same arena is mutably
    /// loaned for its temporary construction; no Value metadata is copied.
    pub(super) fn reference(
        &self,
        index: ProducerIndex,
    ) -> Result<Option<std::sync::Arc<Value>>, ProjectionStop> {
        work(self.owner)?;
        match self.produced.get(index.0).and_then(Option::as_ref) {
            Some(producer) => match producer.value {
                Some(index) => self.values.reference(index),
                None => Ok(None),
            },
            None => Ok(None),
        }
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn value(&self, index: ProducerIndex) -> Result<Option<&Value>, ProjectionStop> {
        work(self.owner)?;
        match self.produced.get(index.0).and_then(Option::as_ref) {
            Some(producer) => match producer.value {
                Some(index) => self.values.value(index),
                None => Ok(None),
            },
            None => Ok(None),
        }
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn retain_node(
        &mut self,
        node: &filament_exact::NodeKey,
    ) -> Result<(), ProjectionStop> {
        self.values.retain_origin_node(node)
    }

    /// Follow only the immutable producer edges of actual surviving contexts.
    /// Native indices are never reused; a dead record becomes a tombstone only
    /// after both native storage ledgers have completed their funded mark pass.
    #[implements("FR-226-AC-13")]
    pub(super) fn collect(
        &mut self,
        roots: &[ProducerIndex],
        baseline: &super::values::BaselineRoots<'_>,
    ) -> Result<(), super::native::Stop> {
        use super::driver;
        use crate::simulation::protocol::ProtocolRefusal;
        let mut marked = driver::reserve(self.produced.len(), 1, self.owner)?;
        marked.resize(self.produced.len(), false);
        let mut pending = driver::capacity(self.produced.len(), self.owner)?;
        let mut mark = |index: ProducerIndex| -> Result<(), super::native::Stop> {
            driver::work(self.owner, 1)?;
            if self
                .produced
                .get(index.0)
                .and_then(Option::as_ref)
                .is_none()
            {
                return Err(ProtocolRefusal::fault("a-live-producer-root-is-retained").into());
            }
            let entry = marked.get_mut(index.0).ok_or_else(|| {
                ProtocolRefusal::fault("a-live-producer-mark-has-its-native-index")
            })?;
            if !*entry {
                *entry = true;
                driver::push_ready(&mut pending, index, 8, self.owner)?;
            }
            Ok(())
        };
        for root in roots {
            mark(*root)?;
        }
        while let Some(index) = pending.pop() {
            let producer = self
                .produced
                .get(index.0)
                .and_then(Option::as_ref)
                .ok_or_else(|| ProtocolRefusal::fault("a-live-producer-has-its-original-record"))?;
            driver::work(self.owner, producer.parents.len())?;
            for parent in &producer.parents {
                let Binding::Produced(parent) = parent else {
                    continue;
                };
                if self
                    .produced
                    .get(parent.0)
                    .and_then(Option::as_ref)
                    .is_none()
                {
                    return Err(ProtocolRefusal::fault("a-live-producer-parent-is-retained").into());
                }
                let entry = marked.get_mut(parent.0).ok_or_else(|| {
                    ProtocolRefusal::fault("a-live-producer-parent-has-its-native-index")
                })?;
                if !*entry {
                    *entry = true;
                    driver::push_ready(&mut pending, *parent, 8, self.owner)?;
                }
            }
        }
        let mut live_values = driver::capacity(self.produced.len(), self.owner)?;
        let mut live_origins = driver::capacity(self.produced.len(), self.owner)?;
        for (producer, live) in self.produced.iter().zip(&marked) {
            driver::work(self.owner, 1)?;
            if !*live {
                continue;
            }
            let producer = producer.as_ref().ok_or_else(|| {
                ProtocolRefusal::fault("a-marked-producer-has-its-original-record")
            })?;
            if let Some(value) = producer.value {
                driver::push_ready(&mut live_values, value, 8, self.owner)?;
            }
            driver::push_ready(&mut live_origins, &producer.origins, 8, self.owner)?;
        }
        self.values
            .collect(&live_values, &live_origins, baseline, &mut self.origins)?;
        // No original root or backing is released on a failed mark.
        for (producer, live) in self.produced.iter_mut().zip(marked) {
            if !live {
                *producer = None;
            }
        }
        Ok(())
    }

    /// Compare actual live data only after a bijection of producer roots has
    /// been established. Native typed values and all original reference-origin
    /// evidence participate; canonical bytes are not a substitute.
    pub(super) fn same_root_data(
        &mut self,
        left: ProducerIndex,
        right: ProducerIndex,
    ) -> Result<bool, super::driver::Stop> {
        let left = self
            .produced
            .get(left.0)
            .and_then(Option::as_ref)
            .ok_or_else(super::provenance::absent_profile)?;
        let right = self
            .produced
            .get(right.0)
            .and_then(Option::as_ref)
            .ok_or_else(super::provenance::absent_profile)?;
        super::driver::work(self.owner, 1)?;
        if left.site != right.site {
            return Ok(false);
        }
        match (left.value, right.value) {
            (Some(left), Some(right)) => {
                if !self.values.proof_equal(left, right)? {
                    return Ok(false);
                }
            }
            (None, None) => {}
            _ => return Ok(false),
        }
        self.origins
            .proof_equal(&left.origins, &right.origins, &mut self.values)
            .map_err(Into::into)
    }

    /// Build a proof projection of the original ancestry. Every edge is read
    /// from its actual production; no equal value or population adds an edge.
    /// Original records remain available to the representative history.
    pub(super) fn ancestry_shape(
        &self,
        roots: &[ProducerIndex],
    ) -> Result<super::provenance::Shape, super::driver::Stop> {
        use super::{driver, provenance};
        let mut columns: Vec<Option<Vec<bool>>> =
            driver::reserve(self.produced.len(), 256 + 8, self.owner)?;
        columns.resize_with(self.produced.len(), || None);
        let mut pending = Vec::new();
        for (column, root) in roots.iter().enumerate() {
            super::witness::reserve_one(&mut pending, self.owner, 16)?;
            pending.push((*root, column));
            while let Some((index, column)) = pending.pop() {
                driver::work(self.owner, 1)?;
                let producer = self
                    .produced
                    .get(index.0)
                    .and_then(Option::as_ref)
                    .ok_or_else(provenance::absent_profile)?;
                let flags = columns
                    .get_mut(index.0)
                    .ok_or_else(provenance::absent_profile)?;
                if flags.is_none() {
                    let mut selected = driver::reserve(roots.len(), 1, self.owner)?;
                    selected.resize(roots.len(), false);
                    *flags = Some(selected);
                }
                let flags = flags.as_mut().ok_or_else(provenance::absent_profile)?;
                if flags[column] {
                    continue;
                }
                flags[column] = true;
                for parent in &producer.parents {
                    driver::work(self.owner, 1)?;
                    if let Binding::Produced(parent) = parent {
                        if parent.0 >= index.0 {
                            return Err(crate::simulation::protocol::ProtocolRefusal::fault(
                                "a-producer-parent-precedes-its-production",
                            )
                            .into());
                        }
                        super::witness::reserve_one(&mut pending, self.owner, 16)?;
                        pending.push((*parent, column));
                    }
                }
            }
        }
        let mut shape = provenance::Shape::new(roots.len(), self.owner)?;
        let mut indices = driver::reserve(self.produced.len(), 8, self.owner)?;
        indices.resize(self.produced.len(), None);
        for (index, descendants) in columns.iter().enumerate() {
            driver::work(self.owner, 1)?;
            let Some(descendants) = descendants else {
                continue;
            };
            let producer = self.produced[index]
                .as_ref()
                .ok_or_else(provenance::absent_profile)?;
            let mut availability = driver::reserve(producer.parents.len(), 1, self.owner)?;
            for parent in &producer.parents {
                availability.push(match parent {
                    Binding::Produced(_) => provenance::Availability::Produced,
                    Binding::Rejected => provenance::Availability::Rejected,
                    Binding::Unvisited => provenance::Availability::Unvisited,
                });
            }
            indices[index] =
                Some(shape.intern(producer.site, &availability, descendants, self.owner)?);
        }
        for (index, mapped) in indices.iter().enumerate() {
            let Some(child) = mapped else {
                continue;
            };
            let producer = self.produced[index]
                .as_ref()
                .ok_or_else(provenance::absent_profile)?;
            for (slot, parent) in producer.parents.iter().enumerate() {
                driver::work(self.owner, 1)?;
                if let Binding::Produced(parent) = parent {
                    let parent = indices
                        .get(parent.0)
                        .copied()
                        .flatten()
                        .ok_or_else(provenance::absent_profile)?;
                    shape.edge(*child, parent, slot, self.owner)?;
                }
            }
        }
        for root in roots {
            let root = indices
                .get(root.0)
                .copied()
                .flatten()
                .ok_or_else(provenance::absent_profile)?;
            shape.root(root, self.owner)?;
        }
        Ok(shape)
    }

    /// The actual ancestry is borrowed. No union, value equality or ordinal
    /// reuse can add a parent that this production did not read.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn parents(
        &self,
        index: ProducerIndex,
    ) -> Result<Option<&[Binding]>, ProjectionStop> {
        work(self.owner)?;
        Ok(self
            .produced
            .get(index.0)
            .and_then(Option::as_ref)
            .map(|producer| producer.parents.as_slice()))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn site(&self, index: ProducerIndex) -> Result<Option<Site>, ProjectionStop> {
        work(self.owner)?;
        Ok(self
            .produced
            .get(index.0)
            .and_then(Option::as_ref)
            .map(|producer| producer.site))
    }
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn work(owner: &DiagnosticBudget) -> Result<(), ProjectionStop> {
    owner
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
        .map_err(ProjectionStop::Owned)
}
fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
fn allocation(bytes: u64) -> ProjectionStop {
    match usize::try_from(bytes) {
        Ok(requested) => {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        }
        Err(_) => overflow(),
    }
}
