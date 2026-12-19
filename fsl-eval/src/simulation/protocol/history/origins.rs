// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain original reference-origin metadata under the actual request owner.

use std::mem::size_of;
use std::sync::Arc;

use filament_exact::{
    Charge, ChargePoint, EffectiveId, Integer, IntegerDecimalBudget, NodeKey, Reservation,
    ReservationDenied,
};
use fsl_foundation::budget::DiagnosticBudget;
use fsl_semantics::model::object_environment::{
    visit_reference_origin_writes, ContextOriginIndex, FieldOriginIndex, ObjectEnvironment,
    ReferenceOccurrence, ReferenceOriginBuilder, ReferenceOriginIndexStorageSink,
    ReferenceOriginIndices, ReferenceOriginLocus, ReferenceOriginProjectionError,
    ReferenceOriginStorageSink, ReferenceOriginWrites, ReferenceOrigins,
};
use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use super::retained::LogicalValueRetention;
use super::values::NativeValues;
use crate::simulation::model::ModelKeyError;
use filament_semantic_value::declaration::FieldRef;
use fsl_foundation::diagnostic::EncodingRefusal;

/// The producer arena owns one such ledger beside its NativeValues on the same
/// DiagnosticBudget for the entire request. This ledger pins immutable origin
/// allocations; NativeValues owns the common native-node allocation ledger.
pub(super) struct LogicalOriginRetention<'owner> {
    owner: &'owner DiagnosticBudget,
    seen: Vec<Pin>,
}

enum Pin {
    Backing(Arc<ReferenceOriginBuilder>),
    Locus(Arc<ReferenceOriginLocus>),
    FieldIndex(Arc<FieldOriginIndex>),
    ContextIndex(Arc<ContextOriginIndex>),
    PopulationCatalog(
        Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ),
    WriteMask(Arc<ReferenceOriginWrites>),
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum OriginId {
    Backing(usize),
    Locus(usize),
    FieldIndex(usize),
    ContextIndex(usize),
    PopulationCatalog(usize),
    WriteMask(usize),
}

impl Pin {
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn id(&self) -> OriginId {
        match self {
            Self::Backing(value) => OriginId::Backing(Arc::as_ptr(value) as usize),
            Self::Locus(value) => OriginId::Locus(Arc::as_ptr(value) as usize),
            Self::FieldIndex(value) => OriginId::FieldIndex(Arc::as_ptr(value) as usize),
            Self::ContextIndex(value) => OriginId::ContextIndex(Arc::as_ptr(value) as usize),
            Self::PopulationCatalog(value) => {
                OriginId::PopulationCatalog(Arc::as_ptr(value) as usize)
            }
            Self::WriteMask(value) => OriginId::WriteMask(Arc::as_ptr(value) as usize),
        }
    }
}

pub(super) struct OriginSweep {
    keep: Vec<bool>,
}

impl<'owner> LogicalOriginRetention<'owner> {
    /// Register the actual sealed initial/continuation metadata roots and
    /// negative-write mask in this request's ONE original origin ledger.
    /// Child payloads use the existing native node/value owner; a failed
    /// traversal removes every new origin/index pin without refunding work.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[cfg(test)]
    pub(super) fn retain_indices(
        &mut self,
        indices: &ReferenceOriginIndices,
        writes: Option<&Arc<ReferenceOriginWrites>>,
        native: &mut NativeValues<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.retain_indices_with_retainer(indices, writes, native.retained_inputs())
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[cfg(test)]
    pub(super) fn retain_indices_with_retainer(
        &mut self,
        indices: &ReferenceOriginIndices,
        writes: Option<&Arc<ReferenceOriginWrites>>,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        let checkpoint = self.seen.len();
        let result = (|| {
            let mut sink = Sink {
                ledger: self,
                native,
            };
            indices.visit_retained_storage(&mut sink)?;
            if let Some(writes) = writes {
                visit_reference_origin_writes(writes, &mut sink)?;
            }
            Ok(())
        })();
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    /// Borrowed root registration only. The actual native copier separately
    /// admits every outgoing index/mask handle through its original budget.
    pub(super) fn register_indices_with_retainer(
        &mut self,
        indices: &ReferenceOriginIndices,
        writes: Option<&Arc<ReferenceOriginWrites>>,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        let checkpoint = self.seen.len();
        let result = (|| {
            let mut sink = InputIndices {
                inner: Sink {
                    ledger: self,
                    native,
                },
            };
            indices.visit_retained_storage(&mut sink)?;
            if let Some(writes) = writes {
                visit_reference_origin_writes(writes, &mut sink)?;
            }
            Ok(())
        })();
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    pub(super) fn register_environment_inputs(
        &mut self,
        environment: &ObjectEnvironment,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        let checkpoint = self.seen.len();
        let result = environment.visit_reference_origin_storage(&mut InputIndices {
            inner: Sink {
                ledger: self,
                native,
            },
        });
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    /// Register ONLY the original borrowed environment's origin metadata,
    /// before setup copies its outgoing handles. This is not admission of
    /// its semantic closure/objects or any opaque native S5 environment data.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[cfg(test)]
    pub(super) fn retain_environment(
        &mut self,
        environment: &ObjectEnvironment,
        native: &mut NativeValues<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.retain_environment_with_retainer(environment, native.retained_inputs())
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[cfg(test)]
    pub(super) fn retain_environment_with_retainer(
        &mut self,
        environment: &ObjectEnvironment,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        let checkpoint = self.seen.len();
        let result = environment.visit_reference_origin_storage(&mut Sink {
            ledger: self,
            native,
        });
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    /// Validate actual original O metadata BEFORE even its outgoing index
    /// handle copy. No product, index, pin or extra owned reference is made.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn validate_environment_inputs(
        &self,
        environment: &ObjectEnvironment,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        environment.visit_reference_origin_storage(&mut KnownInput {
            ledger: self,
            native,
        })
    }

    /// The controlled upper entry runs this BEFORE the original native delta
    /// factory. Every input root/view/locus/node must belong to these SAME
    /// original ledgers, including empty selections retaining an old locus.
    /// No input payload, pin or outgoing clone is billed again. Real
    /// inspection temporaries still use this same owner's original policy.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn validate_delta_inputs(
        &self,
        original: &ReferenceOriginIndices,
        rows: &[(NodeKey, String, FieldRef, ReferenceOrigins)],
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        let mut sink = KnownInput {
            ledger: self,
            native,
        };
        original.visit_retained_storage(&mut sink)?;
        let mut rows = rows.iter();
        loop {
            sink.visit()?;
            let Some((population, _, field, origins)) = rows.next() else {
                break;
            };
            sink.node(population)?;
            sink.effective(&field.owner)?;
            origins.visit_retained_storage(&mut sink)?;
        }
        Ok(())
    }

    /// Called IMMEDIATELY after that SAME owner's successful original delta
    /// constructor, before publishing its actual returned product. Only its
    /// new delta and nonempty-entry ObjectField loci may be adopted. All
    /// backing/input storage remains known; no VM origin is declared paid.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn adopt_constructed_delta(
        &mut self,
        original: &ReferenceOriginIndices,
        constructed: &ReferenceOriginIndices,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        work(self.owner, 3)?;
        if !constructed.shares_unchanged_delta_inputs_with(original) {
            return Err(delta_invariant(
                "original-delta-construction-keeps-base-context-and-catalog-roots",
            ));
        }
        // Recheck the actual immutable input roots; any caller error stops
        // before even a new delta pin is published into this ledger.
        original.visit_retained_storage(&mut KnownInput {
            ledger: self,
            native: &mut *native,
        })?;
        let checkpoint = self.seen.len();
        let result = constructed.visit_delta_storage(&mut AdoptDelta {
            ledger: self,
            native,
        });
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    /// Validate the original mask before the SAME typed native writer runs.
    /// No new mask/root is inferred from entries or semantic state keys.
    pub(super) fn validate_state_writes_inputs(
        &self,
        original: Option<&Arc<ReferenceOriginWrites>>,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.require_native_owner(native)?;
        if let Some(original) = original {
            visit_reference_origin_writes(
                original,
                &mut KnownInput {
                    ledger: self,
                    native,
                },
            )?;
        }
        Ok(())
    }

    /// Immediate continuation of the ORIGINAL funded typed mask writer.
    /// Its new root/entries/owned strings were initialized under the same
    /// constructor. Only this ledger's actual pin/slot and inspection are new.
    pub(super) fn adopt_constructed_state_writes(
        &mut self,
        original: Option<&Arc<ReferenceOriginWrites>>,
        constructed: &Arc<ReferenceOriginWrites>,
        native: &mut LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.validate_state_writes_inputs(original, native)?;
        let id = OriginId::WriteMask(Arc::as_ptr(constructed) as usize);
        for pin in &self.seen {
            work(self.owner, 1)?;
            if pin.id() == id {
                return Ok(());
            }
        }
        let checkpoint = self.seen.len();
        let result = (|| {
            self.admit_constructed_pin()?;
            self.seen.push(Pin::WriteMask(Arc::clone(constructed)));
            // The original owner visitor lends exactly the newly returned
            // mask. KnownInput inspects initialized entries without owning
            // their paid strings again; mask rows contain no Value payloads.
            visit_reference_origin_writes(
                constructed,
                &mut KnownInput {
                    ledger: self,
                    native,
                },
            )
        })();
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn require_native_owner(
        &self,
        native: &LogicalValueRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        if native.shares_owner_with(self.owner) {
            Ok(())
        } else {
            Err(delta_invariant(
                "original-origin-and-native-inputs-share-one-owner",
            ))
        }
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn known_input(&self, id: OriginId) -> Result<(), ProjectionStop> {
        for pin in &self.seen {
            work(self.owner, 1)?;
            if pin.id() == id {
                return Ok(());
            }
        }
        Err(delta_invariant(
            "original-origin-input-storage-is-registered",
        ))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn adopt_delta_index(&mut self, index: &Arc<FieldOriginIndex>) -> Result<bool, ProjectionStop> {
        let id = OriginId::FieldIndex(Arc::as_ptr(index) as usize);
        for pin in &self.seen {
            work(self.owner, 1)?;
            if pin.id() == id {
                return Ok(false);
            }
        }
        self.admit_constructed_pin()?;
        self.seen.push(Pin::FieldIndex(Arc::clone(index)));
        Ok(true)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn adopt_delta_locus(
        &mut self,
        locus: &Arc<ReferenceOriginLocus>,
    ) -> Result<bool, ProjectionStop> {
        let id = OriginId::Locus(Arc::as_ptr(locus) as usize);
        for pin in &self.seen {
            work(self.owner, 1)?;
            if pin.id() == id {
                return Ok(false);
            }
        }
        if !matches!(locus.as_ref(), ReferenceOriginLocus::ObjectField { .. }) {
            return Err(delta_invariant(
                "only-original-delta-object-field-loci-are-new",
            ));
        }
        self.admit_constructed_pin()?;
        self.seen.push(Pin::Locus(Arc::clone(locus)));
        Ok(true)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn admit_constructed_pin(&mut self) -> Result<(), ProjectionStop> {
        work(self.owner, 1)?;
        // Original constructor already paid the returned parent and its
        // outgoing handle. ONLY this ledger's real new pin/slot is new here.
        retain(self.owner, 8)?;
        retain(
            self.owner,
            u64::try_from(size_of::<Pin>()).map_err(|_| overflow())?,
        )?;
        let requested = self
            .seen
            .len()
            .checked_add(1)
            .and_then(|len| len.checked_mul(size_of::<Pin>()))
            .ok_or_else(overflow)?;
        self.seen.try_reserve_exact(1).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        })
    }

    /// Only an actual pinned Arc allocation can be shared-once. Every new
    /// outgoing handle still costs its original eight bytes before cloning.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn index_pin(
        &mut self,
        id: OriginId,
        clone: impl FnOnce() -> Pin,
    ) -> Result<bool, ProjectionStop> {
        retain(self.owner, 8)?;
        self.input_index(id, clone)
    }

    fn input_index(
        &mut self,
        id: OriginId,
        clone: impl FnOnce() -> Pin,
    ) -> Result<bool, ProjectionStop> {
        for pin in &self.seen {
            work(self.owner, 1)?;
            if pin.id() == id {
                return Ok(false);
            }
        }
        self.admit_pin()?;
        self.seen.push(clone());
        Ok(true)
    }

    /// Copy original origins only after their same-owner retention.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[cfg(test)]
    pub(super) fn copy(
        &mut self,
        origins: &ReferenceOrigins,
        values: &mut NativeValues<'owner>,
    ) -> Result<ReferenceOrigins, ProjectionStop> {
        self.copy_with(origins, values, |_| Ok(()))
            .map(|((), origins)| origins)
    }

    /// Preserve the original frame order: admit origins, copy the native
    /// value, then shallow-clone the SAME origin view/backing/locus. The
    /// callback borrows this ledger's actual value owner without a new grant.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn copy_with<T>(
        &mut self,
        origins: &ReferenceOrigins,
        values: &mut NativeValues<'owner>,
        after_admission: impl FnOnce(&mut NativeValues<'owner>) -> Result<T, ProjectionStop>,
    ) -> Result<(T, ReferenceOrigins), ProjectionStop> {
        self.retain(origins, values)?;
        let value = after_admission(values)?;
        Ok((value, origins.clone()))
    }

    /// Compare the full actual backing, view and locus using the same native
    /// owner as this request's values; this never changes either ledger.
    pub(super) fn proof_equal(
        &mut self,
        left: &ReferenceOrigins,
        right: &ReferenceOrigins,
        values: &mut NativeValues<'owner>,
    ) -> Result<bool, ProjectionStop> {
        work(self.owner, 1)?;
        values.proof_origins(left, right)
    }

    /// The native chooser's private construction callback is the ONLY caller:
    /// Package has already funded the moved raw paths/P-node payload through
    /// this same owner. Build only new native metadata, then immediately pin
    /// that actual returned backing and its original nodes, without a second
    /// payload bill, caller-supplied byte receipt or public prepaid flag.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn construct(
        &mut self,
        raw: Vec<ReferenceOccurrence>,
        native: &mut NativeValues<'owner>,
    ) -> Result<ReferenceOrigins, ProjectionStop> {
        let origins = {
            let mut admission = ConstructionAdmission {
                owner: self.owner,
                denied: None,
            };
            let result = ReferenceOrigins::try_from_occurrences_with(raw, &mut admission);
            admission.finish(result)?
        };
        let checkpoint = self.seen.len();
        let result = origins.visit_retained_storage(&mut Constructed {
            ledger: self,
            native: native.retained_inputs(),
            locus: false,
            constructed_locus: false,
        });
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result.map(|()| origins)
    }

    /// Construct the ORIGINAL receiver binding from its actual selected P.
    /// The caller supplies that native population identity, never a completed
    /// reference-value/membership reconstruction. Both returned native Arcs
    /// are adopted immediately; neither payload is billed again on retention.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn construct_receiver(
        &mut self,
        population: &NodeKey,
        native: &mut NativeValues<'owner>,
    ) -> Result<ReferenceOrigins, ProjectionStop> {
        native.retain_origin_node(population)?;
        work(self.owner, 1)?;
        retain(
            self.owner,
            u64::try_from(size_of::<ReferenceOccurrence>()).map_err(|_| overflow())?,
        )?;
        let mut raw = Vec::new();
        raw.try_reserve_exact(1).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested: size_of::<ReferenceOccurrence>(),
            }))
        })?;
        raw.push(ReferenceOccurrence {
            path: Vec::new(),
            population: population.clone(),
        });
        let origins = {
            let mut admission = ConstructionAdmission {
                owner: self.owner,
                denied: None,
            };
            let built = ReferenceOrigins::try_from_occurrences_with(raw, &mut admission);
            admission.finish(built)?
        };
        // The scalar receiver view has a real backing. Receiver is the
        // original unit locus; no field/type/key/text payload is synthesized.
        work(self.owner, 1)?;
        retain(self.owner, 256 + 8)?;
        let origins = origins.with_locus(ReferenceOriginLocus::Receiver);
        let checkpoint = self.seen.len();
        let result = origins.visit_retained_storage(&mut Constructed {
            ledger: self,
            native: native.retained_inputs(),
            locus: false,
            constructed_locus: true,
        });
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result.map(|()| origins)
    }

    fn adopt_receiver_locus(
        &mut self,
        locus: &Arc<ReferenceOriginLocus>,
    ) -> Result<bool, ProjectionStop> {
        for held in &self.seen {
            work(self.owner, 1)?;
            if matches!(held, Pin::Locus(existing) if Arc::ptr_eq(existing, locus)) {
                return Ok(false);
            }
        }
        // The immediately preceding controlled receiver constructor paid
        // its native Arc. Only this newly retained strong pin is new here.
        retain(self.owner, 8)?;
        let requested = self
            .seen
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(size_of::<Pin>()))
            .ok_or_else(overflow)?;
        // The ledger owns one new initialized slot. Allocator capacity is
        // not retained evidence; preserve its actual request on failure.
        retain(
            self.owner,
            u64::try_from(size_of::<Pin>()).map_err(|_| overflow())?,
        )?;
        self.seen.try_reserve_exact(1).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        })?;
        self.seen.push(Pin::Locus(Arc::clone(locus)));
        Ok(true)
    }

    fn adopt_backing(
        &mut self,
        backing: &Arc<ReferenceOriginBuilder>,
    ) -> Result<bool, ProjectionStop> {
        for pin in &self.seen {
            work(self.owner, 1)?;
            if matches!(pin, Pin::Backing(existing) if Arc::ptr_eq(existing, backing)) {
                return Ok(false);
            }
        }
        // The just-completed native constructor paid the actual backing and
        // returned Arc. This ledger adds only its own strong pin/sequence slot.
        work(self.owner, 1)?;
        retain(self.owner, 8)?;
        let slot = u64::try_from(size_of::<Pin>()).map_err(|_| overflow())?;
        retain(self.owner, slot)?;
        let requested = self
            .seen
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(size_of::<Pin>()))
            .ok_or_else(overflow)?;
        self.seen.try_reserve_exact(1).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        })?;
        self.seen.push(Pin::Backing(Arc::clone(backing)));
        Ok(true)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn new(owner: &'owner DiagnosticBudget) -> Self {
        Self {
            owner,
            seen: Vec::new(),
        }
    }

    /// Liveness only: this borrows the original backing/locus visitor and does
    /// not bill payload or Arc references that are already retained. Unseen
    /// baseline metadata is traversed, never installed as newly paid evidence.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn mark(
        &self,
        roots: &[&ReferenceOrigins],
        baseline: &[&ReferenceOrigins],
        indices: &[&ReferenceOriginIndices],
        writes: &[&Arc<ReferenceOriginWrites>],
        environments: &[&ObjectEnvironment],
        native: &mut super::retained::LogicalValueRetention<'owner>,
    ) -> Result<OriginSweep, ProjectionStop> {
        let mut marked = Vec::new();
        for roots in [roots, baseline] {
            for root in roots {
                work(self.owner, 1)?;
                root.visit_retained_storage(&mut MarkSink {
                    owner: self.owner,
                    marked: &mut marked,
                    native: &mut *native,
                })?;
            }
        }
        for indices in indices {
            work(self.owner, 1)?;
            indices.visit_retained_storage(&mut MarkSink {
                owner: self.owner,
                marked: &mut marked,
                native: &mut *native,
            })?;
        }
        for writes in writes {
            work(self.owner, 1)?;
            visit_reference_origin_writes(
                writes,
                &mut MarkSink {
                    owner: self.owner,
                    marked: &mut marked,
                    native: &mut *native,
                },
            )?;
        }
        for environment in environments {
            work(self.owner, 1)?;
            environment.visit_reference_origin_storage(&mut MarkSink {
                owner: self.owner,
                marked: &mut marked,
                native: &mut *native,
            })?;
        }
        let mut keep = Vec::new();
        for pin in &self.seen {
            let mut live = false;
            for id in &marked {
                work(self.owner, 1)?;
                if *id == pin.id() {
                    live = true;
                    break;
                }
            }
            temporary(self.owner, &mut keep, live)?;
        }
        // Sweep itself is infallible; its actual entry visits are admitted
        // before either ledger can drop its first original strong reference.
        work(
            self.owner,
            u64::try_from(self.seen.len()).map_err(|_| overflow())?,
        )?;
        Ok(OriginSweep { keep })
    }

    pub(super) fn sweep(&mut self, plan: OriginSweep) {
        let mut index = 0;
        self.seen.retain(|_| {
            let keep = plan.keep[index];
            index += 1;
            keep
        });
    }

    /// Admit all actual storage before the producer moves or a frame clones
    /// its original origins. Each Arc reference costs 8; each newly pinned
    /// backing/locus payload costs 256 plus its actual owned buffer lengths.
    /// Inline ReferenceOrigins metadata belongs to the producer/frame entry.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain(
        &mut self,
        origins: &ReferenceOrigins,
        native: &mut NativeValues<'owner>,
    ) -> Result<(), ProjectionStop> {
        let checkpoint = self.seen.len();
        let result = origins.visit_retained_storage(&mut Sink {
            ledger: self,
            native: native.retained_inputs(),
        });
        if result.is_err() {
            // No unfinished backing is classified as funded on retry. Charges
            // stay consumed. Fully admitted native-node pins in NativeValues
            // remain real, funded references and are not refunded or removed.
            self.seen.truncate(checkpoint);
        }
        result
    }

    #[implements("FR-226-AC-13")]
    fn backing(&mut self, backing: &Arc<ReferenceOriginBuilder>) -> Result<bool, ProjectionStop> {
        retain(self.owner, 8)?;
        for pin in &self.seen {
            work(self.owner, 1)?;
            if matches!(pin, Pin::Backing(existing) if Arc::ptr_eq(existing, backing)) {
                return Ok(false);
            }
        }
        self.admit_pin()?;
        self.seen.push(Pin::Backing(Arc::clone(backing)));
        Ok(true)
    }

    #[implements("FR-226-AC-13")]
    fn locus(&mut self, locus: &Arc<ReferenceOriginLocus>) -> Result<bool, ProjectionStop> {
        retain(self.owner, 8)?;
        for pin in &self.seen {
            work(self.owner, 1)?;
            if matches!(pin, Pin::Locus(existing) if Arc::ptr_eq(existing, locus)) {
                return Ok(false);
            }
        }
        self.admit_pin()?;
        self.seen.push(Pin::Locus(Arc::clone(locus)));
        Ok(true)
    }

    #[implements("FR-226-AC-13")]
    fn admit_pin(&mut self) -> Result<(), ProjectionStop> {
        work(self.owner, 1)?;
        // Admit both the native payload's fixed overhead and this ledger's
        // own strong reference/sequence slot before Arc::clone or Vec growth.
        retain(self.owner, 256 + 8)?;
        let slot = u64::try_from(size_of::<Pin>()).map_err(|_| overflow())?;
        retain(self.owner, slot)?;
        let requested = self
            .seen
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(size_of::<Pin>()))
            .ok_or_else(overflow)?;
        self.seen.try_reserve_exact(1).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        })
    }
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn delta_invariant(invariant: &'static str) -> ProjectionStop {
    ProjectionStop::Fault(filament_semantic_value::catalog::InternalFault::new(
        "diagnostic-origin-delta",
        invariant,
    ))
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn inspect_entries(owner: &DiagnosticBudget, len: usize) -> Result<(), ProjectionStop> {
    let count = u64::try_from(len).map_err(|_| overflow())?;
    work(owner, count.checked_add(1).ok_or_else(overflow)?)
}

/// Read-only validation through the SAME original borrowed visitor. No
/// backing/ref/payload is acquired; all original child nodes must be known.
// Same original storage policy for owned parent contents. ONLY the four
// outer root handles/mask are borrowed here rather than cloned by the caller.
struct InputIndices<'visit, 'native, 'owner> {
    inner: Sink<'visit, 'native, 'owner>,
}
impl ReferenceOriginStorageSink for InputIndices<'_, '_, '_> {
    type Error = ProjectionStop;
    fn enter_backing(&mut self, value: &Arc<ReferenceOriginBuilder>) -> Result<bool, Self::Error> {
        self.inner.enter_backing(value)
    }
    fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.inner.enter_locus(value)
    }
    fn entries(&mut self, len: usize, bytes: usize) -> Result<(), Self::Error> {
        self.inner.entries(len, bytes)
    }
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        self.inner.text(value)
    }
    fn node(&mut self, value: &NodeKey) -> Result<(), Self::Error> {
        self.inner.node(value)
    }
    fn effective(&mut self, value: &EffectiveId) -> Result<(), Self::Error> {
        self.inner.effective(value)
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.inner.visit()
    }
}
impl ReferenceOriginIndexStorageSink for InputIndices<'_, '_, '_> {
    fn enter_field_index(&mut self, value: &Arc<FieldOriginIndex>) -> Result<bool, Self::Error> {
        self.inner
            .ledger
            .input_index(OriginId::FieldIndex(Arc::as_ptr(value) as usize), || {
                Pin::FieldIndex(Arc::clone(value))
            })
    }
    fn enter_context_index(
        &mut self,
        value: &Arc<ContextOriginIndex>,
    ) -> Result<bool, Self::Error> {
        self.inner
            .ledger
            .input_index(OriginId::ContextIndex(Arc::as_ptr(value) as usize), || {
                Pin::ContextIndex(Arc::clone(value))
            })
    }
    fn enter_population_catalog(
        &mut self,
        value: &Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ) -> Result<bool, Self::Error> {
        self.inner.ledger.input_index(
            OriginId::PopulationCatalog(Arc::as_ptr(value) as usize),
            || Pin::PopulationCatalog(Arc::clone(value)),
        )
    }
    fn enter_write_mask(
        &mut self,
        value: &Arc<ReferenceOriginWrites>,
    ) -> Result<bool, Self::Error> {
        self.inner
            .ledger
            .input_index(OriginId::WriteMask(Arc::as_ptr(value) as usize), || {
                Pin::WriteMask(Arc::clone(value))
            })
    }
    fn field_origins(&mut self, value: &ReferenceOrigins) -> Result<(), Self::Error> {
        self.inner.field_origins(value)
    }
}

struct KnownInput<'visit, 'native, 'owner> {
    ledger: &'visit LogicalOriginRetention<'owner>,
    native: &'native mut LogicalValueRetention<'owner>,
}
impl ReferenceOriginStorageSink for KnownInput<'_, '_, '_> {
    type Error = ProjectionStop;
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_backing(&mut self, value: &Arc<ReferenceOriginBuilder>) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::Backing(Arc::as_ptr(value) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::Locus(Arc::as_ptr(value) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn entries(&mut self, len: usize, _: usize) -> Result<(), Self::Error> {
        inspect_entries(self.ledger.owner, len)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        // Owned bytes were admitted by the actual original producer; this
        // policy neither copies nor reads their contents a second time.
        Ok(())
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn node(&mut self, key: &NodeKey) -> Result<(), Self::Error> {
        self.native.require_origin_node(key)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn effective(&mut self, key: &EffectiveId) -> Result<(), Self::Error> {
        self.native.inspect_constructed_origin_effective(key)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.ledger.owner, 1)
    }
}
impl ReferenceOriginIndexStorageSink for KnownInput<'_, '_, '_> {
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_field_index(&mut self, index: &Arc<FieldOriginIndex>) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::FieldIndex(Arc::as_ptr(index) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_context_index(
        &mut self,
        index: &Arc<ContextOriginIndex>,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::ContextIndex(Arc::as_ptr(index) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_population_catalog(
        &mut self,
        index: &Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::PopulationCatalog(Arc::as_ptr(index) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_write_mask(
        &mut self,
        index: &Arc<ReferenceOriginWrites>,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::WriteMask(Arc::as_ptr(index) as usize))?;
        Ok(true)
    }
}

struct AdoptDelta<'visit, 'native, 'owner> {
    ledger: &'visit mut LogicalOriginRetention<'owner>,
    native: &'native mut LogicalValueRetention<'owner>,
}
impl ReferenceOriginStorageSink for AdoptDelta<'_, '_, '_> {
    type Error = ProjectionStop;
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_backing(&mut self, value: &Arc<ReferenceOriginBuilder>) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::Backing(Arc::as_ptr(value) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::Locus(Arc::as_ptr(value) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn entries(&mut self, len: usize, _: usize) -> Result<(), Self::Error> {
        inspect_entries(self.ledger.owner, len)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn node(&mut self, key: &NodeKey) -> Result<(), Self::Error> {
        self.native.require_origin_node(key)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn effective(&mut self, key: &EffectiveId) -> Result<(), Self::Error> {
        self.native.inspect_constructed_origin_effective(key)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.ledger.owner, 1)
    }
}
impl ReferenceOriginIndexStorageSink for AdoptDelta<'_, '_, '_> {
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_field_index(&mut self, index: &Arc<FieldOriginIndex>) -> Result<bool, Self::Error> {
        self.ledger.adopt_delta_index(index)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_context_index(
        &mut self,
        index: &Arc<ContextOriginIndex>,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::ContextIndex(Arc::as_ptr(index) as usize))?;
        Ok(false)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_population_catalog(
        &mut self,
        index: &Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::PopulationCatalog(Arc::as_ptr(index) as usize))?;
        Ok(false)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_write_mask(
        &mut self,
        index: &Arc<ReferenceOriginWrites>,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::WriteMask(Arc::as_ptr(index) as usize))?;
        Ok(false)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn field_origins(&mut self, origins: &ReferenceOrigins) -> Result<(), Self::Error> {
        if origins.is_empty() {
            origins.visit_retained_storage(&mut KnownInput {
                ledger: self.ledger,
                native: &mut *self.native,
            })
        } else {
            // Only this actual nonempty entry in the just-returned native
            // delta permits its NEW ObjectField locus to enter the ledger.
            origins.visit_retained_storage(&mut DeltaEntry {
                ledger: self.ledger,
                native: &mut *self.native,
            })
        }
    }
}
struct DeltaEntry<'visit, 'native, 'owner> {
    ledger: &'visit mut LogicalOriginRetention<'owner>,
    native: &'native mut LogicalValueRetention<'owner>,
}
impl ReferenceOriginStorageSink for DeltaEntry<'_, '_, '_> {
    type Error = ProjectionStop;
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_backing(&mut self, value: &Arc<ReferenceOriginBuilder>) -> Result<bool, Self::Error> {
        self.ledger
            .known_input(OriginId::Backing(Arc::as_ptr(value) as usize))?;
        Ok(true)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.ledger.adopt_delta_locus(value)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn entries(&mut self, len: usize, _: usize) -> Result<(), Self::Error> {
        inspect_entries(self.ledger.owner, len)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn node(&mut self, key: &NodeKey) -> Result<(), Self::Error> {
        self.native.require_origin_node(key)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn effective(&mut self, key: &EffectiveId) -> Result<(), Self::Error> {
        self.native.inspect_constructed_origin_effective(key)
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.ledger.owner, 1)
    }
}

struct ConstructionAdmission<'owner> {
    owner: &'owner DiagnosticBudget,
    denied: Option<ProjectionStop>,
}

impl ConstructionAdmission<'_> {
    fn admit(
        &mut self,
        result: Result<(), fsl_foundation::budget::BudgetStop>,
    ) -> Result<(), ReservationDenied> {
        match result {
            Ok(()) => Ok(()),
            Err(stop) => {
                if self.denied.is_none() {
                    self.denied = Some(ProjectionStop::Owned(stop));
                }
                Err(ReservationDenied)
            }
        }
    }

    fn finish<T>(
        &mut self,
        result: Result<T, ReferenceOriginProjectionError>,
    ) -> Result<T, ProjectionStop> {
        if let Some(stop) = self.denied.take() {
            return Err(stop);
        }
        result.map_err(|error| match error {
            ReferenceOriginProjectionError::Allocation { requested } => {
                ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                    requested,
                }))
            }
            ReferenceOriginProjectionError::SizeOverflow => overflow(),
            original @ (ReferenceOriginProjectionError::Denied
            | ReferenceOriginProjectionError::Unavailable { .. }
            | ReferenceOriginProjectionError::InvalidPrefix { .. }) => {
                ProjectionStop::Origins(original)
            }
        })
    }
}

impl Reservation for ConstructionAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let Ok(bytes) = u64::try_from(bytes) else {
            if self.denied.is_none() {
                self.denied = Some(overflow());
            }
            return Err(ReservationDenied);
        };
        self.admit(self.owner.retain(bytes))
    }
}

impl IntegerDecimalBudget for ConstructionAdmission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.admit(
            self.owner
                .bounds()
                .poll()
                .map_err(fsl_foundation::budget::BudgetStop::from),
        )
    }
}

// This adapter exists only inside construct, immediately after the original
// same-owner native constructor returns. It supplies no reusable skip switch.
struct Constructed<'visit, 'native, 'owner> {
    ledger: &'visit mut LogicalOriginRetention<'owner>,
    native: &'native mut LogicalValueRetention<'owner>,
    locus: bool,
    constructed_locus: bool,
}

impl ReferenceOriginStorageSink for Constructed<'_, '_, '_> {
    type Error = ProjectionStop;
    fn enter_backing(
        &mut self,
        backing: &Arc<ReferenceOriginBuilder>,
    ) -> Result<bool, Self::Error> {
        self.ledger.adopt_backing(backing)
    }
    fn enter_locus(&mut self, locus: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.locus = true;
        if self.constructed_locus {
            self.ledger.adopt_receiver_locus(locus)
        } else {
            // General choice construction creates no locus. Any native
            // locus returned by that route still owes its original payload.
            self.ledger.locus(locus)
        }
    }
    fn entries(&mut self, len: usize, entry_bytes: usize) -> Result<(), Self::Error> {
        let count = u64::try_from(len).map_err(|_| overflow())?;
        work(
            self.ledger.owner,
            count.checked_add(1).ok_or_else(overflow)?,
        )?;
        if self.locus {
            let bytes = len.checked_mul(entry_bytes).ok_or_else(overflow)?;
            retain(
                self.ledger.owner,
                u64::try_from(bytes).map_err(|_| overflow())?,
            )?;
        }
        Ok(())
    }
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        if self.locus {
            retain(
                self.ledger.owner,
                u64::try_from(value.len()).map_err(|_| overflow())?,
            )?;
        }
        Ok(())
    }
    fn node(&mut self, key: &NodeKey) -> Result<(), Self::Error> {
        if self.locus {
            self.native.retain_origin_node(key)
        } else {
            self.native.adopt_constructed_origin_node(key)
        }
    }
    fn effective(&mut self, identity: &EffectiveId) -> Result<(), Self::Error> {
        self.native.retain_origin_effective(identity)
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.ledger.owner, 1)
    }
}

struct MarkSink<'visit, 'native, 'owner> {
    owner: &'owner DiagnosticBudget,
    marked: &'visit mut Vec<OriginId>,
    native: &'native mut super::retained::LogicalValueRetention<'owner>,
}

impl MarkSink<'_, '_, '_> {
    fn enter(&mut self, id: OriginId) -> Result<bool, ProjectionStop> {
        for existing in self.marked.iter() {
            work(self.owner, 1)?;
            if *existing == id {
                return Ok(false);
            }
        }
        temporary(self.owner, self.marked, id)?;
        Ok(true)
    }
}

impl ReferenceOriginStorageSink for MarkSink<'_, '_, '_> {
    type Error = ProjectionStop;

    fn enter_backing(
        &mut self,
        backing: &Arc<ReferenceOriginBuilder>,
    ) -> Result<bool, Self::Error> {
        self.enter(OriginId::Backing(Arc::as_ptr(backing) as usize))
    }

    fn enter_locus(&mut self, locus: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.enter(OriginId::Locus(Arc::as_ptr(locus) as usize))
    }

    fn entries(&mut self, len: usize, _: usize) -> Result<(), Self::Error> {
        work(
            self.owner,
            u64::try_from(len)
                .map_err(|_| overflow())?
                .checked_add(1)
                .ok_or_else(overflow)?,
        )
    }

    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        work(self.owner, 1)
    }

    fn node(&mut self, key: &NodeKey) -> Result<(), Self::Error> {
        self.native.mark_node(key)
    }

    fn effective(&mut self, _: &EffectiveId) -> Result<(), Self::Error> {
        work(self.owner, 1)
    }

    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.owner, 1)
    }
}

impl ReferenceOriginIndexStorageSink for MarkSink<'_, '_, '_> {
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_field_index(&mut self, index: &Arc<FieldOriginIndex>) -> Result<bool, Self::Error> {
        self.enter(OriginId::FieldIndex(Arc::as_ptr(index) as usize))
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_context_index(
        &mut self,
        index: &Arc<ContextOriginIndex>,
    ) -> Result<bool, Self::Error> {
        self.enter(OriginId::ContextIndex(Arc::as_ptr(index) as usize))
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_population_catalog(
        &mut self,
        catalog: &Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ) -> Result<bool, Self::Error> {
        self.enter(OriginId::PopulationCatalog(Arc::as_ptr(catalog) as usize))
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_write_mask(
        &mut self,
        writes: &Arc<ReferenceOriginWrites>,
    ) -> Result<bool, Self::Error> {
        self.enter(OriginId::WriteMask(Arc::as_ptr(writes) as usize))
    }
}

/// Only actual temporary sequence/reference storage is admitted here. This
/// does not recharge an existing origin backing, locus or its payload text.
fn temporary<T>(
    owner: &DiagnosticBudget,
    values: &mut Vec<T>,
    value: T,
) -> Result<(), ProjectionStop> {
    work(owner, 1)?;
    let slot = u64::try_from(size_of::<T>()).map_err(|_| overflow())?;
    retain(owner, slot.checked_add(8).ok_or_else(overflow)?)?;
    let requested = values
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_mul(size_of::<T>()))
        .ok_or_else(overflow)?;
    values.try_reserve_exact(1).map_err(|_| {
        ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        }))
    })?;
    values.push(value);
    Ok(())
}

struct Sink<'visit, 'native, 'owner> {
    ledger: &'visit mut LogicalOriginRetention<'owner>,
    native: &'native mut LogicalValueRetention<'owner>,
}

impl ReferenceOriginStorageSink for Sink<'_, '_, '_> {
    type Error = ProjectionStop;

    #[implements("FR-226-AC-13")]
    fn enter_backing(
        &mut self,
        backing: &Arc<ReferenceOriginBuilder>,
    ) -> Result<bool, Self::Error> {
        self.ledger.backing(backing)
    }

    #[implements("FR-226-AC-13")]
    fn enter_locus(&mut self, locus: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
        self.ledger.locus(locus)
    }

    #[implements("FR-226-AC-13")]
    fn entries(&mut self, len: usize, entry_bytes: usize) -> Result<(), Self::Error> {
        // Length comes from the owning immutable collection, never a caller
        // claim. Fund its bounded native iteration before the owner starts it.
        let count = u64::try_from(len).map_err(|_| overflow())?;
        work(
            self.ledger.owner,
            count.checked_add(1).ok_or_else(overflow)?,
        )?;
        let bytes = len.checked_mul(entry_bytes).ok_or_else(overflow)?;
        retain(
            self.ledger.owner,
            u64::try_from(bytes).map_err(|_| overflow())?,
        )
    }

    #[implements("FR-226-AC-13")]
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        retain(
            self.ledger.owner,
            u64::try_from(value.len()).map_err(|_| overflow())?,
        )
    }

    #[implements("FR-226-AC-13")]
    fn node(&mut self, key: &NodeKey) -> Result<(), Self::Error> {
        self.native.retain_origin_node(key)
    }

    #[implements("FR-226-AC-13")]
    fn effective(&mut self, identity: &EffectiveId) -> Result<(), Self::Error> {
        self.native.retain_origin_effective(identity)
    }

    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.ledger.owner, 1)
    }
}

impl ReferenceOriginIndexStorageSink for Sink<'_, '_, '_> {
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_field_index(&mut self, index: &Arc<FieldOriginIndex>) -> Result<bool, Self::Error> {
        self.ledger
            .index_pin(OriginId::FieldIndex(Arc::as_ptr(index) as usize), || {
                Pin::FieldIndex(Arc::clone(index))
            })
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_context_index(
        &mut self,
        index: &Arc<ContextOriginIndex>,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .index_pin(OriginId::ContextIndex(Arc::as_ptr(index) as usize), || {
                Pin::ContextIndex(Arc::clone(index))
            })
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_population_catalog(
        &mut self,
        catalog: &Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ) -> Result<bool, Self::Error> {
        self.ledger.index_pin(
            OriginId::PopulationCatalog(Arc::as_ptr(catalog) as usize),
            || Pin::PopulationCatalog(Arc::clone(catalog)),
        )
    }
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn enter_write_mask(
        &mut self,
        writes: &Arc<ReferenceOriginWrites>,
    ) -> Result<bool, Self::Error> {
        self.ledger
            .index_pin(OriginId::WriteMask(Arc::as_ptr(writes) as usize), || {
                Pin::WriteMask(Arc::clone(writes))
            })
    }
}

#[implements("FR-226-AC-13")]
fn retain(owner: &DiagnosticBudget, bytes: u64) -> Result<(), ProjectionStop> {
    owner.retain(bytes).map_err(ProjectionStop::Owned)
}

#[implements("FR-226-AC-13")]
fn work(owner: &DiagnosticBudget, units: u64) -> Result<(), ProjectionStop> {
    owner
        .bounds()
        .poll()
        .map_err(fsl_foundation::budget::BudgetStop::from)
        .map_err(ProjectionStop::Owned)
}

fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
#[cfg(test)]
mod tests {
    use filament_exact::{
        Cancel, CancelCause, CollectionKind, LimitKind, OriginalDeclarationKey, PathSegment,
        ScalarLimits, Value,
    };
    use filament_semantic_value::admission::PathStep;
    use filament_semantic_value::declaration::FieldRef;
    use fsl_foundation::budget::BudgetStop;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use fsl_semantics::model::object_environment::{
        ReferenceOccurrence, UnavailableReferenceOrigin,
    };
    use ix_trace_rs::trace;

    use super::*;

    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units,
            result_units: 64,
            projection_bytes: 0,
        }
    }

    /// Same actual native P-node recipe as the controlled Package chooser.
    /// Test data is funded before construction, not declared prepaid afterward.
    fn produced_population(owner: &DiagnosticBudget, name: &str) -> NodeKey {
        fsl_semantics::model::key::ModelNodeIdentity::new("pkg", "relation", "population", name)
            .expect("actual native model-node recipe")
            .try_to_node_key_with(
                &mut |units| {
                    owner
                        .bounds()
                        .poll()
                        .map_err(fsl_foundation::budget::BudgetStop::from)
                },
                &mut |bytes| owner.retain(u64::try_from(bytes).expect("fixture reservation")),
            )
            .expect("same-owner native P-node construction")
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn controlled_construction_moves_and_adopts_original_payload_only_once() {
        let names = ["p".to_owned(), "long-original-population".repeat(32)];
        let mut construction_costs = Vec::new();
        let mut later_value_costs = Vec::new();
        for name in &names {
            let owner =
                DiagnosticBudget::new(100_000, limits(100_000), &filament_exact::Cancel::new());
            let key = produced_population(&owner, name);
            let mut native = NativeValues::new(&owner);
            let mut ledger = LogicalOriginRetention::new(&owner);
            owner
                .retain(u64::try_from(size_of::<ReferenceOccurrence>()).expect("raw record size"))
                .expect("raw record slot");
            let mut raw = Vec::new();
            raw.try_reserve_exact(1)
                .expect("raw native record allocation");
            owner
                .retain(8)
                .expect("raw occurrence's shallow native-key reference");
            raw.push(ReferenceOccurrence {
                path: Vec::new(),
                population: key.clone(),
            });
            let before = owner.usage().retained_bytes;
            let original = ledger
                .construct(raw, &mut native)
                .expect("controlled original backing construction");
            construction_costs.push(owner.usage().retained_bytes - before);
            assert_eq!(
                original
                    .population()
                    .expect("actual original P")
                    .package()
                    .as_ptr(),
                key.package().as_ptr()
            );
            assert_eq!(original.population(), Some(&key));
            let before = owner.usage().retained_bytes;
            assert!(ledger.retain(&original, &mut native).is_ok());
            assert_eq!(
                owner.usage().retained_bytes - before,
                8,
                "only a new view reference, no second backing walk/payload bill"
            );
            let before = owner.usage().retained_bytes;
            assert!(native
                .promote(Value::Population(filament_exact::PopulationId::new(key)))
                .is_ok());
            later_value_costs.push(owner.usage().retained_bytes - before);
        }
        assert_eq!(
            construction_costs[0], construction_costs[1],
            "already funded P-node text is moved/adopted, not billed again"
        );
        assert_eq!(
            later_value_costs[0], later_value_costs[1],
            "origin adoption registers the same actual node in the Value ledger"
        );
    }

    fn population(package: &str, path: &str) -> NodeKey {
        NodeKey::new(package, vec![PathSegment::Text(path.into())], 3)
            .expect("supplied native population key")
    }

    // This supplies explicit native metadata to test its owner/storage API.
    // It does not authenticate a source/package observation or infer an origin.
    fn origins(field: &str, population: &NodeKey) -> ReferenceOrigins {
        ReferenceOrigins::from_parts(
            vec![ReferenceOccurrence {
                path: vec![
                    PathStep::Field(field.into()),
                    PathStep::OptionValue,
                    PathStep::Index(4),
                ],
                population: population.clone(),
            }],
            vec![UnavailableReferenceOrigin {
                path: vec![PathStep::Field("unavailable".into()), PathStep::Index(0)],
                collection: CollectionKind::Bag,
            }],
        )
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn retained_origin_text_uses_original_lengths_not_public_fact_counts() {
        let population = population("pkg", "population");
        let names = ["f".to_owned(), "long-field-name".repeat(64)];
        let mut costs = Vec::new();
        for name in &names {
            let original =
                origins(name, &population).with_locus(ReferenceOriginLocus::ObjectField {
                    population: population.clone(),
                    owner: name.clone(),
                    field: FieldRef {
                        owner: EffectiveId::new(None, OriginalDeclarationKey::new("pkg", "Holder")),
                        name: name.clone(),
                    },
                });
            let owner = DiagnosticBudget::new(100_000, limits(4096), &Cancel::new());
            let mut native = NativeValues::new(&owner);
            let mut retained = LogicalOriginRetention::new(&owner);
            assert!(retained.retain(&original, &mut native).is_ok());
            costs.push(owner.usage().retained_bytes);
            assert_eq!(original.occurrence_count(), 1);
            assert_eq!(original.prefix_count(), 5);
            assert_eq!(original.unavailable_count(), 1);
            assert_eq!(
                original.population_at_path(&[
                    PathStep::Field(name.clone()),
                    PathStep::OptionValue,
                    PathStep::Index(4)
                ]),
                Some(&population)
            );
        }
        // Backing owns the prefix and lookup-index Strings; the locus owns
        // its holder key and field name. Fact/prefix counts stay unchanged.
        let extra = u64::try_from(names[1].len() - names[0].len()).expect("fixture length");
        assert_eq!(costs[1] - costs[0], 4 * extra);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn origin_population_keys_share_the_native_value_ledger() {
        let population = population("pkg", "population");
        let mut costs = Vec::new();
        for shared in [true, false] {
            let owner = DiagnosticBudget::new(100_000, limits(4096), &Cancel::new());
            let mut native = NativeValues::new(&owner);
            assert!(native
                .promote(Value::Population(filament_exact::PopulationId::new(
                    population.clone()
                )))
                .is_ok());
            let key = if shared {
                population.clone()
            } else {
                self::population("pkg", "population")
            };
            let original = origins("field", &key);
            let mut retained = LogicalOriginRetention::new(&owner);
            let before = owner.usage().retained_bytes;
            assert!(retained.retain(&original, &mut native).is_ok());
            costs.push(owner.usage().retained_bytes - before);
            assert_eq!(
                original.population_at_path(&[
                    PathStep::Field("field".into()),
                    PathStep::OptionValue,
                    PathStep::Index(4)
                ]),
                Some(&population)
            );
        }
        assert!(costs[1] >= costs[0] + 256,
            "an equal, separately owned native key owes a new payload; the shared Value key does not");

        let key_text = [
            ("p".to_owned(), "n".to_owned()),
            ("long-package".repeat(32), "long-population".repeat(32)),
        ];
        let mut costs = Vec::new();
        for (package, path) in &key_text {
            let original = origins("field", &self::population(package, path));
            let owner = DiagnosticBudget::new(100_000, limits(4096), &Cancel::new());
            let mut native = NativeValues::new(&owner);
            assert!(LogicalOriginRetention::new(&owner)
                .retain(&original, &mut native)
                .is_ok());
            costs.push(owner.usage().retained_bytes);
        }
        let extra =
            key_text[1].0.len() + key_text[1].1.len() - key_text[0].0.len() - key_text[0].1.len();
        assert_eq!(
            costs[1] - costs[0],
            u64::try_from(extra).expect("native key text lengths")
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn selected_origins_pin_whole_backing_once_and_charge_each_reference() {
        let population = population("pkg", "population");
        let original = origins("field", &population)
            .with_locus(ReferenceOriginLocus::Parameter("argument".into()));
        let selected = original.select(&PathStep::Field("field".into()));
        let owner = DiagnosticBudget::new(100_000, limits(4096), &Cancel::new());
        let mut native = NativeValues::new(&owner);
        let mut retained = LogicalOriginRetention::new(&owner);
        assert!(retained.retain(&original, &mut native).is_ok());
        assert_eq!(retained.seen.len(), 2);
        let before = owner.usage().retained_bytes;
        drop(original);
        assert!(retained.retain(&selected, &mut native).is_ok());
        assert_eq!(owner.usage().retained_bytes - before, 16);
        assert_eq!(retained.seen.len(), 2);
        assert_eq!(
            selected.population_at_path(&[PathStep::OptionValue, PathStep::Index(4)]),
            Some(&population)
        );

        let distinct = origins("field", &population)
            .with_locus(ReferenceOriginLocus::Parameter("argument".into()));
        let before = owner.usage().retained_bytes;
        assert!(retained.retain(&distinct, &mut native).is_ok());
        assert!(owner.usage().retained_bytes - before > 16);
        assert_eq!(
            retained.seen.len(),
            4,
            "equal content in a new backing/locus cannot impersonate shared storage"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn a_locus_without_backing_has_exact_zero_and_length_bounds() {
        let name = "original-long-parameter".repeat(16);
        let original = origins("field", &population("pkg", "population"))
            .with_locus(ReferenceOriginLocus::Parameter(name.clone()))
            .select(&PathStep::Field("missing-child".into()));
        assert!(original.is_empty());
        assert!(
            matches!(original.locus(), Some(ReferenceOriginLocus::Parameter(actual)) if actual == &name)
        );
        // One actual locus reference; one payload header and ledger reference/
        // slot; the original Parameter String. No backing or native keys exist.
        let exact = 8
            + 256
            + 8
            + u64::try_from(size_of::<Pin>()).expect("pin size")
            + u64::try_from(name.len()).expect("parameter length");
        for bound in [0, exact - 1, exact, exact + 1] {
            let owner = DiagnosticBudget::new(bound, limits(64), &Cancel::new());
            let mut native = NativeValues::new(&owner);
            let mut retained = LogicalOriginRetention::new(&owner);
            match retained.retain(&original, &mut native) {
                Ok(()) => {
                    assert!(bound >= exact);
                    assert_eq!(owner.usage().retained_bytes, exact);
                }
                Err(ProjectionStop::Owned(BudgetStop::Limit(stop))) => {
                    assert!(bound < exact);
                    assert_eq!(
                        stop,
                        LimitExceeded::new(
                            Setting::AnalysisRetainedBytes,
                            bound,
                            if bound == 0 { 8 } else { u128::from(exact) }
                        )
                    );
                    assert!(
                        retained.seen.is_empty(),
                        "failed payload pins cannot bypass a retry"
                    );
                }
                Err(stop) => panic!("unexpected original stop: {stop:?}"),
            }
        }
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn unavailable_origins_and_first_owner_denials_remain_original() {
        let original = origins("field", &population("pkg", "population"));
        let blocked = original
            .select(&PathStep::Field("unavailable".into()))
            .select(&PathStep::Index(0));
        assert_eq!(blocked.unavailable_selection(), Some(CollectionKind::Bag));
        let owner = DiagnosticBudget::new(100_000, limits(4096), &Cancel::new());
        let mut native = NativeValues::new(&owner);
        assert!(LogicalOriginRetention::new(&owner)
            .retain(&blocked, &mut native)
            .is_ok());
        assert_eq!(blocked.unavailable_selection(), Some(CollectionKind::Bag));
        assert_eq!(blocked.population(), None);

        let empty_owner = DiagnosticBudget::new(0, limits(64), &Cancel::new());
        let mut empty_native = NativeValues::new(&empty_owner);
        assert!(LogicalOriginRetention::new(&empty_owner)
            .retain(&ReferenceOrigins::default(), &mut empty_native)
            .is_ok());
        assert_eq!(empty_owner.usage().retained_bytes, 0);

        let request = Cancel::new();
        let _request_polls = request.count_charges();
        let exhausted = DiagnosticBudget::new(100_000, limits(0), &request);
        let mut native = NativeValues::new(&exhausted);
        assert!(
            matches!(LogicalOriginRetention::new(&exhausted).retain(&original, &mut native),
            Err(ProjectionStop::Owned(BudgetStop::Accounting(record)))
                if record.limit_kind == LimitKind::WorkUnits && record.limit == 0 && record.consumed == 0)
        );
        assert_eq!(exhausted.usage().retained_bytes, 0);
        assert_eq!(request.charges(), 0);

        let cancelled = DiagnosticBudget::new(100_000, limits(64), &request);
        let mut native = NativeValues::new(&cancelled);
        request.cancel(CancelCause::Requested);
        assert!(matches!(
            LogicalOriginRetention::new(&cancelled).retain(&original, &mut native),
            Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                CancelCause::Requested
            )))
        ));
        assert_eq!(cancelled.usage().retained_bytes, 0);
        assert_eq!(original.occurrence_count(), 1);
    }
    /// These are supplied original owner metadata, including a lazy Bag gap;
    /// no H/source-producer authority is inferred by this storage control.
    #[trace("FR-226-AC-13")]
    #[test]
    fn storage_collection_preserves_baseline_origin_and_drops_dead_backing() {
        let key = population("pkg", "actual-population");
        let live =
            origins("kept", &key).with_locus(ReferenceOriginLocus::Parameter("parameter".into()));
        let dead = origins("dead", &key);
        let owner = DiagnosticBudget::new(1_000_000, limits(100_000), &Cancel::new());
        let mut native = NativeValues::new(&owner);
        let mut ledger = LogicalOriginRetention::new(&owner);
        ledger
            .retain(&live, &mut native)
            .expect("live original metadata");
        let live_backing = ledger
            .seen
            .iter()
            .find_map(|pin| match pin {
                Pin::Backing(value) => Some(Arc::downgrade(value)),
                _ => None,
            })
            .expect("owner backing pin");
        ledger
            .retain(&dead, &mut native)
            .expect("dead original metadata");
        let dead_backing = ledger
            .seen
            .iter()
            .rev()
            .find_map(|pin| match pin {
                Pin::Backing(value) => Some(Arc::downgrade(value)),
                _ => None,
            })
            .expect("distinct dead owner backing");
        drop(dead);
        let baseline = super::super::values::BaselineRoots {
            references: &[],
            contracts: &[],
            enum_members: &[],
            origin_indices: &[],
            states: &[],
            origin_environments: &[],
            origin_writes: &[],
            fields: &[],
            values: &[],
            types: &[],
            nodes: &[],
            origins: &[&live],
        };
        native
            .collect(&[], &[], &baseline, &mut ledger)
            .expect("full origin/value mark");
        assert!(
            dead_backing.upgrade().is_none(),
            "dead backing is not pinned by the collector"
        );
        assert_eq!(
            live_backing.strong_count(),
            2,
            "baseline original and its one retained ledger pin survive"
        );
        assert_eq!(
            live.population_at_path(&[
                PathStep::Field("kept".into()),
                PathStep::OptionValue,
                PathStep::Index(4)
            ]),
            Some(&key)
        );
        let unavailable = live
            .select(&PathStep::Field("unavailable".into()))
            .select(&PathStep::Index(0));
        assert_eq!(
            unavailable.unavailable_selection(),
            Some(CollectionKind::Bag),
            "lazy unavailable evidence remains the original metadata"
        );
    }
}

#[cfg(test)]
mod index_tests {
    use super::*;
    use filament_checked::key::DeclarationKey;
    use filament_exact::Cancel;
    use fsl_foundation::budget::BudgetStop;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use ix_trace_rs::trace;

    fn mask() -> Arc<ReferenceOriginWrites> {
        let mut writes = ReferenceOriginWrites::new();
        writes.insert((
            DeclarationKey {
                package: "actual/source/model".into(),
                node: "Cells".into(),
            },
            "original-written-holder".repeat(7),
            DeclarationKey {
                package: "actual/source/model".into(),
                node: "target".into(),
            },
        ));
        Arc::new(writes)
    }

    // This creates actual native owner storage, not an authenticated initial
    // observation. Package's real reader controls prove producer authority.
    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn actual_origin_index_and_write_mask_storage_share_once_and_keep_exact_denial_prefixes() {
        let indices = ObjectEnvironment::default().into_reference_origin_indices();
        let writes = mask();
        let run = |grant| {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(grant, super::super::source_tests::LIMITS, &request);
            let mut native = NativeValues::new(&owner);
            let mut ledger = LogicalOriginRetention::new(&owner);
            let result = ledger.retain_indices(&indices, Some(&writes), &mut native);
            (result.is_ok(), owner.usage(), ledger.seen.len())
        };
        let (ok, empty, roots) = run(0);
        assert!(!ok);
        assert_eq!(empty.retained_bytes, 0);
        assert_eq!(roots, 0);
        let (ok, measured, roots) = run(100_000_000);
        assert!(ok);
        assert_eq!(
            roots, 2,
            "actual catalog allocation and exact negative mask allocation"
        );
        assert!(
            measured.retained_bytes > 512,
            "owned original keys and text are not free Arc handles"
        );
        for grant in [measured.retained_bytes, measured.retained_bytes + 1] {
            let (ok, usage, count) = run(grant);
            assert!(ok);
            assert_eq!(usage, measured);
            assert_eq!(count, roots);
        }
        let (ok, prefix, roots) = run(measured.retained_bytes - 1);
        assert!(!ok);
        assert_eq!(
            roots, 0,
            "failed child walk rolls back every new original metadata pin"
        );
        assert!(
            prefix.retained_bytes > 0,
            "no charge refund after failed traversal"
        );
        let request = Cancel::new();
        let owner =
            DiagnosticBudget::new(100_000_000, super::super::source_tests::LIMITS, &request);
        let mut native = NativeValues::new(&owner);
        let mut ledger = LogicalOriginRetention::new(&owner);
        ledger
            .retain_indices(&indices, Some(&writes), &mut native)
            .expect("original roots");
        let before = owner.usage().retained_bytes;
        ledger
            .retain_indices(&indices, Some(&writes), &mut native)
            .expect("actual shared roots");
        assert_eq!(
            owner.usage().retained_bytes - before,
            16,
            "two outgoing references, no repeated payload"
        );
        owner.cancel(filament_exact::CancelCause::Deadline);
        let before = owner.usage();
        assert!(matches!(
            ledger.retain_indices(&indices, Some(&writes), &mut native),
            Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                filament_exact::CancelCause::Deadline
            )))
        ));
        assert_eq!(owner.usage(), before);
        assert_eq!(ledger.seen.len(), 2);
        let mut limits = super::super::source_tests::LIMITS;
        limits.work_units = 0;
        let work_owner = DiagnosticBudget::new(100_000_000, limits, &request);
        let mut native = NativeValues::new(&work_owner);
        let mut ledger = LogicalOriginRetention::new(&work_owner);
        assert!(matches!(
            ledger.retain_indices(&indices, Some(&writes), &mut native),
            Err(ProjectionStop::Owned(BudgetStop::Accounting(_)))
        ));
        assert!(ledger.seen.is_empty());
        assert_eq!(work_owner.usage().retained_bytes, 0);
    }

    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn actual_origin_index_and_write_mask_roots_survive_baseline_then_release_on_gc() {
        let indices = ObjectEnvironment::default().into_reference_origin_indices();
        let writes = mask();
        let weak_mask = Arc::downgrade(&writes);
        let request = Cancel::new();
        let owner =
            DiagnosticBudget::new(100_000_000, super::super::source_tests::LIMITS, &request);
        let mut native = NativeValues::new(&owner);
        let mut ledger = LogicalOriginRetention::new(&owner);
        ledger
            .retain_indices(&indices, Some(&writes), &mut native)
            .expect("original metadata roots");
        let weak_catalog = ledger
            .seen
            .iter()
            .find_map(|pin| match pin {
                Pin::PopulationCatalog(index) => Some(Arc::downgrade(index)),
                _ => None,
            })
            .expect("actual retained catalog Arc");
        {
            let baseline = super::super::values::BaselineRoots {
                references: &[],
                contracts: &[],
                enum_members: &[],
                origin_indices: &[&indices],
                states: &[],
                origin_environments: &[],
                origin_writes: &[&writes],
                fields: &[],
                values: &[],
                types: &[],
                nodes: &[],
                origins: &[],
            };
            native
                .collect(&[], &[], &baseline, &mut ledger)
                .expect("same original atomic GC");
            assert_eq!(ledger.seen.len(), 2);
        }
        drop(indices);
        drop(writes);
        assert!(weak_catalog.upgrade().is_some());
        assert!(weak_mask.upgrade().is_some());
        let baseline = super::super::values::BaselineRoots {
            references: &[],
            contracts: &[],
            enum_members: &[],
            origin_indices: &[],
            states: &[],
            origin_environments: &[],
            origin_writes: &[],
            fields: &[],
            values: &[],
            types: &[],
            nodes: &[],
            origins: &[],
        };
        native
            .collect(&[], &[], &baseline, &mut ledger)
            .expect("no metadata roots remain");
        assert!(
            weak_catalog.upgrade().is_none(),
            "actual original catalog allocation released"
        );
        assert!(
            weak_mask.upgrade().is_none(),
            "actual original negative mask allocation released"
        );
        assert!(ledger.seen.is_empty());
    }
}
