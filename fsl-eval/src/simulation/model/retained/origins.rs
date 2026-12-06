// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original optional-cache physical storage recipe for authenticated custody.

use ix_trace_rs::implements;

use filament_exact::{EffectiveId, NodeKey, PopulationId, Value};
use fsl_semantics::model::object_environment::{
    visit_reference_origin_writes, ContextOriginIndex, FieldOriginIndex, ReferenceOriginBuilder,
    ReferenceOriginIndexStorageSink, ReferenceOriginIndices, ReferenceOriginLocus,
    ReferenceOriginStorageSink, ReferenceOriginWrites,
};
use std::mem::size_of;
use std::sync::Arc;

/// ONLY original ModelSimState custody minted by the actual initial reader
/// or native field producer reaches this physical owner. Native identity
/// tails are fresh original copies on those paths (NATIVE-TAIL-PROOF.txt),
/// not arbitrary public identity values with unknown spare capacity.
/// This is separate from FR255 H logical LEN admission.
#[implements("FR-277-AC-1")]
pub(in crate::simulation::model) fn origin_custody(
    indices: &ReferenceOriginIndices,
    writes: Option<&Arc<ReferenceOriginWrites>>,
) -> Option<usize> {
    let mut storage = Storage { bytes: 0 };
    indices.visit_retained_storage(&mut storage).ok()?;
    if let Some(writes) = writes {
        visit_reference_origin_writes(writes, &mut storage).ok()?;
    }
    Some(storage.bytes)
}

struct Storage {
    bytes: usize,
}
impl Storage {
    #[implements("FR-277-AC-1")]
    fn add(&mut self, bytes: usize) -> Result<(), ()> {
        self.bytes = self.bytes.checked_add(bytes).ok_or(())?;
        (self.bytes != usize::MAX).then_some(()).ok_or(())
    }
    #[implements("FR-277-AC-1")]
    fn arc<T>(&mut self, value: &Arc<T>) -> Result<bool, ()> {
        self.add(super::arc_allocation(value.as_ref()))?;
        Ok(true)
    }
}
impl ReferenceOriginStorageSink for Storage {
    type Error = ();
    #[implements("FR-277-AC-1")]
    fn enter_backing(&mut self, value: &Arc<ReferenceOriginBuilder>) -> Result<bool, ()> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, ()> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn entries(&mut self, _: usize, _: usize) -> Result<(), ()> {
        // An unknown future entry kind cannot be relabelled as capacity.
        // The original optional memo simply declines an unmeasurable result.
        Err(())
    }
    #[implements("FR-277-AC-1")]
    fn owned_text(&mut self, value: &String) -> Result<(), ()> {
        self.add(value.capacity())
    }
    #[implements("FR-277-AC-1")]
    fn sequence(&mut self, len: usize, capacity: usize, bytes: usize) -> Result<(), ()> {
        if capacity < len {
            return Err(());
        }
        self.add(capacity.checked_mul(bytes).ok_or(())?)
    }
    #[implements("FR-277-AC-1")]
    fn tree_entries(&mut self, len: usize, _: usize, layout: std::alloc::Layout) -> Result<(), ()> {
        self.add(super::map_entries(len, layout.size()))
    }
    #[implements("FR-277-AC-1")]
    fn text(&mut self, value: &str) -> Result<(), ()> {
        // Current original owner uses this borrowed-only arm for native
        // ObjectId strings. Those stored references were copied by the
        // authenticated mint, with exact native String copy capacity.
        self.add(value.len())
    }
    #[implements("FR-277-AC-1")]
    fn node(&mut self, value: &NodeKey) -> Result<(), ()> {
        // Only the native structural Arc is shallow-cloned. The public native
        // Value storage owner sees the SAME backing and private capacities.
        self.add(Value::Population(PopulationId::new(value.clone())).retained_bytes())
    }
    #[implements("FR-277-AC-1")]
    fn effective(&mut self, value: &EffectiveId) -> Result<(), ()> {
        // The original native clone starts an empty chain, reserves its exact
        // length and copies each actual string through that same native owner.
        // Parent/entry layouts already include the inline identity header.
        self.add(
            value
                .owner_chain()
                .len()
                .checked_mul(size_of::<filament_exact::OriginalDeclarationKey>())
                .ok_or(())?,
        )?;
        for key in value.owner_chain() {
            self.add(key.package().len())?;
            self.add(key.node().len())?;
        }
        Ok(())
    }
    #[implements("FR-277-AC-1")]
    fn visit(&mut self) -> Result<(), ()> {
        Ok(())
    }
}
impl ReferenceOriginIndexStorageSink for Storage {
    #[implements("FR-277-AC-1")]
    fn enter_field_index(&mut self, value: &Arc<FieldOriginIndex>) -> Result<bool, ()> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn enter_context_index(&mut self, value: &Arc<ContextOriginIndex>) -> Result<bool, ()> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn enter_population_catalog(
        &mut self,
        value: &Arc<
            std::collections::BTreeMap<
                filament_exact::NodeKey,
                fsl_semantics::model::object_environment::PopulationProvenance,
            >,
        >,
    ) -> Result<bool, ()> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn enter_write_mask(&mut self, value: &Arc<ReferenceOriginWrites>) -> Result<bool, ()> {
        self.arc(value)
    }
}
