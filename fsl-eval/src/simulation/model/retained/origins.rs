// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original optional-cache physical storage recipe for authenticated custody.

use ix_trace_rs::implements;

use filament_exact::{Bounds, EffectiveId, NodeKey, PopulationId, Stop, StorageBudget, Value};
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
///
/// `None` when the custody cannot be measured, so it is not retained.
///
/// # Errors
/// The stop of measuring a held identity.
#[implements("FR-277-AC-1")]
pub(in crate::simulation::model) fn origin_custody(
    indices: &ReferenceOriginIndices,
    writes: Option<&Arc<ReferenceOriginWrites>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<usize>, Stop> {
    let mut measured = Storage {
        bytes: 0,
        bounds,
        storage,
    };
    let visited = indices
        .visit_retained_storage(&mut measured)
        .and_then(|()| match writes {
            Some(writes) => visit_reference_origin_writes(writes, &mut measured),
            None => Ok(()),
        });
    match visited {
        Ok(()) => Ok(Some(measured.bytes)),
        Err(Declined::Unmeasurable) => Ok(None),
        Err(Declined::Stopped(stop)) => Err(stop),
    }
}

/// Only the newly built overlay is distinct from the retained parent roots.
#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn origin_overlay(
    indices: &ReferenceOriginIndices,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<usize>, Stop> {
    let mut measured = Storage {
        bytes: 0,
        bounds,
        storage,
    };
    match indices.visit_delta_storage(&mut measured) {
        Ok(()) => Ok(Some(measured.bytes)),
        Err(Declined::Unmeasurable) => Ok(None),
        Err(Declined::Stopped(stop)) => Err(stop),
    }
}

/// Why a custody was not measured.
enum Declined {
    Unmeasurable,
    Stopped(Stop),
}

struct Storage<'a> {
    bytes: usize,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}
impl Storage<'_> {
    #[implements("FR-277-AC-1")]
    fn add(&mut self, bytes: usize) -> Result<(), Declined> {
        self.bytes = self
            .bytes
            .checked_add(bytes)
            .ok_or(Declined::Unmeasurable)?;
        (self.bytes != usize::MAX)
            .then_some(())
            .ok_or(Declined::Unmeasurable)
    }
    #[implements("FR-277-AC-1")]
    fn arc<T>(&mut self, value: &Arc<T>) -> Result<bool, Declined> {
        self.add(super::arc_allocation(value.as_ref()))?;
        Ok(true)
    }
}
impl ReferenceOriginStorageSink for Storage<'_> {
    type Error = Declined;
    #[implements("FR-277-AC-1")]
    fn enter_backing(&mut self, value: &Arc<ReferenceOriginBuilder>) -> Result<bool, Declined> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Declined> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn entries(&mut self, _: usize, _: usize) -> Result<(), Declined> {
        // An unknown future entry kind cannot be relabelled as capacity.
        // The original optional memo simply declines an unmeasurable result.
        Err(Declined::Unmeasurable)
    }
    #[implements("FR-277-AC-1")]
    fn owned_text(&mut self, value: &String) -> Result<(), Declined> {
        self.add(value.capacity())
    }
    #[implements("FR-277-AC-1")]
    fn sequence(&mut self, len: usize, capacity: usize, bytes: usize) -> Result<(), Declined> {
        if capacity < len {
            return Err(Declined::Unmeasurable);
        }
        self.add(capacity.checked_mul(bytes).ok_or(Declined::Unmeasurable)?)
    }
    #[implements("FR-277-AC-1")]
    fn tree_entries(
        &mut self,
        len: usize,
        _: usize,
        layout: std::alloc::Layout,
    ) -> Result<(), Declined> {
        self.add(super::map_entries(len, layout.size()))
    }
    #[implements("FR-277-AC-1")]
    fn text(&mut self, value: &str) -> Result<(), Declined> {
        // Current original owner uses this borrowed-only arm for native
        // ObjectId strings. Those stored references were copied by the
        // authenticated mint, with exact native String copy capacity.
        self.add(value.len())
    }
    #[implements("FR-277-AC-1")]
    fn node(&mut self, value: &NodeKey) -> Result<(), Declined> {
        // Only the native structural Arc is shallow-cloned. The public native
        // Value storage owner sees the SAME backing and private capacities.
        let measured = PopulationId::construct(value.clone(), self.bounds, self.storage)
            .and_then(|population| {
                Value::Population(population).checked_retained_bytes(self.bounds, self.storage)
            })
            .map_err(Declined::Stopped)?;
        self.add(measured)
    }
    #[implements("FR-277-AC-1")]
    fn effective(&mut self, value: &EffectiveId) -> Result<(), Declined> {
        // The original native clone starts an empty chain, reserves its exact
        // length and copies each actual string through that same native owner.
        // Parent/entry layouts already include the inline identity header.
        self.add(
            value
                .owner_chain()
                .len()
                .checked_mul(size_of::<filament_exact::OriginalDeclarationKey>())
                .ok_or(Declined::Unmeasurable)?,
        )?;
        for key in value.owner_chain() {
            self.add(key.package().len())?;
            self.add(key.node().len())?;
        }
        Ok(())
    }
    #[implements("FR-277-AC-1")]
    fn visit(&mut self) -> Result<(), Declined> {
        Ok(())
    }
}
impl ReferenceOriginIndexStorageSink for Storage<'_> {
    #[implements("FR-277-AC-1")]
    fn enter_field_index(&mut self, value: &Arc<FieldOriginIndex>) -> Result<bool, Declined> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn enter_context_index(&mut self, value: &Arc<ContextOriginIndex>) -> Result<bool, Declined> {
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
    ) -> Result<bool, Declined> {
        self.arc(value)
    }
    #[implements("FR-277-AC-1")]
    fn enter_write_mask(&mut self, value: &Arc<ReferenceOriginWrites>) -> Result<bool, Declined> {
        self.arc(value)
    }
}
