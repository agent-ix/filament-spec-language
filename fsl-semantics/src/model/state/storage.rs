// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the original state storage through its caller's existing owner.

use ix_trace_rs::implements;
use std::mem::size_of;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Value};
use filament_semantic_value::relationship_extent::RelationshipExtent;

use super::{ModelState, StateObject, StateObjects};

/// Actual native roots and borrowed fields, without another state/value table.
/// A fresh parent must be admitted/pinned before its children are inspected;
/// rollback and normal/copy/mark policy stay with the caller's SAME ledger.
pub trait StateStorageSink {
    /// Original caller failure, moved through the same native traversal.
    type Error;
    /// Enter the actual population allocation before visiting its children.
    fn enter_population(&mut self, objects: &Arc<StateObjects>) -> Result<bool, Self::Error>;
    /// A leaf allocation: this callback sees the actual Arc<str> and admits
    /// its bytes when fresh as well as any actual outgoing handle.
    fn enter_object_key(&mut self, key: &Arc<str>) -> Result<bool, Self::Error>;
    /// Enter the actual row allocation before visiting its owned fields.
    fn enter_object(&mut self, object: &Arc<StateObject>) -> Result<bool, Self::Error>;
    /// Borrow both original owned components of a declaration identity.
    #[implements("FR-226-AC-13")]
    fn declaration(&mut self, key: &DeclarationKey) -> Result<(), Self::Error> {
        self.owned_text(&key.package)?;
        self.owned_text(&key.node)
    }
    /// Lend the ORIGINAL child to the existing native Value owner. This
    /// visitor never clones a Value or selects a second value walker.
    fn value(&mut self, value: &Value) -> Result<(), Self::Error>;
    /// Lend the actual original standalone reference to its existing owner.
    fn reference(&mut self, reference: &ObjectReference) -> Result<(), Self::Error>;
    /// Original initialized logical units: tree entries use256; sequences
    /// use their native element size. No allocator capacity is supplied as LEN.
    fn entries(&mut self, len: usize, entry_bytes: usize) -> Result<(), Self::Error>;
    /// Borrow an actual owned string, without converting its capacity to LEN.
    #[expect(
        clippy::ptr_arg,
        reason = "the storage accounting route reads the original String capacity"
    )]
    fn owned_text(&mut self, text: &String) -> Result<(), Self::Error>;
    /// Admission/cancellation before acquisition and every native next.
    fn visit(&mut self) -> Result<(), Self::Error>;
}

impl ModelState {
    /// Visit the original shared parent roots and owned top-level metadata.
    /// This supplies storage facts, never authentication or a funding grant.
    ///
    /// # Errors
    /// The original sink's first error, before the following native step.
    #[implements("FR-226-AC-13")]
    pub fn visit_retained_storage<S: StateStorageSink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        sink.visit()?;
        sink.entries(self.populations.len(), 256)?;
        let mut populations = self.populations.iter();
        loop {
            sink.visit()?;
            let Some((population, objects)) = populations.next() else {
                break;
            };
            sink.declaration(population)?;
            visit_state_objects_storage(objects, sink)?;
        }
        sink.visit()?;
        sink.entries(
            self.extents.len(),
            size_of::<RelationshipExtent<DeclarationKey>>(),
        )?;
        let mut extents = self.extents.iter();
        loop {
            sink.visit()?;
            let Some(extent) = extents.next() else {
                break;
            };
            sink.declaration(&extent.relationship)?;
            sink.entries(extent.instances.len(), size_of_val_instance(extent))?;
            let mut instances = extent.instances.iter();
            loop {
                sink.visit()?;
                let Some(instance) = instances.next() else {
                    break;
                };
                sink.reference(&instance.source)?;
                sink.reference(&instance.target)?;
            }
        }
        Ok(())
    }
}

// The original generic instance type is inferred from its real native Vec,
// including an empty extent. No layout is guessed or private type reified.
#[implements("FR-226-AC-13")]
fn element_size<T>(_: &[T]) -> usize {
    size_of::<T>()
}
#[implements("FR-226-AC-13")]
fn size_of_val_instance(extent: &RelationshipExtent<DeclarationKey>) -> usize {
    element_size(&extent.instances)
}

/// Visit ONE actual population root, then the SAME original object-map core.
///
/// # Errors
/// The first original sink error; newly acquired pins must roll back together.
#[implements("FR-226-AC-13")]
pub fn visit_state_objects_storage<S: StateStorageSink>(
    objects: &Arc<StateObjects>,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.visit()?;
    if !sink.enter_population(objects)? {
        return Ok(());
    }
    visit_objects(objects, sink)
}

#[implements("FR-226-AC-13")]
fn visit_objects<S: StateStorageSink>(
    objects: &StateObjects,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.entries(objects.len(), 256)?;
    sink.visit()?;
    let mut objects = objects.iter();
    loop {
        sink.visit()?;
        let Some((key, object)) = objects.next() else {
            break;
        };
        let _ = sink.enter_object_key(key)?;
        sink.visit()?;
        if sink.enter_object(object)? {
            object.visit_retained_storage(sink)?;
        }
    }
    Ok(())
}

impl StateObject {
    /// Lend the SAME actual declared type, field keys and child Values to
    /// an original root/input/clone/mark policy. No field is reconstructed.
    ///
    /// # Errors
    /// The first original sink refusal, before further native inspection.
    #[implements("FR-226-AC-13")]
    pub fn visit_retained_storage<S: StateStorageSink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        sink.visit()?;
        sink.declaration(&self.type_identity)?;
        sink.entries(self.fields.len(), 256)?;
        sink.visit()?;
        let mut fields = self.fields.iter();
        loop {
            sink.visit()?;
            let Some((field, value)) = fields.next() else {
                break;
            };
            sink.declaration(field)?;
            sink.value(value)?;
        }
        Ok(())
    }
}
