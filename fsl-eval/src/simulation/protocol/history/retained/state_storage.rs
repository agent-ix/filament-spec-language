// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original state parents through the SAME native value retention owner.

use super::{
    overflow, work, LogicalValueRetention, ProjectionStop, Seen, StorageId, Task, PAYLOAD,
    REFERENCE,
};
use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Value, ValueType};
use fsl_semantics::model::state::{
    visit_state_objects_storage, ModelState, StateObject, StateObjects, StateStorageSink,
};
use std::sync::Arc;

#[derive(Clone, Copy)]
pub(super) enum Pass {
    Inputs,
    Stored,
    Known,
    Constructed,
    Mark,
}

impl LogicalValueRetention<'_> {
    /// Register only actual shared input backing, before any original clone.
    /// The copier owns top-level owned fields and each actual outgoing handle.
    pub(in crate::simulation::protocol::history) fn retain_state_inputs(
        &mut self,
        state: &ModelState,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::StateInputs(state))
    }
    pub(in crate::simulation::protocol::history) fn retain_state_population_input(
        &mut self,
        objects: &Arc<StateObjects>,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::StatePopulation(objects))
    }
    pub(in crate::simulation::protocol::history) fn retain_state_object_input(
        &mut self,
        object: &Arc<StateObject>,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::StateObject(object))
    }
    pub(in crate::simulation::protocol::history) fn retain_state_object_key_input(
        &mut self,
        key: &Arc<str>,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::StateObjectKey(key))
    }

    /// Only the immediate ORIGINAL first-generator return reaches this edge.
    /// All mutable construction is finished before any returned parent is pinned.
    pub(in crate::simulation::protocol::history) fn adopt_constructed_state(
        &mut self,
        original: &ModelState,
        constructed: &ModelState,
    ) -> Result<(), ProjectionStop> {
        self.walk(Task::KnownStateInputs(original))?;
        self.walk_atomic(Task::ConstructedState(constructed))
    }

    /// Liveness only, including descendants of prior-input untracked parents.
    pub(in crate::simulation::protocol::history) fn mark_state(
        &mut self,
        state: &ModelState,
    ) -> Result<(), ProjectionStop> {
        debug_assert!(self.mark.is_some());
        self.walk(Task::MarkState(state))
    }

    pub(in crate::simulation::protocol::history) fn adopt_constructed_type(
        &mut self,
        value: &ValueType,
    ) -> Result<(), ProjectionStop> {
        if !matches!(
            value,
            ValueType::Option(_)
                | ValueType::Collection(_)
                | ValueType::Map(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::BoundedQuantity(_)
        ) {
            return Err(ProjectionStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-type-construction",
                    "the-original-factory-returned-its-new-descriptor-root",
                ),
            ));
        }
        self.walk_atomic(Task::ConstructedType(value))
    }

    pub(super) fn require_state_id(&self, id: StorageId) -> Result<(), ProjectionStop> {
        if self.contains(id)? {
            Ok(())
        } else {
            Err(ProjectionStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-state-construction",
                    "original-shared-state-input-was-registered",
                ),
            ))
        }
    }

    pub(super) fn state_storage(
        &mut self,
        state: &ModelState,
        pass: Pass,
    ) -> Result<(), ProjectionStop> {
        state.visit_retained_storage(&mut StateSink {
            retained: self,
            pass,
        })
    }
    pub(super) fn state_population(
        &mut self,
        objects: &Arc<StateObjects>,
    ) -> Result<(), ProjectionStop> {
        visit_state_objects_storage(
            objects,
            &mut StateSink {
                retained: self,
                pass: Pass::Stored,
            },
        )
    }
    pub(super) fn state_object(&mut self, object: &Arc<StateObject>) -> Result<(), ProjectionStop> {
        let id = StorageId::StateObject(Arc::as_ptr(object) as usize);
        if self.remember(id, || Seen::StateObject(Arc::clone(object)))? {
            self.payload(PAYLOAD)?;
            object.visit_retained_storage(&mut StateSink {
                retained: self,
                pass: Pass::Stored,
            })?;
        }
        Ok(())
    }
    pub(super) fn state_object_key(&mut self, key: &Arc<str>) -> Result<(), ProjectionStop> {
        let id = StorageId::StateObjectKey(Arc::as_ptr(key) as *const () as usize);
        if self.remember(id, || Seen::StateObjectKey(Arc::clone(key)))? {
            self.payload(PAYLOAD)?;
            self.payload_text(key)?;
        }
        Ok(())
    }
}

struct StateSink<'visit, 'owner> {
    retained: &'visit mut LogicalValueRetention<'owner>,
    pass: Pass,
}
impl StateStorageSink for StateSink<'_, '_> {
    type Error = ProjectionStop;

    fn enter_population(&mut self, objects: &Arc<StateObjects>) -> Result<bool, Self::Error> {
        let id = StorageId::StatePopulation(Arc::as_ptr(objects) as usize);
        match self.pass {
            Pass::Inputs => {
                self.retained.state_population(objects)?;
                Ok(false)
            }
            Pass::Known => {
                self.retained.require_state_id(id)?;
                Ok(false)
            }
            Pass::Stored | Pass::Mark | Pass::Constructed => {
                let fresh = self
                    .retained
                    .remember(id, || Seen::StatePopulation(Arc::clone(objects)))?;
                if fresh && !matches!(self.pass, Pass::Constructed) {
                    self.retained.payload(PAYLOAD)?;
                }
                Ok(fresh)
            }
        }
    }

    fn enter_object_key(&mut self, key: &Arc<str>) -> Result<bool, Self::Error> {
        let id = StorageId::StateObjectKey(Arc::as_ptr(key) as *const () as usize);
        match self.pass {
            Pass::Inputs => {
                self.retained.state_object_key(key)?;
                Ok(false)
            }
            Pass::Known | Pass::Constructed => {
                self.retained.require_state_id(id)?;
                Ok(false)
            }
            Pass::Stored | Pass::Mark => {
                self.retained.payload(REFERENCE)?;
                self.retained.state_object_key(key)?;
                Ok(false)
            }
        }
    }

    fn enter_object(&mut self, object: &Arc<StateObject>) -> Result<bool, Self::Error> {
        let id = StorageId::StateObject(Arc::as_ptr(object) as usize);
        match self.pass {
            Pass::Inputs => {
                self.retained.state_object(object)?;
                Ok(false)
            }
            Pass::Known => {
                self.retained.require_state_id(id)?;
                Ok(false)
            }
            Pass::Stored | Pass::Mark | Pass::Constructed => {
                if !matches!(self.pass, Pass::Constructed) {
                    self.retained.payload(REFERENCE)?;
                }
                let fresh = self
                    .retained
                    .remember(id, || Seen::StateObject(Arc::clone(object)))?;
                if fresh && !matches!(self.pass, Pass::Constructed) {
                    self.retained.payload(PAYLOAD)?;
                }
                Ok(fresh)
            }
        }
    }

    fn declaration(&mut self, key: &DeclarationKey) -> Result<(), Self::Error> {
        self.owned_text(&key.package)?;
        self.owned_text(&key.node)
    }
    fn value(&mut self, value: &Value) -> Result<(), Self::Error> {
        // State parents add only two fixed traversal frames. Arbitrarily deep
        // native Values still use the ONE original explicit-worklist walker.
        let task = match self.pass {
            Pass::Inputs => Task::BorrowedValue(value),
            Pass::Known | Pass::Constructed => Task::KnownStateValue(value),
            Pass::Stored | Pass::Mark => Task::Value(value),
        };
        self.retained.walk(task)
    }
    fn reference(&mut self, reference: &ObjectReference) -> Result<(), Self::Error> {
        match self.pass {
            Pass::Inputs => self
                .retained
                .borrowed_node(reference.universe().root_type()),
            Pass::Known | Pass::Constructed => self
                .retained
                .require_origin_node(reference.universe().root_type()),
            Pass::Stored | Pass::Mark => self.retained.walk(Task::Reference(reference)),
        }
    }
    fn entries(&mut self, len: usize, entry_bytes: usize) -> Result<(), Self::Error> {
        let count = u64::try_from(len).map_err(|_| overflow())?;
        work(
            self.retained.owner,
            count.checked_add(1).ok_or_else(overflow)?,
        )?;
        if matches!(self.pass, Pass::Stored) {
            let bytes = len.checked_mul(entry_bytes).ok_or_else(overflow)?;
            self.retained
                .payload(u64::try_from(bytes).map_err(|_| overflow())?)?;
        }
        Ok(())
    }
    fn owned_text(&mut self, text: &String) -> Result<(), Self::Error> {
        if matches!(self.pass, Pass::Stored) {
            self.retained.payload_text(text)?;
        }
        Ok(())
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.retained.owner, 1)
    }
}
