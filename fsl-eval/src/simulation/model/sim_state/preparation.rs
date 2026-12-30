// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual initial-state copies and native COW, before the original operations.

use super::super::domain::values::Values;
use super::super::{ModelKeyError, ModelKeyExpansionError};
use super::{ModelSimState, ModelStateProvenance};
use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Value};
use fsl_semantics::model::state::{ModelState, StateObject, StateObjects, StateStorageSink};
use ix_trace_rs::implements;
use std::sync::Arc;

/// The native Clone of a whole state: shared children are handles here; their
/// payload registration is separate.
struct Copies<'borrow, 'owner> {
    values: &'borrow mut Values<'owner>,
}
impl Copies<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn poll(&mut self) -> Result<(), ModelKeyExpansionError> {
        let result = self.values.poll();
        self.values.required(result)
    }
    #[implements("FR-226-AC-13")]
    fn bytes(&mut self, bytes: usize) -> Result<(), ModelKeyExpansionError> {
        let result = self.values.storage(bytes);
        self.values.required(result)
    }
    #[implements("FR-226-AC-13")]
    fn handle(&mut self) -> Result<(), ModelKeyExpansionError> {
        self.bytes(8)
    }
}
impl StateStorageSink for Copies<'_, '_> {
    type Error = ModelKeyExpansionError;
    #[implements("FR-226-AC-13")]
    fn enter_population(&mut self, _: &Arc<StateObjects>) -> Result<bool, Self::Error> {
        self.handle()?;
        Ok(false)
    }
    #[implements("FR-226-AC-13")]
    fn enter_object_key(&mut self, _: &Arc<str>) -> Result<bool, Self::Error> {
        self.handle()?;
        Ok(false)
    }
    #[implements("FR-226-AC-13")]
    fn enter_object(&mut self, _: &Arc<StateObject>) -> Result<bool, Self::Error> {
        self.handle()?;
        Ok(false)
    }
    #[implements("FR-226-AC-13")]
    fn value(&mut self, _: &Value) -> Result<(), Self::Error> {
        self.poll()
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self, _: &ObjectReference) -> Result<(), Self::Error> {
        self.poll()
    }
    #[implements("FR-226-AC-13")]
    fn entries(&mut self, len: usize, entry_bytes: usize) -> Result<(), Self::Error> {
        self.bytes(
            len.checked_mul(entry_bytes)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )
    }
    #[implements("FR-226-AC-13")]
    fn owned_text(&mut self, text: &String) -> Result<(), Self::Error> {
        let result = self.values.text_room(text);
        self.values.required(result)
    }
    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.poll()
    }
}

impl ModelSimState {
    /// Prepare the exact native initial-state Clone; no arbitrary reached
    /// state's StepEffect is discarded or treated as an initial producer.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn clone_initial_with_values(
        &self,
        values: &mut Values<'_>,
    ) -> Result<Self, ModelKeyExpansionError> {
        match &self.provenance {
            ModelStateProvenance::Anchored {
                effect: Some(_), ..
            }
            | ModelStateProvenance::RestoredFromKey { effect: Some(_) } => {
                return Err(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                    super::super::BROKEN,
                )));
            }
            ModelStateProvenance::Anchored { effect: None, .. }
            | ModelStateProvenance::RestoredFromKey { effect: None } => {}
        }
        if self.origin_indices.is_none() && self.origin_writes.is_some() {
            return Err(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                super::super::BROKEN,
            )));
        }
        let mut copies = Copies { values };
        self.state.visit_retained_storage(&mut copies)?;
        let state = self.state.clone();
        if let ModelStateProvenance::Anchored { anchor, .. } = &self.provenance {
            copies.poll()?;
            copies.owned_text(&anchor.name)?;
        }
        let provenance = self.provenance.clone();
        // Registration lends the actual payload/pins only. The original
        // owner clone below supplies its own Work and outgoing reference8.
        let origin_indices = match &self.origin_indices {
            Some(indices) => {
                copies.handle()?;
                Some(indices.clone())
            }
            None => None,
        };
        let origin_writes = match &self.origin_writes {
            Some(writes) => {
                copies.handle()?;
                Some(Arc::clone(writes))
            }
            None => None,
        };
        // SAME native field order as Clone; the struct is the moved result,
        // never an invented newly allocated Value/Arc/header charge.
        copies.handle()?;
        Ok(Self {
            state,
            provenance,
            admission: self.admission.clone(),
            origin_indices,
            origin_writes,
            canonical_key: Arc::clone(&self.canonical_key),
        })
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn reset_key_memo_with_values(
        &mut self,
        values: &mut Values<'_>,
    ) -> Result<(), ModelKeyExpansionError> {
        let mut copies = Copies { values };
        copies.poll()?;
        copies.bytes(256)?;
        copies.bytes(8)?;
        // SAME original reset, after the actual new memo admission.
        self.reset_key_memo();
        Ok(())
    }
}

pub(super) trait Choice {
    type Error;
    fn reset(&mut self, state: &mut ModelSimState) -> Result<(), Self::Error>;
    fn object_mut<'a>(
        &mut self,
        state: &'a mut ModelState,
        population: &DeclarationKey,
        object: &str,
    ) -> Result<Option<&'a mut StateObject>, Self::Error>;
    fn prepare_write(
        &mut self,
        row: &StateObject,
        field: &DeclarationKey,
        present: bool,
    ) -> Result<(), Self::Error>;
    fn shadow(
        &mut self,
        state: &mut ModelSimState,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(), Self::Error>;
}
pub(super) struct PlainChoice;
impl Choice for PlainChoice {
    type Error = std::convert::Infallible;
    fn reset(&mut self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        state.reset_key_memo();
        Ok(())
    }
    fn object_mut<'a>(
        &mut self,
        state: &'a mut ModelState,
        population: &DeclarationKey,
        object: &str,
    ) -> Result<Option<&'a mut StateObject>, Self::Error> {
        Ok(state.object_mut(population, object))
    }
    fn prepare_write(
        &mut self,
        _: &StateObject,
        _: &DeclarationKey,
        _: bool,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
    fn shadow(
        &mut self,
        state: &mut ModelSimState,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        state.shadow_field(population, object, field);
        Ok(())
    }
}


trait MaskAdmission {
    type Error;
    fn new_root(&mut self) -> Result<(), Self::Error>;
    fn cow(
        &mut self,
        writes: &Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
    ) -> Result<(), Self::Error>;
    fn row(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(DeclarationKey, String, DeclarationKey), Self::Error>;
    fn insert(
        &mut self,
        writes: &fsl_semantics::model::object_environment::ReferenceOriginWrites,
        row: &(DeclarationKey, String, DeclarationKey),
    ) -> Result<(), Self::Error>;
}
struct PlainMask;
impl MaskAdmission for PlainMask {
    type Error = std::convert::Infallible;
    fn new_root(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn cow(
        &mut self,
        _: &Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
    fn row(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(DeclarationKey, String, DeclarationKey), Self::Error> {
        Ok((population.clone(), object.to_owned(), field.clone()))
    }
    fn insert(
        &mut self,
        _: &fsl_semantics::model::object_environment::ReferenceOriginWrites,
        _: &(DeclarationKey, String, DeclarationKey),
    ) -> Result<(), Self::Error> {
        Ok(())
    }
}
#[implements("FR-226-AC-13")]
fn shadow_using<A: MaskAdmission>(
    writes: &mut Option<Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
    population: &DeclarationKey,
    object: &str,
    field: &DeclarationKey,
    admission: &mut A,
) -> Result<(), A::Error> {
    if writes.is_none() {
        admission.new_root()?;
        *writes = Some(Arc::new(
            fsl_semantics::model::object_environment::ReferenceOriginWrites::new(),
        ));
    }
    if let Some(writes) = writes {
        admission.cow(writes)?;
        let writes = Arc::make_mut(writes);
        let row = admission.row(population, object, field)?;
        admission.insert(writes, &row)?;
        writes.insert(row);
    }
    Ok(())
}
#[implements("FR-226-AC-9")]
pub(super) fn shadow_plain(
    writes: &mut Option<Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
    population: &DeclarationKey,
    object: &str,
    field: &DeclarationKey,
) {
    match shadow_using(writes, population, object, field, &mut PlainMask) {
        Ok(()) => {}
        Err(never) => match never {},
    }
}
