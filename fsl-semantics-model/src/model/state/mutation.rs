// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original state COW order under its immediate caller's admission.

use super::{ModelState, StateObject, StateObjects};
use filament_checked::key::DeclarationKey;
use ix_trace_rs::implements;
use std::convert::Infallible;
use std::sync::Arc;

/// Admission immediately before the ORIGINAL native parent mutations.
/// The caller inspects actual Arc ownership; this creates no owner or grant.
pub trait StateMutationAdmission {
    /// Original caller failure, preserved without conversion.
    type Error;
    /// Before the population's original tree lookup.
    fn before_population_lookup(
        &mut self,
        state: &ModelState,
        population: &DeclarationKey,
    ) -> Result<(), Self::Error>;
    /// Before both original object lookups (contains_key and get_mut).
    fn before_object_lookup(
        &mut self,
        objects: &StateObjects,
        key: &str,
    ) -> Result<(), Self::Error>;
    /// Before the population's original Arc::make_mut.
    fn before_population(&mut self, population: &Arc<StateObjects>) -> Result<(), Self::Error>;
    /// Before the selected object's original Arc::make_mut.
    fn before_object(&mut self, object: &Arc<StateObject>) -> Result<(), Self::Error>;
}

pub(super) struct Plain;
impl StateMutationAdmission for Plain {
    type Error = Infallible;
    fn before_population_lookup(
        &mut self,
        _: &ModelState,
        _: &DeclarationKey,
    ) -> Result<(), Infallible> {
        Ok(())
    }
    fn before_object_lookup(&mut self, _: &StateObjects, _: &str) -> Result<(), Infallible> {
        Ok(())
    }
    fn before_population(&mut self, _: &Arc<StateObjects>) -> Result<(), Infallible> {
        Ok(())
    }
    fn before_object(&mut self, _: &Arc<StateObject>) -> Result<(), Infallible> {
        Ok(())
    }
}

impl ModelState {
    /// The SAME original lookup and native clone-on-write, with preparation
    /// before each operation. An absent holder never invokes either COW callback.
    ///
    /// # Errors
    /// The actual admission error before the following native COW operation.
    #[implements("FR-226-AC-13")]
    pub fn object_mut_with_admission<A: StateMutationAdmission>(
        &mut self,
        population: &DeclarationKey,
        key: &str,
        admission: &mut A,
    ) -> Result<Option<&mut StateObject>, A::Error> {
        admission.before_population_lookup(self, population)?;
        let Some(objects) = self.populations.get_mut(population) else {
            return Ok(None);
        };
        admission.before_object_lookup(objects, key)?;
        if !objects.contains_key(key) {
            return Ok(None);
        }
        admission.before_population(objects)?;
        let Some(object) = Arc::make_mut(objects).get_mut(key) else {
            return Ok(None);
        };
        admission.before_object(object)?;
        Ok(Some(Arc::make_mut(object)))
    }
}
