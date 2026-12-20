// SPDX-License-Identifier: AGPL-3.0-or-later
//! The history values of a position (FR-138 `HistoryValues`) with their reads
//! and canonical key. The updates that compute them stay at the certificate
//! rank.

use std::collections::BTreeMap;

use filament_exact::Value;
use fsl_eval::simulation::model::ModelSystem;

use crate::model_check::counterexample::ObjectKey;

/// The value of each history field of each object of a concrete state
/// (FR-138 `HistoryValues`), sorted by object key and field.
#[derive(Debug, Default)]
pub struct HistoryValues {
    /// The native history values, by object and field.
    pub entries: BTreeMap<(ObjectKey, String), Value>,
}

impl HistoryValues {
    /// A bounded copy of the history values.
    ///
    /// # Errors
    ///
    /// The kernel stop of a value copy.
    pub fn copy_within(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut entries = BTreeMap::new();
        for (key, value) in &self.entries {
            entries.insert(key.clone(), value.checked_copy(bounds, storage)?);
        }
        Ok(Self { entries })
    }

    /// The value of `field` of `object`, when it has one.
    pub fn get(&self, object: &ObjectKey, field: &str) -> Option<&Value> {
        self.entries.get(&(object.clone(), field.to_owned()))
    }

    /// Every value with its object and field, in key order.
    pub fn iter(&self) -> impl Iterator<Item = (&ObjectKey, &str, &Value)> {
        self.entries
            .iter()
            .map(|((object, field), value)| (object, field.as_str(), value))
    }

    /// The canonical bytes that key these values in a product state
    /// (FR-142): each object, field and typed canonical value, in key order.
    ///
    /// # Errors
    ///
    /// [`fsl_foundation::diagnostic::EncodingRefusal`] when a value has no typed
    /// canonical form.
    pub fn key(
        &self,
        system: &ModelSystem<'_>,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        let mut bytes = Vec::new();
        for ((object, field), value) in &self.entries {
            for part in [
                object.population.package.as_bytes(),
                object.population.node.as_bytes(),
                object.key.as_bytes(),
                field.as_bytes(),
                &system.value_key(value)?,
            ] {
                bytes.extend_from_slice(
                    &u64::try_from(part.len()).unwrap_or(u64::MAX).to_be_bytes(),
                );
                bytes.extend_from_slice(part);
            }
        }
        Ok(bytes)
    }
}
