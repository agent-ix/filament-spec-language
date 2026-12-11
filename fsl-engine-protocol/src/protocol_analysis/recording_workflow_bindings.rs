// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected on-each workflow relationships (FSpec FR-520-AC-23).
//!
//! Shape admission retains caller selections. Only the original native
//! recording assessment can admit their activation and lifetime relationships.

use filament_canonical::{AuthorityIdentity, FixedShape};
use fsl_foundation::WorkflowInstanceKey;
use ix_trace_rs::implements;
use serde::{de, Deserialize, Deserializer, Serialize};

const MAX_JSON_INTEGER: u64 = (1_u64 << 53) - 1;

/// The selected runtime authority and original observation-to-activation entries.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RecordingWorkflowBindings {
    authority: AuthorityIdentity,
    entries: Vec<RecordingWorkflowBinding>,
}

impl FixedShape for RecordingWorkflowBindings {
    // AuthorityIdentity serializes its exact String as a scalar; entries
    // retain the same closed typed key and selector serializers.
    const DEPTH: usize =
        filament_canonical::nest(&[String::DEPTH, Vec::<RecordingWorkflowBinding>::DEPTH]);
}

/// One original observation's supplied key and native-prefix activation selector.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize, FixedShape)]
#[serde(deny_unknown_fields)]
pub struct RecordingWorkflowBinding {
    #[serde(deserialize_with = "selector")]
    observation: usize,
    instance: WorkflowInstanceKey,
    #[serde(deserialize_with = "selector")]
    activation: usize,
}

/// A selected carrier cannot be represented by the request's closed shape.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum WorkflowBindingsShapeError {
    /// The separately selected authority is empty.
    #[error("empty workflow_bindings authority")]
    EmptyAuthority,
    /// An observation selector exceeds the exact JSON integer range.
    #[error("workflow_bindings observation is out of range")]
    ObservationOutOfRange,
    /// An activation selector exceeds the exact JSON integer range.
    #[error("workflow_bindings activation is out of range")]
    ActivationOutOfRange,
}

impl RecordingWorkflowBindings {
    /// Retain shape-valid selections, without admitting native relationships.
    ///
    /// # Errors
    /// Refuses an empty expected authority. Entry/key authority equality is
    /// checked later with recording evidence by the original assessment owner.
    #[implements("FSpec-FR-520-AC-23")]
    pub fn try_new(
        authority: AuthorityIdentity,
        entries: Vec<RecordingWorkflowBinding>,
    ) -> Result<Self, WorkflowBindingsShapeError> {
        if authority.as_str().is_empty() {
            return Err(WorkflowBindingsShapeError::EmptyAuthority);
        }
        Ok(Self { authority, entries })
    }

    /// The separately selected expected runtime authority, unchanged.
    pub fn authority(&self) -> &AuthorityIdentity {
        &self.authority
    }

    /// Entries in the supplied order; their positions imply no native order.
    pub fn entries(&self) -> &[RecordingWorkflowBinding] {
        &self.entries
    }
}

impl RecordingWorkflowBinding {
    /// Retain explicit original indices and an exact opaque workflow key.
    ///
    /// # Errors
    /// Refuses selectors outside the exactly representable JSON integer range.
    #[implements("FSpec-FR-520-AC-23")]
    pub fn try_new(
        observation: usize,
        instance: WorkflowInstanceKey,
        activation: usize,
    ) -> Result<Self, WorkflowBindingsShapeError> {
        if !exact_selector(observation) {
            return Err(WorkflowBindingsShapeError::ObservationOutOfRange);
        }
        if !exact_selector(activation) {
            return Err(WorkflowBindingsShapeError::ActivationOutOfRange);
        }
        Ok(Self {
            observation,
            instance,
            activation,
        })
    }

    /// The index in the original recording's observations, before folding.
    pub fn observation(&self) -> usize {
        self.observation
    }

    /// The original producer's exact workflow key.
    pub fn instance(&self) -> &WorkflowInstanceKey {
        &self.instance
    }

    /// The index of the claimed Activate occurrence in the original prefix.
    pub fn activation(&self) -> usize {
        self.activation
    }
}

fn exact_selector(value: usize) -> bool {
    u64::try_from(value).is_ok_and(|value| value <= MAX_JSON_INTEGER)
}

fn selector<'de, D: Deserializer<'de>>(decoder: D) -> Result<usize, D::Error> {
    let value = u64::deserialize(decoder)?;
    if value > MAX_JSON_INTEGER {
        return Err(de::Error::custom(
            "workflow binding selector is out of range",
        ));
    }
    usize::try_from(value).map_err(de::Error::custom)
}

impl<'de> Deserialize<'de> for RecordingWorkflowBindings {
    #[implements("FSpec-FR-520-AC-23")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Wire {
            authority: String,
            entries: Vec<RecordingWorkflowBinding>,
        }
        let wire = Wire::deserialize(decoder)?;
        let authority = AuthorityIdentity::new(wire.authority).map_err(de::Error::custom)?;
        Self::try_new(authority, wire.entries).map_err(de::Error::custom)
    }
}
