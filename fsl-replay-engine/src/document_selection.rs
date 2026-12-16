// SPDX-License-Identifier: AGPL-3.0-or-later
//! A request's reference to a provisioned document, read by the analyze
//! adapter and by recording assessment (ADR-040 D-6).

use fsl_semantics::model::observation::DocumentRef;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

/// A `{authority, identity}` reference to a provisioned document.
#[derive(Clone, Debug, Deserialize, Serialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
pub struct DocumentSelection {
    /// The document's declared authority.
    pub authority: String,
    /// The document's declared identity.
    pub identity: String,
}

impl DocumentSelection {
    /// The document reference this selection names.
    pub fn reference(&self) -> DocumentRef {
        DocumentRef {
            authority: self.authority.clone(),
            identity: self.identity.clone(),
        }
    }

    /// Copy the authority and identity from a document reference.
    pub fn of(reference: &DocumentRef) -> Self {
        Self {
            authority: reference.authority.clone(),
            identity: reference.identity.clone(),
        }
    }

    /// Encode the selection as its two-field JSON object.
    pub fn wire(&self) -> Value {
        json!({"authority": self.authority, "identity": self.identity})
    }
}
