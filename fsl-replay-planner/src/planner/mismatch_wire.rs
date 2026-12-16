// SPDX-License-Identifier: AGPL-3.0-or-later
//! Planner wire projection of the canonical declaration mismatch.

use fsl_foundation::node_wire::node_key_to_json;
use serde_json::{json, Value};

use super::{InterfaceMismatch, KeyWireError};

/// The planner's existing wire/error vocabulary stays above native settlement.
pub trait InterfaceMismatchWire {
    /// The FSpec FR-492 planner-result members.
    ///
    /// # Errors
    /// Returns the original planner node-key projection refusal.
    fn to_members(&self) -> Result<Value, KeyWireError>;
    /// The FSpec FR-331 interface-mismatch counterexample.
    ///
    /// # Errors
    /// Returns the original planner node-key projection refusal.
    fn to_wire(&self) -> Result<Value, KeyWireError>;
}

impl InterfaceMismatchWire for InterfaceMismatch {
    fn to_members(&self) -> Result<Value, KeyWireError> {
        Ok(json!({
            "component": self.component,
            "interface": node_key_to_json(&self.interface)?,
            "premise": self.premise,
            "reason": self.reason.as_str(),
        }))
    }

    fn to_wire(&self) -> Result<Value, KeyWireError> {
        let mut wire = self.to_members()?;
        if let Some(members) = wire.as_object_mut() {
            members.insert("type".to_owned(), json!("interface-mismatch"));
        }
        Ok(wire)
    }
}
