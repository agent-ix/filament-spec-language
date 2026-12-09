// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-export the shared exact structural node-identity wire codec, plus the
//! FSL-specific borrowed projections retained for existing consumers.

pub use crate::node_identity::{
    encode_node_key, project_node_key, NodeIdentitySink, TextNodeIdentity,
};
pub use filament_exact::node_wire::*;

/// FSpec FR-322's `NodeId` object of a node, as a document member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WireNodeId(pub filament_exact::NodeKey);

impl serde::Serialize for WireNodeId {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let node = node_key_to_json(&self.0).map_err(serde::ser::Error::custom)?;
        serde::Serialize::serialize(&node, serializer)
    }
}

impl<'de> serde::Deserialize<'de> for WireNodeId {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = <serde_json::Value as serde::Deserialize>::deserialize(deserializer)?;
        node_key_from_json(&value)
            .map(Self)
            .map_err(|_| serde::de::Error::custom("expected a node identity"))
    }
}
