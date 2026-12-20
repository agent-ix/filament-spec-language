// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared wire representation of a checked-package locus.

use filament_exact::NodeKey;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize, Serializer};

/// A checked-package node id on the wire: the structural
/// `{"package", "path", "ordinal"}` object (FSpec FR-322), a path segment
/// being a string or a nested node id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WireNode(pub(crate) NodeKey);

/// Internal operations on [`WireNode`] used by higher replay layers.
#[doc(hidden)]
pub trait WireNodeExt: Sized {
    fn of(key: &NodeKey) -> Self;
}

impl WireNodeExt for WireNode {
    fn of(key: &NodeKey) -> Self {
        Self(key.clone())
    }
}

impl WireNode {
    #[cfg(any(test, feature = "test-support"))]
    /// Move out the original structural node key without reconstruction.
    pub fn into_key(self) -> NodeKey {
        self.0
    }
}

impl WireNode {
    /// Read the structural node object `value` holds under the caller's
    /// bounds, reserving its key from `storage`.
    ///
    /// # Errors
    /// The kernel stop: a semantic stop for a malformed node object, or the
    /// bound, cancellation or storage stop the read raised.
    pub fn read_json(
        value: &serde_json::Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        fsl_foundation::node_wire::node_key_from_json(value, bounds, storage).map(Self)
    }
}

impl<'de> serde::Deserialize<'de> for WireNode {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        // `discard_node_json` drops the value iteratively, so a deep key
        // meets no recursion limit on the way out. A serde impl takes no
        // reader context: the key is built under the fixed serde context.
        let value = <serde_json::Value as serde::Deserialize>::deserialize(deserializer)?;
        let (bounds, storage) = super::serde_context();
        let key = Self::read_json(&value, bounds, storage);
        fsl_foundation::node_wire::discard_node_json(value);
        key.map_err(|_| {
            serde::de::Error::custom(
                "the node key could not be read under the fixed serde wire limits",
            )
        })
    }
}

impl Serialize for WireNode {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // The shared structural writer walks a borrowed view; the key clone
        // shares the same node data and allocates nothing.
        fsl_foundation::node_wire::WireNodeId(self.0.clone()).serialize(serializer)
    }
}

/// A claim's checked-package `{node, occurrence}` locus on the wire (FSpec
/// FR-331's Locus); `node` is the claim's declaration `NodeRef`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireLocus {
    pub(crate) node: WireNode,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    pub(crate) occurrence: WireOccurrence,
}

/// A node occurrence's `{role, ordinal}`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct WireOccurrence {
    #[serde(deserialize_with = "read_occurrence_role")]
    pub(crate) role: String,
    pub(crate) ordinal: u64,
}

#[implements("FSpec-FR-331-AC-80")]
pub(super) fn read_occurrence_role<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<String, D::Error> {
    let role = String::deserialize(decoder)?;
    if filament_contract_model::CheckedOccurrenceRole::from_wire(&role).is_none() {
        return Err(serde::de::Error::custom("unknown FR-322 occurrence role"));
    }
    Ok(role)
}

impl WireLocus {
    /// Read the closed `{node, occurrence}` object `value` holds under the
    /// caller's bounds; `None` when it is not a well-formed locus.
    ///
    /// # Errors
    /// The bound, cancellation or storage stop the node read raised.
    #[implements("FSpec-FR-331-AC-80")]
    pub fn read_json(
        value: &serde_json::Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Self>, filament_exact::Stop> {
        let Some(map) = value.as_object() else {
            return Ok(None);
        };
        if map.len() != 2 {
            return Ok(None);
        }
        let (Some(node), Some(occurrence)) = (map.get("node"), map.get("occurrence")) else {
            return Ok(None);
        };
        let Ok(occurrence) = WireOccurrence::deserialize(occurrence) else {
            return Ok(None);
        };
        match WireNode::read_json(node, bounds, storage) {
            Ok(node) => Ok(Some(Self { node, occurrence })),
            Err(filament_exact::Stop::Semantic(_)) => Ok(None),
            Err(stop) => Err(stop),
        }
    }

    #[implements("FR-069-AC-4")]
    pub(crate) fn diagnostic_payload_bytes<E>(
        &self,
        node_bytes: &mut impl FnMut(&NodeKey) -> Result<u128, E>,
    ) -> Result<u128, E> {
        Ok(node_bytes(&self.node.0)?
            .saturating_add(u128::try_from(self.occurrence.role.len()).unwrap_or(u128::MAX))
            .saturating_add(u128::try_from(std::mem::size_of::<Self>()).unwrap_or(u128::MAX)))
    }

    #[implements("FSpec-FR-331-AC-80")]
    pub(crate) fn of_parts(node: &NodeKey, origin: &filament_exact::Origin) -> Self {
        Self {
            node: WireNode::of(node),
            occurrence: WireOccurrence {
                role: origin.role().as_str().to_owned(),
                ordinal: origin.ordinal(),
            },
        }
    }
}
