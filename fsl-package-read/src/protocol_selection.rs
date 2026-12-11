// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-side protocol slot selector request and refusal types.

use alloc::string::String;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::InternalFault;

/// Plain-data request for one protocol expression member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolSlotDescriptor {
    node: NodeKey,
    member: String,
    index: Option<usize>,
}

impl ProtocolSlotDescriptor {
    /// Construct a selector request; validity is checked by the evaluation view.
    pub fn new(node: NodeKey, member: impl Into<String>, index: Option<usize>) -> Self {
        Self {
            node,
            member: member.into(),
            index,
        }
    }

    /// The requested protocol node identity.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }
    /// The exact requested protocol member.
    pub fn member(&self) -> &str {
        &self.member
    }
    /// The requested list position, when the member is indexed.
    pub fn index(&self) -> Option<usize> {
        self.index
    }
}

/// Why a view could not select the requested checked expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SlotSelectionFailure {
    /// The requested node does not exist in the source package.
    MissingNode(NodeKey),
    /// The requested node exists but is not a protocol node.
    MalformedNode(NodeKey),
    /// The member or list position is absent.
    MissingMember {
        /// Requested member name.
        name: String,
        /// Requested list index, if present.
        index: Option<usize>,
    },
    /// A checked-package invariant failed during selection.
    Fault(InternalFault),
}
