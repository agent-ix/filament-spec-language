// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{CheckedAbstractionFrame, CheckedAbstractionObject, CheckedNodeId};
use filament_exact::IntegerInterval;
use ix_trace_rs::implements;
use serde_json::Value;

/// The checked declaration owning an entry value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EntryValueSlot {
    /// An authored parameter and its checked binding occurrence.
    Parameter {
        /// The name in the checked declaration, for display.
        name: String,
        /// Zero-based signature position, excluding the implicit receiver and result.
        position: usize,
        /// The checked declaration locus, or null when unavailable.
        locus: Value,
    },
    /// A receiver field and the occurrence of its declaring type.
    Field {
        /// The name in the declaring type.
        name: String,
        /// The checked declaration locus, or null when unavailable.
        locus: Value,
    },
}

/// The checked type and any admitted bounds of an entry value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EntryValueDomain {
    /// A Boolean value.
    Boolean,
    /// An integer with an optional exact inclusive interval.
    Integer {
        /// The declared interval, or no bound for the integer type.
        bounds: Option<IntegerInterval>,
    },
    /// A collection with its admitted cardinality and element type.
    Sequence {
        /// Minimum cardinality when available.
        lower: Option<u64>,
        /// Maximum cardinality when finite.
        upper: Option<u64>,
        /// The checked element domain.
        element: Box<EntryValueDomain>,
    },
    /// A checked type with no more specific entry-value domain.
    Other {
        /// The checked type category.
        type_name: String,
        /// The selected type node when available.
        type_node: Option<Value>,
    },
}

/// A value drawn or read by a selected proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EntryValue {
    slot: EntryValueSlot,
    members: Vec<String>,
    domain: EntryValueDomain,
    read: bool,
}

impl EntryValue {
    /// Record a checked slot, member path, domain and proof selection.
    #[implements("FSpec-FR-331-AC-95")]
    pub fn new(
        slot: EntryValueSlot,
        members: Vec<String>,
        domain: EntryValueDomain,
        read: bool,
    ) -> Self {
        Self {
            slot,
            members,
            domain,
            read,
        }
    }

    /// The declaration owning the value.
    pub fn slot(&self) -> &EntryValueSlot {
        &self.slot
    }

    /// The selected member path within the slot.
    pub fn members(&self) -> &[String] {
        &self.members
    }

    /// The checked value type and declared bounds.
    pub fn domain(&self) -> &EntryValueDomain {
        &self.domain
    }

    /// Whether the selected proof reads or draws this value.
    pub fn read(&self) -> bool {
        self.read
    }
}

/// Checked entry values relative to one routed request item.
#[derive(Default, Clone)]
pub struct EntryValues {
    values: Vec<EntryValue>,
    preservation: Vec<PreservationEntryValues>,
}

impl EntryValues {
    /// Assemble the per-item values and checked preservation census.
    #[implements("FR-307-AC-7", "FSpec-FR-331-AC-95")]
    pub fn new(values: Vec<EntryValue>, preservation: Vec<PreservationEntryValues>) -> Self {
        Self {
            values,
            preservation,
        }
    }

    /// Item values outside an operation group, including the shared receiver.
    pub fn values(&self) -> &[EntryValue] {
        &self.values
    }

    /// The checked bound operations of a preservation item, in checked census order.
    pub fn preservation(&self) -> &[PreservationEntryValues] {
        &self.preservation
    }
}

/// One bound operation contributing to an invariant's preservation check.
#[derive(Clone)]
pub struct PreservationEntryValues {
    /// The original checked model operation member identity.
    pub identity: Box<str>,
    /// The retained FR-353 receiver mapping.
    pub receiver: CheckedAbstractionObject,
    /// The retained FR-353 mapping of the operation's declaring type.
    pub declaring: CheckedAbstractionObject,
    /// The retained FR-353 operation binding.
    pub binding: CheckedAbstractionFrame,
    /// The checked operation anchor.
    pub anchor: CheckedNodeId,
    /// The operation's original checked frame node.
    pub operation_node: CheckedNodeId,
    /// The operation's entry values in signature and member order.
    pub parameters: Vec<EntryValue>,
}

impl PreservationEntryValues {
    /// The original checked model operation member identity.
    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// The original parameter declarations in operation signature order.
    pub fn parameters(&self) -> &[EntryValue] {
        &self.parameters
    }
}

/// An available linked item's FR-307 binding view.
#[derive(Clone, Copy)]
pub enum ProviderBoundItem<'a> {
    /// The bound operation links of an invariant, in checked census order.
    InvariantOperations(&'a [PreservationEntryValues]),
}
