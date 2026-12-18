// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    CheckedAbstractionFrame, CheckedAbstractionObject, CheckedNodeId, CheckedOccurrence,
    CheckedPackageV2, CheckedSemanticNodeV2, CheckedSourceMapEntry,
};
use filament_exact::IntegerInterval;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_base::wire_id::WireGraph;
use ix_trace_rs::implements;

use super::ExportRefusal;

/// The checked declaration owning an entry value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EntryValueSlot {
    /// An authored parameter and its checked binding occurrence.
    Parameter {
        /// The name in the checked declaration, for display.
        name: String,
        /// Zero-based signature position, excluding the implicit receiver and result.
        position: usize,
        /// The exact checked operation anchor, when the entry is an operation parameter.
        anchor: Option<CheckedNodeId>,
        /// The parameter declaration node in its admitted document.
        declaration: CheckedNodeId,
    },
    /// A receiver field and the occurrence of its declaring type.
    Field {
        /// The name in the declaring type.
        name: String,
        /// The type that declares the field in its admitted document.
        declaring_type: CheckedNodeId,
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
        /// The original checked type node.
        type_node: CheckedNodeId,
    },
}

/// A value drawn or read by a selected proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EntryValue {
    slot: EntryValueSlot,
    members: Vec<String>,
    domain: EntryValueDomain,
    read: bool,
    declaration_owner: Box<str>,
    occurrence: CheckedOccurrence,
}

impl EntryValue {
    /// Record a checked slot, member path, domain and proof selection.
    #[implements("FSpec-FR-331-AC-95")]
    pub fn new(
        slot: EntryValueSlot,
        members: Vec<String>,
        domain: EntryValueDomain,
        read: bool,
        declaration_owner: &str,
        occurrence: CheckedOccurrence,
    ) -> Self {
        Self {
            slot,
            members,
            domain,
            read,
            declaration_owner: declaration_owner.into(),
            occurrence,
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

    /// The selected declaration's original checked role and ordinal.
    pub fn occurrence(&self) -> &CheckedOccurrence {
        &self.occurrence
    }

    /// Resolve the original declaration in its owning admitted document.
    ///
    /// Indexed operands in the checked node belong to this document. When it
    /// is a dependency, the root package must retain that admitted dependency.
    ///
    /// # Errors
    ///
    /// The declaration, its occurrence or its unique admitted owner did not read.
    #[implements("FSpec-FR-331-AC-95")]
    pub fn declaration<'a>(
        &self,
        admitted: &'a CheckedPackageV2,
    ) -> Result<EntryDeclaration<'a>, EntryDeclarationRefusal> {
        use filament_contract_model::{
            CheckedNodeKind, CheckedNodeOwner, CheckedOccurrenceRole, ValueForm,
        };

        let node_id = match &self.slot {
            EntryValueSlot::Parameter { declaration, .. } => declaration,
            EntryValueSlot::Field { declaring_type, .. } => declaring_type,
        };
        let occurrence = self.occurrence();
        let mut pending = vec![admitted];
        let mut visited = std::collections::BTreeSet::new();
        let mut owner = None;
        while let Some(package) = pending.pop() {
            if !visited.insert(std::ptr::from_ref(package)) {
                continue;
            }
            if package.name() == self.declaration_owner.as_ref() && owner.replace(package).is_some()
            {
                return Err(EntryDeclarationRefusal::WrongOwner);
            }
            pending.extend(package.direct_dependencies());
        }
        let package = owner.ok_or(EntryDeclarationRefusal::WrongOwner)?;
        let node = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == node_id && node.occurrences.contains(occurrence))
            .ok_or(EntryDeclarationRefusal::MissingLocus)?;
        let declaration_role = match self.slot() {
            EntryValueSlot::Parameter { .. }
                if package.node_kind(node_id)
                    == Some(CheckedNodeKind::Value(ValueForm::Parameter)) =>
            {
                Some(CheckedOccurrenceRole::Expression)
            }
            EntryValueSlot::Field { .. } => match &node.owner {
                Some(CheckedNodeOwner::Source { .. }) => Some(CheckedOccurrenceRole::Declaration),
                Some(CheckedNodeOwner::Model { .. })
                    if occurrence.ordinal == 0 && node.occurrences.len() == 1 =>
                {
                    Some(CheckedOccurrenceRole::Generated)
                }
                _ => None,
            },
            _ => None,
        };
        if declaration_role.as_ref() != Some(&occurrence.role) {
            return Err(EntryDeclarationRefusal::MissingLocus);
        }
        let mut sites = package.source_map().iter().filter(|entry| {
            &entry.node_id == node_id
                && entry.role == occurrence.role
                && entry.ordinal == occurrence.ordinal
        });
        let source = sites.next().ok_or(EntryDeclarationRefusal::MissingLocus)?;
        if sites.next().is_some() {
            return Err(EntryDeclarationRefusal::MissingLocus);
        }
        Ok(EntryDeclaration {
            package,
            node,
            source,
        })
    }
}

/// The checked declaration and its occurrence, borrowed from the owner.
pub struct EntryDeclaration<'a> {
    /// The admitted package whose document holds the declaration.
    pub package: &'a CheckedPackageV2,
    /// The checked declaring node.
    pub node: &'a CheckedSemanticNodeV2,
    /// The exact occurrence and its checked source regions.
    pub source: &'a CheckedSourceMapEntry,
}

/// Why the checked entry declaration did not resolve.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EntryDeclarationRefusal {
    /// The root and its admitted dependencies held no unique matching owner.
    #[error("entry declaration owner does not match the admitted packages")]
    WrongOwner,
    /// The entry has no exact declaration occurrence in that owner.
    #[error("entry declaration locus is missing")]
    MissingLocus,
}

/// One checked rule-defined premise by original occurrence and target.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct RulePremise {
    /// The original checked predicate occurrence.
    pub occurrence: OccurrenceKey,
    /// The part of the pre-state or input to which it applies.
    pub target: PremiseTarget,
}

/// The typed target of a checked rule-defined premise.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum PremiseTarget {
    /// An invariant of the operation's pre-state context.
    Context,
    /// A type invariant of the checked receiver.
    Receiver,
    /// A type invariant of a checked argument or one of its members.
    Argument {
        /// The operation anchor that fixes the argument signature.
        anchor: CheckedNodeId,
        /// Zero-based signature position, excluding the implicit receiver and result.
        position: usize,
        /// The member path within the argument, empty for its root type.
        members: Vec<String>,
    },
}

/// Checked entry values relative to one routed request item.
#[derive(Default, Clone)]
pub struct EntryValues {
    values: Vec<EntryValue>,
    preservation: Vec<PreservationEntryValues>,
    unbound_operations: Vec<Box<str>>,
}

impl EntryValues {
    /// Assemble the per-item values and checked preservation census.
    #[implements("FR-307-AC-7", "FSpec-FR-331-AC-95")]
    pub fn new(values: Vec<EntryValue>, preservation: Vec<PreservationEntryValues>) -> Self {
        Self {
            values,
            preservation,
            unbound_operations: Vec::new(),
        }
    }

    /// Record the unbound members of the same checked preservation census.
    #[implements("FR-307-AC-7", "FSpec-FR-331-AC-95")]
    pub fn with_unbound_operations(mut self, operations: Vec<Box<str>>) -> Self {
        self.unbound_operations = operations;
        self
    }

    /// Item values outside an operation group, including the shared receiver.
    pub fn values(&self) -> &[EntryValue] {
        &self.values
    }

    /// The checked bound operations of a preservation item, in checked census order.
    pub fn preservation(&self) -> &[PreservationEntryValues] {
        &self.preservation
    }

    /// Identities of unbound operations, in checked census order.
    pub fn unbound_operations(&self) -> &[Box<str>] {
        &self.unbound_operations
    }
}

/// One bound operation contributing to an invariant's preservation check.
#[derive(Clone)]
pub struct PreservationEntryValues {
    /// The original checked model operation member identity.
    pub identity: Box<str>,
    /// The checked document that owns the binding, anchor, and operation node.
    pub package: Box<str>,
    /// The declaring type as identified in the request's checked document.
    pub request_declaring: CheckedNodeId,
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
    /// The ordinary FR-307 bindings of the item.
    Bound(&'a super::BoundItem),
    /// The bound operation links of an invariant, in checked census order.
    InvariantOperations(&'a [PreservationEntryValues]),
    /// An admitted package's typed operation-contract binding, borrowed from
    /// its requirement row and abstraction-relation term.
    AdmittedOperationContract(AdmittedOperationContract<'a>),
}

/// An FR-307 operation binding retained by an admitted package.
///
/// This view joins the exact requirement record to its checked operation
/// anchor and abstraction-relation term. It deliberately does not synthesize
/// a source [`super::BoundItem`] or copy the checked mappings.
#[derive(Clone, Copy)]
pub struct AdmittedOperationContract<'a> {
    package: &'a CheckedPackageV2,
    item: &'a filament_contract_model::RequirementItemRow,
    record: &'a filament_contract_model::OperationContractRecord,
    anchor: &'a filament_contract_model::CheckedNodeId,
    relation: &'a filament_contract_model::CheckedTerm,
    frame: &'a CheckedAbstractionFrame,
}

impl<'a> AdmittedOperationContract<'a> {
    /// The exact package whose admission retains this binding.
    pub fn package(&self) -> &'a CheckedPackageV2 {
        self.package
    }

    /// The exact admitted requirement row selected for this request item.
    pub fn item(&self) -> &'a filament_contract_model::RequirementItemRow {
        self.item
    }

    /// The typed operation-contract record retained by that row.
    pub fn record(&self) -> &'a filament_contract_model::OperationContractRecord {
        self.record
    }

    /// The checked operation anchor named by the record.
    pub fn anchor(&self) -> &'a filament_contract_model::CheckedNodeId {
        self.anchor
    }

    /// The checked abstraction-relation term supplying this binding.
    pub fn relation(&self) -> &'a filament_contract_model::CheckedTerm {
        self.relation
    }

    /// The exact frame mapping joined by anchor context and operation name.
    pub fn frame(&self) -> &'a CheckedAbstractionFrame {
        self.frame
    }
}

/// Join one bound operation-contract claim to its admitted typed binding.
///
/// The result borrows the exact requirement row, operation anchor and
/// abstraction-relation term retained by `package`; this does not rebuild a
/// source binding or read the package again.
#[implements("FR-307-AC-7")]
pub fn admitted_operation_contract<'a>(
    package: &'a CheckedPackageV2,
    graph: &WireGraph,
    claim: &OccurrenceKey,
) -> Result<AdmittedOperationContract<'a>, ExportRefusal> {
    use filament_contract_model::{CheckedTerm, RequirementRecord};

    let unknown = || ExportRefusal::UnknownItem {
        item: claim.clone(),
    };
    let claim_id = graph.wire_id(claim.node()).map_err(|_| unknown())?;
    let row = package
        .requirement_items()
        .iter()
        .find(|row| {
            row.kind == filament_contract_model::CapabilityKind::OperationContract
                && row.claim == claim_id
                && row.occurrence.role.as_wire() == claim.origin().role().as_str()
                && row.occurrence.ordinal == claim.origin().ordinal()
        })
        .ok_or_else(unknown)?;
    let Some(RequirementRecord::OperationContract(record)) = row.record.as_ref() else {
        return Err(unknown());
    };
    let Some(anchor) = record.operation.as_ref() else {
        return Err(unknown());
    };
    let bare = crate::BarePackage::new(package);
    let Some((context, operation)) = bare.operation_anchor(anchor) else {
        return Err(ExportRefusal::MissingOperationFrame {
            item: claim.clone(),
            operation: format!("{anchor:?}"),
        });
    };

    let mut selected = None;
    for node in &package.resolved_graph().nodes {
        let Some(CheckedTerm::AbstractionRelation {
            objects, frames, ..
        }) = package.term(&node.node_id)
        else {
            continue;
        };
        let Some(frame) = frames.iter().find(|frame| {
            frame.context == *context && frame.operation.as_ref() == operation.as_str()
        }) else {
            continue;
        };
        if !objects.iter().any(|object| object.type_id == *context)
            || record
                .model_objects
                .iter()
                .any(|required| !objects.iter().any(|object| object.type_id == *required))
        {
            continue;
        }
        if selected.is_some() {
            return Err(ExportRefusal::MissingOperationFrame {
                item: claim.clone(),
                operation,
            });
        }
        selected = Some((node, frame));
    }
    let Some((relation_node, frame)) = selected else {
        return Err(ExportRefusal::MissingOperationFrame {
            item: claim.clone(),
            operation,
        });
    };
    let relation = package.term(&relation_node.node_id).ok_or_else(unknown)?;
    Ok(AdmittedOperationContract {
        package,
        item: row,
        record,
        anchor,
        relation,
        frame,
    })
}
