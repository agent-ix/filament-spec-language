// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared package-route data for selected source-operation clauses.

use alloc::{format, string::String};
use filament_checked::key::DeclarationKey;
use filament_checked::model::function::FunctionState;
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{NodeTag, Owner, SemanticNode, SourceOwner};
use fsl_semantics::model::domain_package::DomainPackageRecord;
use ix_trace_rs::implements;

use crate::protocol_selection::SlotSelectionFailure;

/// An authored source operation contract clause selected by its checked
/// operation anchor, never by a synthesized function name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceOperationClause {
    /// The operation's precondition clause function.
    Precondition {
        /// Authored clause identity in this operation's checked declaration.
        name: String,
    },
    /// The operation's postcondition clause function.
    Postcondition {
        /// Authored clause identity in this operation's checked declaration.
        name: String,
    },
}

impl SourceOperationClause {
    const fn declaration_kind(&self) -> &'static str {
        match self {
            Self::Precondition { .. } => "precondition",
            Self::Postcondition { .. } => "postcondition",
        }
    }

    fn authored_name(&self) -> &str {
        match self {
            Self::Precondition { name } | Self::Postcondition { name } => name,
        }
    }

    /// Whether `declaration`, a clause function's FR-569 declaration name
    /// `[<type>, <operation>, <kind>, <label>]`, declares this clause of the
    /// operation `operation_name` of the source type `type_name`.
    #[ix_trace_rs::string_edge]
    #[implements("FR-531-AC-40")]
    pub(crate) fn is_declared_by<'a>(
        &self,
        type_name: &str,
        operation_name: &str,
        declaration: impl IntoIterator<Item = &'a str>,
    ) -> bool {
        declaration.into_iter().eq([
            type_name,
            operation_name,
            self.declaration_kind(),
            self.authored_name(),
        ])
    }
}

/// A source operation declared by the checked package.
#[doc(hidden)]
pub struct DeclaredSourceOperation<'g> {
    /// The `state`/`operation_anchor` node.
    pub anchor: NodeKey,
    /// The declaring source type's name.
    pub type_name: &'g str,
    /// The operation's name.
    pub operation_name: &'g str,
    object: &'g DeclarationKey,
}

impl<'g> DeclaredSourceOperation<'g> {
    /// The owner of the unit that declares the operation's type.
    pub fn owner(&self, graph: &'g SourceCheckedGraph) -> Option<&'g SourceOwner> {
        match source_node_for_declaration(graph, self.object)?.owner() {
            Some(Owner::Source(owner)) => Some(owner),
            _ => None,
        }
    }
}

/// Every source operation declared by `graph`, in package record order.
///
/// # Errors
///
/// The caller's bounds stopped joining an operation anchor.
#[ix_trace_rs::string_edge]
#[implements("FR-390-AC-70")]
#[doc(hidden)]
pub fn declared_source_operations<'g>(
    graph: &'g SourceCheckedGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<DeclaredSourceOperation<'g>>, Stop> {
    let mut declared = Vec::new();
    for record in graph
        .source_packages()
        .iter()
        .flat_map(|package| &package.records)
    {
        let DomainPackageRecord::OperationMember(operation) = record else {
            continue;
        };
        let Some(type_name) =
            source_identity_segment(&operation.owner.package, &operation.owner.node)
        else {
            continue;
        };
        let Some(operation_name) = operation
            .key
            .node
            .strip_prefix(&format!("{}/", operation.owner.node))
            .filter(|name| !name.is_empty() && !name.contains('/'))
        else {
            continue;
        };
        let Some(anchor) =
            graph.source_operation_anchor(&operation.owner, operation_name, bounds, storage)?
        else {
            continue;
        };
        declared.push(DeclaredSourceOperation {
            anchor,
            type_name,
            operation_name,
            object: &operation.owner,
        });
    }
    Ok(declared)
}

/// The source-owned `model`/`object_type` node for `declaration`.
#[ix_trace_rs::string_edge]
#[doc(hidden)]
pub fn source_node_for_declaration<'a>(
    graph: &'a SourceCheckedGraph,
    declaration: &DeclarationKey,
) -> Option<&'a SemanticNode> {
    graph.semantic_graph().nodes().find(|node| {
        graph.checked().resolve_declaration(&node.key()) == Some(declaration)
            && matches!(node.owner(), Some(Owner::Source(_)))
            && node.node_tag() == NodeTag::Model
            && node.semantic_form() == "object_type"
    })
}

/// The final authored segment in a declaration key's exact `ix://` identity.
#[ix_trace_rs::string_edge]
#[doc(hidden)]
pub fn source_identity_segment<'a>(package: &str, identity: &'a str) -> Option<&'a str> {
    identity
        .strip_prefix(&format!("ix://{package}/"))
        .filter(|segment| !segment.is_empty() && !segment.contains('/'))
}

/// Selects the checked clause function for an authored source operation.
#[ix_trace_rs::string_edge]
#[implements("FR-531-AC-40")]
pub fn select_source_operation_clause<'a>(
    package: &'a CheckedPackage,
    anchor: &NodeKey,
    clause: &SourceOperationClause,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<FunctionState<'a>, SlotSelectionFailure> {
    let graph = package.checker_record();
    let malformed = || SlotSelectionFailure::MalformedNode(anchor.clone());
    let operation = declared_source_operations(graph, bounds, storage)?
        .into_iter()
        .find(|operation| operation.anchor == *anchor)
        .ok_or_else(malformed)?;
    let owner = operation.owner(graph).ok_or_else(|| {
        SlotSelectionFailure::Fault(InternalFault::new(
            "FR-531",
            "source-operation-type-has-a-source-owner",
        ))
    })?;
    let mut matches = (0..)
        .map_while(|index| Some((index, graph.function_identity_at(index)?)))
        .filter(|(_, identity)| {
            graph
                .semantic_graph()
                .node(identity.clone())
                .is_some_and(|node| {
                    matches!(
                        node.owner(),
                        Some(Owner::Source(subject))
                            if subject.authority() == owner.authority()
                                && subject.identity() == owner.identity()
                    ) && node.declaration().is_some_and(|declaration| {
                        clause.is_declared_by(
                            operation.type_name,
                            operation.operation_name,
                            declaration.iter().map(|segment| segment.as_str()),
                        )
                    })
                })
        });
    let Some((index, _)) = matches.next() else {
        return Err(SlotSelectionFailure::MissingNode(anchor.clone()));
    };
    if matches.next().is_some() {
        return Err(malformed());
    }
    graph
        .checked()
        .functions()
        .function_state(index)
        .ok_or_else(|| {
            SlotSelectionFailure::Fault(InternalFault::new(
                "FR-531",
                "source-operation-clause-function-is-checked",
            ))
        })
}
