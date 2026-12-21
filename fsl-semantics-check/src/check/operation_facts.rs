// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-322 and FR-496, FR-576: what the checker knows of each declared
//! operation's effect frame and body, over the package graph's node keys. The
//! package writer orders these and writes the carriers.

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{NodeKey, Stop};
use ix_trace_rs::implements;

use crate::check::exact_ops::Exact;
use crate::check::lowering::{AdmittedModel, ModelClause};
use crate::model::domain_package::{DomainPackageRecord, OperationMemberRecord};

/// One declared operation's effect frame.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct OperationFrameFact {
    /// The selected document the operation is declared in.
    pub document: String,
    /// The declaring node.
    pub declaring: NodeKey,
    /// The operation's original member name.
    pub operation: String,
    /// The fields and relationships the operation writes, in declared order,
    /// every-object writes first.
    pub writes: Vec<FrameWrite>,
    /// The object types the operation creates, in declared order.
    pub creates: Vec<NodeKey>,
    /// The object types the operation deletes, in declared order.
    pub deletes: Vec<NodeKey>,
    /// Whether the operation deletes its receiver.
    pub deletes_receiver: bool,
    /// The reference parameters whose arguments the operation deletes.
    pub deletes_arguments: Vec<String>,
    /// Where the frame was declared.
    pub declared_in: FrameDeclaredIn,
}

/// One written subject of an operation's frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameWrite {
    /// A relationship, by its node.
    Relationship(NodeKey),
    /// A field, by its declaring node and name.
    Field {
        /// The field's declaring node.
        owner: NodeKey,
        /// The field's name.
        name: String,
        /// Whether only the invocation's receiver is written.
        receiver_only: bool,
    },
}

/// The declaration a frame comes from, with the member that names it there.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameDeclaredIn {
    /// A source declaration, whose member is `<Type>::<operation>`.
    SourceDeclaration {
        /// The member's spelling.
        member: String,
    },
    /// A selected model document, whose member is its original identity.
    ModelDocument {
        /// The member's identity.
        member: String,
    },
}

/// One declared operation's body: the key its frame has, and the function
/// `check` built for it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedOperationBody {
    /// The selected document, as in FR-496.
    pub document: String,
    /// The declaring node, as in FR-496.
    pub declaring: NodeKey,
    /// The original member name, as in FR-496.
    pub operation: String,
    /// The index of the operation's body clause function, or `None` for an
    /// operation without an authored body.
    pub body: Option<usize>,
}

/// The document an operation of `model` is declared in.
fn declaring_document<'a>(
    model: &'a AdmittedModel,
    source: &'a fsl_foundation::source::provenance::RawSourceRef,
) -> &'a str {
    model.source_identity().unwrap_or_else(|| {
        if model.source_package().is_some() {
            source.identity()
        } else {
            model.selected_document()
        }
    })
}

/// Every declared operation of `models`, each selected document once.
fn declared_operations(
    models: &[AdmittedModel],
) -> impl Iterator<Item = (&AdmittedModel, &OperationMemberRecord)> {
    let mut seen_documents = BTreeSet::new();
    models
        .iter()
        .filter(move |model| seen_documents.insert(model.selected_document()))
        .flat_map(|model| {
            model
                .operation_effect_inputs()
                .map(move |(_, operation)| (model, operation))
        })
}

/// Build the FSpec FR-322 operation-effect facts from the exact admitted
/// declaration records. Any missing source identity makes the whole optional
/// carrier unavailable; partial rows are never retained.
#[implements("FR-496-AC-1")]
pub(crate) fn operation_frame_facts(
    models: &[AdmittedModel],
    source: &fsl_foundation::source::provenance::RawSourceRef,
    exact: Exact<'_>,
) -> Result<Option<Vec<OperationFrameFact>>, Stop> {
    let mut rows = Vec::new();
    for (model, operation) in declared_operations(models) {
        let Some(row) = operation_frame(model, operation, source, exact)? else {
            return Ok(None);
        };
        rows.push(row);
    }
    Ok((!rows.is_empty()).then_some(rows))
}

/// The node keys of `declarations` in order, or `None` when one has no
/// model node.
fn model_nodes(
    model: &AdmittedModel,
    declarations: &[filament_checked::key::DeclarationKey],
    exact: Exact<'_>,
) -> Result<Option<Vec<NodeKey>>, Stop> {
    let mut nodes = Vec::with_capacity(declarations.len());
    for declaration in declarations {
        let Some(node) = model.model_node_key(declaration, exact)? else {
            return Ok(None);
        };
        nodes.push(node);
    }
    Ok(Some(nodes))
}

fn operation_frame(
    model: &AdmittedModel,
    operation: &OperationMemberRecord,
    source: &fsl_foundation::source::provenance::RawSourceRef,
    exact: Exact<'_>,
) -> Result<Option<OperationFrameFact>, Stop> {
    let Some(declaring) = model.model_node_key(&operation.owner, exact)? else {
        return Ok(None);
    };
    let Some(name) = model.original_member_name(&operation.key) else {
        return Ok(None);
    };
    let name = name.to_owned();
    let declared_in = if model.source_package().is_some() {
        let Some(object_name) = crate::model::intake::type_identity_segment(
            &operation.owner.package,
            &operation.owner.node,
        ) else {
            return Ok(None);
        };
        FrameDeclaredIn::SourceDeclaration {
            member: format!("{object_name}::{name}"),
        }
    } else {
        FrameDeclaredIn::ModelDocument {
            member: operation.key.node.clone(),
        }
    };
    let mut writes = Vec::new();
    for member in &operation.effect.modifies {
        let write = match model.declaration_record(member) {
            Some(DomainPackageRecord::Relationship(_)) => model
                .model_node_key(member, exact)?
                .map(FrameWrite::Relationship),
            Some(DomainPackageRecord::FieldMember(field)) => {
                field_write(model, member, &field.owner, false, exact)?
            }
            _ => None,
        };
        let Some(write) = write else {
            return Ok(None);
        };
        writes.push(write);
    }
    for member in &operation.effect.receiver_modifies {
        let Some(DomainPackageRecord::FieldMember(field)) = model.declaration_record(member) else {
            return Ok(None);
        };
        let Some(write) = field_write(model, member, &field.owner, true, exact)? else {
            return Ok(None);
        };
        writes.push(write);
    }
    let (Some(creates), Some(deletes)) = (
        model_nodes(model, &operation.effect.creates, exact)?,
        model_nodes(model, &operation.effect.deletes, exact)?,
    ) else {
        return Ok(None);
    };
    Ok(Some(OperationFrameFact {
        document: declaring_document(model, source).to_owned(),
        declaring,
        operation: name,
        writes,
        creates,
        deletes,
        deletes_receiver: operation.effect.deletes_receiver,
        deletes_arguments: operation.effect.deletes_arguments.clone(),
        declared_in,
    }))
}

/// The write of the field `member` of `owner`, or `None` when the field has
/// no original name or its owner no model node.
fn field_write(
    model: &AdmittedModel,
    member: &filament_checked::key::DeclarationKey,
    owner: &filament_checked::key::DeclarationKey,
    receiver_only: bool,
    exact: Exact<'_>,
) -> Result<Option<FrameWrite>, Stop> {
    let Some(name) = model.original_member_name(member) else {
        return Ok(None);
    };
    let name = name.to_owned();
    Ok(model
        .model_node_key(owner, exact)?
        .map(|owner| FrameWrite::Field {
            owner,
            name,
            receiver_only,
        }))
}

/// FR-576: the body of every operation FR-496 emits a row for, on the same
/// key. A body is the function `check` built for the operation's
/// `DeclarationKey`. `check` builds that function for every operation with a
/// body or refuses the compile (FR-576-AC-10 for a body with no declared
/// result), so an operation with `has_body` and no function is unreachable
/// here; it makes the whole member unavailable rather than emit a partial one.
pub(crate) fn operation_body_facts(
    models: &[AdmittedModel],
    model_clauses: &BTreeMap<usize, ModelClause>,
    source: &fsl_foundation::source::provenance::RawSourceRef,
    exact: Exact<'_>,
) -> Result<Option<Vec<CheckedOperationBody>>, Stop> {
    let mut body_of: BTreeMap<&filament_checked::key::DeclarationKey, usize> = BTreeMap::new();
    for (&index, clause) in model_clauses {
        if clause.kind == fsl_forms::DeclaredClauseKind::Body {
            body_of.entry(&clause.declaration).or_insert(index);
        }
    }
    let mut rows = Vec::new();
    for (model, operation) in declared_operations(models) {
        let Some(declaring) = model.model_node_key(&operation.owner, exact)? else {
            return Ok(None);
        };
        let body = body_of.get(&operation.key).copied();
        if body.is_none() && operation.has_body {
            return Ok(None);
        }
        let Some(name) = model.original_member_name(&operation.key) else {
            return Ok(None);
        };
        rows.push(CheckedOperationBody {
            document: declaring_document(model, source).to_owned(),
            declaring,
            operation: name.to_owned(),
            body,
        });
    }
    Ok((!rows.is_empty()).then_some(rows))
}
