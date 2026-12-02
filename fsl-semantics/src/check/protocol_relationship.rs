// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218 "Relationships": the S3 check of a protocol's `relationship r =
//! M::R;` members.
//!
//! `M::R` resolves in the unit's own declaration scope: `M` is the alias of
//! a selected model and `R` the artifact id of one of its exports. A name
//! with no such export refuses `missing_declaration`/`missing-name`; an
//! export that is not a relationship refuses `invalid_model_binding`/
//! `wrong-export`, retaining the required kind, the actual kind and the
//! export's declaration key. A checked relationship is bound to its
//! export's declaration key and the types of its two ends in the order the
//! model declares them (source, then target), never to the written name.
//! Systems Connections retain their Port ends and admission failures for
//! channel binding. Two
//! relationships of one name refuse `ambiguous_declaration`/
//! `ambiguous-name` at each declaration; relationships and channels have
//! separate namespaces.

use crate::check::Edge;
use std::collections::BTreeMap;

use filament_exact::ValueType;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::{ProtocolConstructKind, ProtocolDeclarationForm};
use fsl_foundation::Span;

use super::check::Scope;
use super::lowering::AdmittedModel;
use super::refusal::{CheckCause, ProtocolAnchorCause, SemanticCheckRefusal};
use crate::model::domain_package::DomainPackageRecord;
use filament_checked::key::DeclarationKey;

/// One checked `relationship r = M::R;` member (FR-218 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedRelationship {
    /// The protocol-local name `r`.
    pub name: String,
    /// The declaration key of the model relationship `M::R` names.
    pub key: DeclarationKey,
    /// The types of its source and target ends, in that order.
    pub ends: [ValueType; 2],
    /// Systems connection facts retained for channel `via` validation.
    pub connection: Option<CheckedConnection>,
    /// The span of the whole member.
    pub span: Span,
}

/// The admitted Port ends and direction of a protocol relationship that is a
/// systems Connection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedConnection {
    /// Source and target Port declaration keys, in model declaration order.
    pub ports: [DeclarationKey; 2],
    /// The declared direction.
    pub direction: crate::model::domain_package::RelationshipDirection,
    /// The selected model identity.
    pub model_selection: String,
    /// The effective interface types of the source and target Ports.
    pub interfaces: [filament_exact::EffectiveId; 2],
}

fn refusal(cause: ProtocolAnchorCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // `region::DeclarationRegions::refusal_region` reads the cause's own
        // span.
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(cause))),
    }
}

/// The keyword phrase of an export's kind, as a wrong-export refusal names
/// it.
fn kind_label(record: &DomainPackageRecord) -> &'static str {
    match record {
        DomainPackageRecord::Enum(_) => "variant type",
        DomainPackageRecord::Variant(_) => "variant",
        DomainPackageRecord::ObjectType(_) => "object type",
        DomainPackageRecord::FieldMember(_) => "field",
        DomainPackageRecord::RecordValueType(_) => "record value type",
        DomainPackageRecord::TupleValueType(_) => "tuple value type",
        DomainPackageRecord::TuplePosition(_) => "tuple position",
        DomainPackageRecord::EventType(_) => "event type",
        DomainPackageRecord::StateMachine(_) => "state machine",
        DomainPackageRecord::Process(_) => "process",
        DomainPackageRecord::Clause(_) => "clause",
        DomainPackageRecord::Namespace(_) => "namespace",
        DomainPackageRecord::PersistenceInterface(_) => "persistence interface",
        DomainPackageRecord::ScalarType(_) => "scalar type",
        DomainPackageRecord::SequenceType(_) => "sequence type",
        DomainPackageRecord::OptionType(_) => "option type",
        DomainPackageRecord::MapType(_) => "map type",
        DomainPackageRecord::AliasType(_) => "alias",
        DomainPackageRecord::ValueBound(_) => "value bound",
        DomainPackageRecord::OperationMember(_) => "operation",
        DomainPackageRecord::Component(_) => "part",
        DomainPackageRecord::Endpoint(_) => "port",
        DomainPackageRecord::Relationship(_) => "relationship",
        DomainPackageRecord::Allocation(_) => "allocation",
        DomainPackageRecord::Population(_) => "population",
    }
}

/// Every relationship member of `protocol`, checked against the selected
/// `models` as the protocol's own unit binds their aliases in `scope`
/// (FR-480 "Selections and imports"), in source order, or the refusals with
/// their spans.
pub(crate) fn check(
    protocol: &ProtocolDeclarationForm,
    models: &[AdmittedModel],
    scope: &Scope,
) -> Result<Vec<CheckedRelationship>, Vec<(Span, SemanticCheckRefusal)>> {
    let mut refusals = Vec::new();
    let mut by_name: BTreeMap<&str, Vec<Span>> = BTreeMap::new();
    for relationship in &protocol.relationships {
        by_name
            .entry(relationship.name.name.as_str())
            .or_default()
            .push(relationship.name.span);
    }
    for (name, loci) in &by_name {
        if loci.len() < 2 {
            continue;
        }
        for &span in loci {
            refusals.push((
                span,
                refusal(ProtocolAnchorCause::Ambiguous {
                    name: (*name).to_owned(),
                    loci: loci.clone(),
                    span,
                }),
            ));
        }
    }

    let mut checked = Vec::with_capacity(protocol.relationships.len());
    for relationship in &protocol.relationships {
        let target = &relationship.target;
        let export = target.name.split_once("::").and_then(|(alias, artifact)| {
            let model = scope.declared_model(models, &protocol.name.name, alias)?;
            Some((model, model.export(artifact)?))
        });
        let Some((model, export)) = export else {
            refusals.push((
                target.span,
                refusal(ProtocolAnchorCause::MissingRelationship {
                    relationship: relationship.name.name.clone(),
                    name: target.name.clone(),
                    span: target.span,
                }),
            ));
            continue;
        };
        let DomainPackageRecord::Relationship(record) = export else {
            refusals.push((
                target.span,
                refusal(ProtocolAnchorCause::RelationshipExport {
                    relationship: relationship.name.name.clone(),
                    name: target.name.clone(),
                    required: "relationship",
                    actual: kind_label(export),
                    export: Box::new(export.key().clone()),
                    span: target.span,
                }),
            ));
            continue;
        };
        let end = |key: &DeclarationKey| model.object_type_id(key).map(ValueType::Reference);
        use crate::model::systems::{ConnectionCheckOutcome, ConnectionOutcome};
        match model.connection_admission(&record.key) {
            Some(ConnectionCheckOutcome::Completed(ConnectionOutcome::Refused(failures))) => {
                for failure in failures {
                    refusals.push((
                        target.span,
                        refusal(ProtocolAnchorCause::ConnectionAdmission {
                            connection: Box::new(record.key.clone()),
                            code: failure.code,
                            cause: failure.cause.as_str(),
                            detail: failure.detail,
                            span: target.span,
                        }),
                    ));
                }
                continue;
            }
            Some(ConnectionCheckOutcome::Refused(cause)) => {
                refusals.push((
                    target.span,
                    refusal(ProtocolAnchorCause::ConnectionAdmission {
                        connection: Box::new(record.key.clone()),
                        code: cause.code,
                        cause: cause.cause.as_str(),
                        detail: cause.detail,
                        span: target.span,
                    }),
                ));
                continue;
            }
            Some(ConnectionCheckOutcome::Incomplete(denial)) => {
                refusals.push((
                    target.span,
                    SemanticCheckRefusal {
                        location: Location::root(Origin::Expression),
                        cause: Box::new(CheckCause::ModelIncomplete(denial)),
                    },
                ));
                continue;
            }
            Some(ConnectionCheckOutcome::Completed(ConnectionOutcome::Admitted)) | None => {}
        }
        let connection = model.connection_ends(&record.key).and_then(|ends| {
            let source_port = model.declaration_record(&record.source.type_identity)?;
            let target_port = model.declaration_record(&record.target.type_identity)?;
            let (
                crate::model::domain_package::DomainPackageRecord::Endpoint(source_port),
                crate::model::domain_package::DomainPackageRecord::Endpoint(target_port),
            ) = (source_port, target_port)
            else {
                return None;
            };
            Some((
                ends,
                CheckedConnection {
                    ports: [
                        record.source.type_identity.clone(),
                        record.target.type_identity.clone(),
                    ],
                    direction: record.direction,
                    model_selection: model.selection().identity.clone(),
                    interfaces: [
                        model.object_type_id(&source_port.value_type)?,
                        model.object_type_id(&target_port.value_type)?,
                    ],
                },
            ))
        });
        let ends = match (
            end(&record.source.type_identity),
            end(&record.target.type_identity),
        ) {
            (Some(source), Some(target)) => [source, target],
            _ => match &connection {
                Some((ends, _)) => ends.clone(),
                None => {
                    refusals.push((
                        target.span,
                        refusal(ProtocolAnchorCause::Unimplemented {
                            name: protocol.name.name.clone(),
                            construct: ProtocolConstructKind::Relationship.label(),
                            span: target.span,
                        }),
                    ));
                    continue;
                }
            },
        };
        checked.push(CheckedRelationship {
            name: relationship.name.name.clone(),
            key: record.key.clone(),
            ends,
            connection: connection.map(|(_, connection)| connection),
            span: relationship.span,
        });
    }
    if refusals.is_empty() {
        Ok(checked)
    } else {
        Err(refusals)
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;
