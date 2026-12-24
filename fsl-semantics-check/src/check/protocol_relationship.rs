// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218 "Relationships": the S3 check of a protocol's `relationship r =
//! M::R;` members.
//!
//! `M::R` resolves in the unit's own declaration scope: `M` is the alias of
//! a selected model and `R` the declared name of one of its exports. A name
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

use filament_checked::construct;
use filament_checked::model::protocol::{CheckedRelationship, ConnectionDirection};
use filament_exact::ValueType;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::{ProtocolConstructKind, ProtocolDeclarationForm, RelationshipForm};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::check::Scope;
use super::lowering::AdmittedModel;
use super::refusal::{CheckCause, ProtocolAnchorCause, SemanticCheckRefusal};
use crate::model::domain_package::{DomainPackageRecord, RelationshipRecord};
use filament_checked::key::DeclarationKey;

type CheckedRelationships =
    Result<(Vec<CheckedRelationship>, Vec<Span>), Vec<(Span, SemanticCheckRefusal)>>;

/// The provider's spelling of a declared connection direction.
fn connection_direction(
    direction: crate::model::domain_package::RelationshipDirection,
) -> ConnectionDirection {
    use crate::model::domain_package::RelationshipDirection as Declared;
    match direction {
        Declared::SourceToTarget => ConnectionDirection::SourceToTarget,
        Declared::TargetToSource => ConnectionDirection::TargetToSource,
        Declared::Bidirectional => ConnectionDirection::Bidirectional,
        Declared::Undirected => ConnectionDirection::Undirected,
    }
}

#[implements("FR-218-AC-14", "FR-056-AC-76")]
fn refusal(protocol: &ProtocolDeclarationForm, cause: ProtocolAnchorCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // `region::DeclarationRegions::refusal_region` reads the cause's own
        // span.
        location: Location::root(Origin::TypeDeclaration {
            name: protocol.name.name.clone(),
        }),
        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(cause))),
    }
}

/// The refusal of a relationship check the stage bounds stopped.
fn stopped(
    protocol: &ProtocolDeclarationForm,
    stop: &filament_exact::Stop,
) -> SemanticCheckRefusal {
    let location = Location::root(Origin::TypeDeclaration {
        name: protocol.name.name.clone(),
    });
    super::stage_exec::stop_refusal(&location, stop)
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

/// Resolve one target before applying the relationship kind and end checks.
#[implements("FR-218-AC-14", "FR-056-AC-76")]
fn relationship_export<'a>(
    protocol: &ProtocolDeclarationForm,
    relationship: &RelationshipForm,
    models: &'a [AdmittedModel],
    scope: &Scope,
    exact: super::exact_ops::Exact<'_>,
) -> Result<(&'a AdmittedModel, &'a RelationshipRecord), SemanticCheckRefusal> {
    let target = &relationship.target;
    let model = target.name.split_once("::").and_then(|(alias, name)| {
        Some((
            scope.declared_model(models, &protocol.name.name, alias)?,
            name,
        ))
    });
    let export = match model {
        Some((model, name)) => Some((
            model,
            model
                .export_candidates(name, exact)
                .map_err(|stop| stopped(protocol, &stop))?,
        )),
        None => None,
    };
    let Some((model, candidates)) = export.filter(|(_, candidates)| !candidates.is_empty()) else {
        return Err(refusal(
            protocol,
            ProtocolAnchorCause::MissingRelationship {
                relationship: relationship.name.name.clone(),
                name: target.name.clone(),
                span: target.span,
            },
        ));
    };
    let [export] = candidates.as_slice() else {
        return Err(refusal(
            protocol,
            ProtocolAnchorCause::AmbiguousRelationshipExport {
                relationship: relationship.name.name.clone(),
                name: target.name.clone(),
                candidates: candidates
                    .iter()
                    .map(|record| record.key().clone())
                    .collect(),
                span: target.span,
            },
        ));
    };
    let DomainPackageRecord::Relationship(record) = *export else {
        return Err(refusal(
            protocol,
            ProtocolAnchorCause::RelationshipExport {
                relationship: relationship.name.name.clone(),
                name: target.name.clone(),
                required: "relationship",
                actual: kind_label(export),
                export: Box::new(export.key().clone()),
                span: target.span,
            },
        ));
    };
    Ok((model, record))
}

/// Every relationship member of `protocol`, checked against the selected
/// `models` as the protocol's own unit binds their aliases in `scope`
/// (FR-480 "Selections and imports"), in source order, or the refusals with
/// their spans.
#[implements("FR-218-AC-14", "FR-056-AC-76")]
pub(crate) fn check(
    protocol: &ProtocolDeclarationForm,
    models: &[AdmittedModel],
    scope: &Scope,
    exact: super::exact_ops::Exact<'_>,
) -> CheckedRelationships {
    let mut refusals = Vec::new();
    let mut spans = Vec::new();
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
                refusal(
                    protocol,
                    ProtocolAnchorCause::Ambiguous {
                        name: (*name).to_owned(),
                        loci: loci.clone(),
                        span,
                    },
                ),
            ));
        }
    }

    let mut checked = Vec::with_capacity(protocol.relationships.len());
    for relationship in &protocol.relationships {
        let target = &relationship.target;
        let export = relationship_export(protocol, relationship, models, scope, exact);
        let (model, record) = match export {
            Ok(export) => export,
            Err(refusal) => {
                refusals.push((target.span, refusal));
                continue;
            }
        };
        let end = |key: &DeclarationKey| model.object_type_id(key).map(ValueType::Reference);
        use crate::model::systems::{ConnectionCheckOutcome, ConnectionOutcome};
        match model.connection_admission(&record.key, exact.bounds().cancel()) {
            Some(ConnectionCheckOutcome::Completed(ConnectionOutcome::Refused(failures))) => {
                for failure in failures {
                    refusals.push((
                        target.span,
                        refusal(
                            protocol,
                            ProtocolAnchorCause::ConnectionAdmission {
                                connection: Box::new(record.key.clone()),
                                code: failure.code,
                                cause: failure.cause.as_str(),
                                detail: failure.detail,
                                span: target.span,
                            },
                        ),
                    ));
                }
                continue;
            }
            Some(ConnectionCheckOutcome::Refused(cause)) => {
                refusals.push((
                    target.span,
                    refusal(
                        protocol,
                        ProtocolAnchorCause::ConnectionAdmission {
                            connection: Box::new(record.key.clone()),
                            code: cause.code,
                            cause: cause.cause.as_str(),
                            detail: cause.detail,
                            span: target.span,
                        },
                    ),
                ));
                continue;
            }
            Some(ConnectionCheckOutcome::Incomplete(denial)) => {
                refusals.push((
                    target.span,
                    SemanticCheckRefusal {
                        location: Location::root(Origin::Expression),
                        cause: Box::new(CheckCause::ModelIncomplete(Box::new(denial))),
                    },
                ));
                continue;
            }
            Some(ConnectionCheckOutcome::Stopped(stop)) => {
                return Err(vec![(
                    target.span,
                    SemanticCheckRefusal {
                        location: Location::root(Origin::Expression),
                        cause: Box::new(CheckCause::Stopped(stop)),
                    },
                )]);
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
                construct::checked_connection(
                    [
                        record.source.type_identity.clone(),
                        record.target.type_identity.clone(),
                    ],
                    connection_direction(record.direction),
                    model.selection().identity.clone(),
                    [
                        model.object_type_id(&source_port.value_type)?,
                        model.object_type_id(&target_port.value_type)?,
                    ],
                ),
            ))
        });
        let (connection_ends, connection) = connection
            .map_or((None, None), |(ends, connection)| {
                (Some(ends), Some(connection))
            });
        let ends = match (
            end(&record.source.type_identity),
            end(&record.target.type_identity),
        ) {
            (Some(source), Some(target)) => [source, target],
            _ => match connection_ends {
                Some(ends) => ends,
                None => {
                    refusals.push((
                        target.span,
                        refusal(
                            protocol,
                            ProtocolAnchorCause::Unimplemented {
                                name: protocol.name.name.clone(),
                                construct: ProtocolConstructKind::Relationship.label(),
                                span: target.span,
                            },
                        ),
                    ));
                    continue;
                }
            },
        };
        spans.push(relationship.span);
        checked.push(construct::checked_relationship(
            relationship.name.name.clone(),
            record.key.clone(),
            ends,
            connection,
        ));
    }
    if refusals.is_empty() {
        Ok((checked, spans))
    } else {
        Err(refusals)
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;
