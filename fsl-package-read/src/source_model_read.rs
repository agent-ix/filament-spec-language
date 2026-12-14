// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-740 "Source objects": the source packages of a checked package's
//! source-object identity rows.
//!
//! A `probabilistic` node names the object type and operation it declares on
//! (FR-569). S3 joins it to the source package it built from the unit's
//! source text; the bytes do not carry that package, so a reader rebuilds one
//! per declaring unit from the rows: [`BarePackage::source_model`].
//!
//! A row carries the type's name, supertypes, fields, identity fields and
//! populations, and for each operation its name, parameters and the FR-496
//! effect row joined by `(document, declaring, operation)`. The rebuilt
//! package holds the source facts the package route's probabilistic model
//! reads.

use filament_checked::model::domain_package::OperationEffect;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_contract_model::{
    CheckedFieldScope, CheckedFrameModification, CheckedNodeId, CheckedNodeOwner,
    CheckedOperationEffectOrigin, CheckedOperationEffectRow, CheckedScopedDeletion,
    CheckedSemanticNodeV2, SelectedSourceObjectMember,
};
use filament_exact::{EffectiveId, Integer, IntegerInterval, ValueType};
use filament_semantic_value::catalog::InternalFault;
use fsl_semantics::check::{
    package_of_source_rows, source_identity, source_type_node_key, SourceRowField, SourceRowObject,
    SourceRowOperation, SourceRowParameter,
};
use fsl_semantics::model::domain_package::{DomainPackage, ValueTypeRef};
use ix_trace_rs::implements;

use crate::read::wire_graph;
use crate::reader_protocol_projection::{declared_value_type, TypeError, TypeReader};
use crate::BarePackage;

/// A package's source-object rows do not describe a source model.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SourceModelFault {
    /// A row's direct supertype is the node of no source-object row. The
    /// identity rows' own read joins every supertype to a row, so rows read
    /// from a package do not give this fault.
    #[error("the supertype of `{object}` is no source object type of the package")]
    UnknownSupertype {
        /// The row's type name.
        object: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// A row's operation identity is not `<type>::<operation>`.
    #[error("the operation identity `{identity}` is not `<type>::<operation>`")]
    MalformedOperation {
        /// The operation identity the row states.
        identity: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// The source-object operation has no matching FR-496 effect row.
    #[error("the source operation `{operation}` has no FR-496 effect row")]
    MissingOperationEffect {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// More than one FR-496 effect row names the source-object operation.
    #[error("the source operation `{operation}` has multiple FR-496 effect rows")]
    DuplicateOperationEffect {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// An admitted source-operation effect refers to a declaration the
    /// source-object rows cannot rebuild.
    #[error("the FR-496 effect of `{operation}` refers to an unread source declaration")]
    UnreadOperationEffectTarget {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// An FR-496 row's origin or member identity disagrees with the operation
    /// selected by the source-object row.
    #[error("the FR-496 effect row for `{operation}` has a mismatched provenance")]
    MismatchedOperationEffect {
        /// The source operation identity.
        operation: String,
        /// The declaring source-object row.
        node: CheckedNodeId,
    },
    /// A row's node is owned by no source unit the package locks. The rows'
    /// own read joins each row to a node of the package, so rows read from a
    /// package do not give this fault.
    #[error("the source object `{object}` is owned by no locked source unit")]
    UnownedObject {
        /// The row's type name.
        object: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// A `probabilistic` node names an operation one of whose parameter types
    /// the row does not let a reader rebuild.
    #[error("the type of parameter `{parameter}` of `{operation}` is not readable from its row")]
    UnreadParameter {
        /// The operation's source identity, `<type>::<operation>`.
        operation: String,
        /// The parameter's name.
        parameter: String,
        /// The row's node.
        node: CheckedNodeId,
    },
    /// A direct data field of a source-object row does not name a readable
    /// checked type node.
    #[error("the type of source-object field `{field}` is not readable from its row")]
    UnreadField {
        /// The field's admitted name.
        field: String,
        /// The declaring row's node.
        node: CheckedNodeId,
    },
    /// Reading a row's parameter types broke an invariant admission
    /// established. An admitted package does not give this fault.
    #[error("the parameter types of a source-object row are not readable from the package")]
    ParameterTypeFault {
        /// The row's node.
        node: CheckedNodeId,
        /// The broken invariant.
        fault: InternalFault,
    },
    /// Reading a direct source-object field type broke an invariant admission
    /// established. An admitted package does not give this fault.
    #[error("the type of a source-object field is not readable from the package")]
    FieldTypeFault {
        /// The declaring row's node.
        node: CheckedNodeId,
        /// The broken invariant.
        fault: InternalFault,
    },
}

impl SourceModelFault {
    /// The source-object row's node the fault is at.
    pub fn node(&self) -> &CheckedNodeId {
        match self {
            Self::UnknownSupertype { node, .. }
            | Self::MalformedOperation { node, .. }
            | Self::UnownedObject { node, .. }
            | Self::MissingOperationEffect { node, .. }
            | Self::DuplicateOperationEffect { node, .. }
            | Self::UnreadOperationEffectTarget { node, .. }
            | Self::MismatchedOperationEffect { node, .. }
            | Self::UnreadParameter { node, .. }
            | Self::UnreadField { node, .. }
            | Self::ParameterTypeFault { node, .. } => node,
            Self::FieldTypeFault { node, .. } => node,
        }
    }

    /// The invalid-package cause for an absent or nonunique FR-496 source
    /// operation effect row, if this fault represents either join failure.
    pub const fn operation_effect_cause(&self) -> Option<&'static str> {
        match self {
            Self::MissingOperationEffect { .. } => Some("source-operation-effect-missing"),
            Self::DuplicateOperationEffect { .. } => Some("source-operation-effect-duplicate"),
            _ => None,
        }
    }
}

/// An operation parameter whose type a row spells in a form a reader does not
/// rebuild, so the operation is left out of the source package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnreadSourceParameter {
    /// The declaring object type's name.
    pub object: String,
    /// The declaring object type's node key, as a `probabilistic` node names it.
    pub declaring: filament_exact::NodeKey,
    /// The operation's name.
    pub operation: String,
    /// The parameter's name.
    pub parameter: String,
    /// The declaring row's node.
    pub node: CheckedNodeId,
}

/// The source packages a checked package's source-object rows describe.
#[derive(Clone, Debug, Default)]
pub struct SourceModel {
    /// One source package per declaring unit, in the order S3 builds them
    /// ([`source_identity`]).
    pub packages: Vec<DomainPackage>,
    /// The parameters of operations left out of those packages.
    pub unread: Vec<UnreadSourceParameter>,
}

/// One original source unit's model availability, without replacing missing facts.
#[derive(Debug)]
pub struct SourceModelInput {
    /// The source model's original identity, assigned before partitioning.
    pub identity: String,
    /// The admitted object declarations belonging to this model.
    pub declarations: Vec<CheckedNodeId>,
    /// Its existing model records or the original typed read failure.
    pub input: Result<SourceModel, SourceModelFault>,
}

/// The rows of one declaring unit, with the identity S3 gives its source
/// package.
pub(crate) struct UnitRows {
    pub(crate) identity: String,
    /// SourceOwner identity used as FR-496's `document` key.
    pub(crate) source_document: String,
    pub(crate) objects: Vec<SourceRowObject>,
    /// The position in the supply's source-object rows of each object, in
    /// `objects` order.
    pub(crate) rows: Vec<usize>,
    pub(crate) nodes: Vec<CheckedNodeId>,
}

impl BarePackage<'_> {
    /// The source objects the supply's identity rows describe, by name and
    /// direct supertypes, grouped by declaring unit in S3's order, each group
    /// under the identity S3 gives that unit's source package. Empty when the
    /// package declares none or holds no identity rows. No operation is read.
    pub(crate) fn source_units(&self) -> Result<Vec<UnitRows>, SourceModelFault> {
        let Ok((supply, _)) = self.witness() else {
            return Ok(Vec::new());
        };
        let rows = supply.identities.source_objects();
        if rows.is_empty() {
            return Ok(Vec::new());
        }
        let package = self.package();
        let owners: BTreeMap<&CheckedNodeId, &CheckedNodeOwner> = package
            .resolved_graph()
            .nodes
            .iter()
            .filter_map(|node| Some((&node.node_id, node.owner.as_ref()?)))
            .collect();
        let sources = &package.lock().sources;
        let names: BTreeMap<&CheckedNodeId, &str> = rows
            .iter()
            .map(|row| (&row.structural_node, row.source_identity.as_ref()))
            .collect();
        // S3 numbers the units that declare an object, in the order of the
        // package's sources.
        let mut by_unit: BTreeMap<usize, UnitRows> = BTreeMap::new();
        for (index, row) in rows.iter().enumerate() {
            let unowned = || SourceModelFault::UnownedObject {
                object: row.source_identity.to_string(),
                node: row.structural_node.clone(),
            };
            let Some(CheckedNodeOwner::Source {
                authority,
                identity,
            }) = owners.get(&row.structural_node).copied()
            else {
                return Err(unowned());
            };
            let position = sources
                .iter()
                .position(|source| source.authority == *authority && source.identity == *identity)
                .ok_or_else(unowned)?;
            let supertypes = row
                .supertypes
                .iter()
                .map(|node| {
                    names
                        .get(node)
                        .map(|name| (*name).to_owned())
                        .ok_or_else(|| SourceModelFault::UnknownSupertype {
                            object: row.source_identity.to_string(),
                            node: row.structural_node.clone(),
                        })
                })
                .collect::<Result<Vec<_>, _>>()?;
            let unit = by_unit.entry(position).or_insert_with(|| UnitRows {
                identity: String::new(),
                source_document: identity.to_string(),
                objects: Vec::new(),
                rows: Vec::new(),
                nodes: Vec::new(),
            });
            unit.objects.push(SourceRowObject {
                name: row.source_identity.to_string(),
                abstract_type: row.is_abstract,
                supertypes,
                fields: Vec::new(),
                operations: Vec::new(),
            });
            unit.rows.push(index);
            unit.nodes.push(row.structural_node.clone());
        }
        Ok(by_unit
            .into_values()
            .enumerate()
            .map(|(position, mut unit)| {
                unit.identity = source_identity(package.name(), position);
                unit
            })
            .collect())
    }

    /// The admitted source-object node to the effective type identity the
    /// source route builds for its declaring unit.
    pub(crate) fn source_object_effective_ids(
        &self,
    ) -> Result<BTreeMap<CheckedNodeId, EffectiveId>, SourceModelFault> {
        let units = self.source_units()?;
        if self.witness().is_err() {
            return Ok(BTreeMap::new());
        }
        let mut identities = BTreeMap::new();
        for unit in units {
            for (object, node) in unit.objects.iter().zip(unit.nodes) {
                identities.insert(
                    node,
                    source_object_effective_id(&unit.identity, &object.name),
                );
            }
        }
        Ok(identities)
    }

    /// The object types of the source units as declarations of a type
    /// environment, keyed under the same source-unit identities as source
    /// evaluation.
    #[implements("FR-531-AC-64")]
    pub(crate) fn source_object_declarations(
        &self,
    ) -> Result<Vec<filament_semantic_value::declaration::ObjectTypeDeclaration>, SourceModelFault>
    {
        let units = self.source_units()?;
        let Ok((supply, identities)) = self.witness() else {
            return Ok(Vec::new());
        };
        let Some(first) = units.iter().find_map(|unit| unit.nodes.first()) else {
            return Ok(Vec::new());
        };
        let package = self.package();
        let nodes: BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let graph = wire_graph(package).map_err(|_| SourceModelFault::FieldTypeFault {
            node: first.clone(),
            fault: InternalFault::new("FR-390", "bare-package-has-structural-keys"),
        })?;
        let object_ids = self.source_object_effective_ids()?;
        let types = TypeReader {
            admitted: package,
            identities,
            nodes: &nodes,
            graph: &graph,
            projections: self.exact_type_projections(),
            source_object_ids: Some(&object_ids),
            preparation: None,
        };
        let rows = supply.identities.source_objects();
        let member_facts = supply.identities.source_object_member_facts();
        let mut declarations = Vec::new();
        for unit in units {
            for ((object, row_index), node) in unit.objects.iter().zip(&unit.rows).zip(&unit.nodes)
            {
                let fields = direct_fields(
                    &types,
                    &unit.identity,
                    &object.name,
                    &rows[*row_index],
                    &member_facts[*row_index],
                    node,
                )?
                .into_iter()
                // Clock places are carried by the timed model rather than the
                // value type environment, as S3's declarations carry them.
                .filter_map(|(name, value_type, presence)| {
                    Some(filament_semantic_value::declaration::FieldDeclaration::new(
                        &name,
                        value_type?,
                        presence,
                    ))
                })
                .collect();
                let supertypes = object
                    .supertypes
                    .iter()
                    .map(|name| source_object_effective_id(&unit.identity, name))
                    .collect();
                declarations.push(
                    filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                        source_object_effective_id(&unit.identity, &object.name),
                        object.name.clone(),
                        fields,
                    )
                    .with_supertypes(supertypes),
                );
            }
        }
        Ok(declarations)
    }

    /// FSL FR-740 "Source objects": the source packages the package's
    /// source-object identity rows describe, one per declaring unit under
    /// S3's identity for it, which the reader joins its `probabilistic` nodes
    /// to as S3 joins them to the packages it built.
    ///
    /// # Errors
    ///
    /// A [`SourceModelFault`] when the rows do not describe such packages.
    #[implements("FR-740-AC-6")]
    pub fn source_model(&self) -> Result<SourceModel, SourceModelFault> {
        let mut source = SourceModel::default();
        for input in self.source_model_inputs()? {
            let model = input.input?;
            source.packages.extend(model.packages);
            source.unread.extend(model.unread);
        }
        Ok(source)
    }

    /// Read each original source model once, retaining independent typed failures.
    ///
    /// # Errors
    /// Returns the original fault when shared identity or type authority cannot
    /// be read; a model-local failure remains beside that model's declarations.
    #[implements("FR-940-AC-77")]
    pub fn source_model_inputs(&self) -> Result<Vec<SourceModelInput>, SourceModelFault> {
        let units = self.source_units()?;
        let Ok((supply, identities)) = self.witness() else {
            return Ok(Vec::new());
        };
        let rows = supply.identities.source_objects();
        let Some(first) = units.iter().find_map(|unit| unit.nodes.first()) else {
            return Ok(Vec::new());
        };
        let package = self.package();
        let nodes: BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let graph = wire_graph(package).map_err(|_| SourceModelFault::ParameterTypeFault {
            node: first.clone(),
            fault: InternalFault::new("FR-390", "bare-package-has-structural-keys"),
        })?;
        let object_ids = self.source_object_effective_ids()?;
        let types = TypeReader {
            admitted: package,
            identities,
            nodes: &nodes,
            graph: &graph,
            projections: self.exact_type_projections(),
            source_object_ids: Some(&object_ids),
            preparation: None,
        };
        let source_type_keys = source_object_declaration_keys(&units);
        let operation_effect_rows = package.operation_effect_rows();
        let member_facts = supply.identities.source_object_member_facts();
        let mut inputs = Vec::with_capacity(units.len());
        for mut unit in units {
            let identity = unit.identity.clone();
            let declarations = unit.nodes.clone();
            let input = (|| {
                let mut model = SourceModel::default();
                for (object, &index) in unit.objects.iter_mut().zip(&unit.rows) {
                    let row = &rows[index];
                    let node = &row.structural_node;
                    object.fields = direct_fields(
                        &types,
                        &unit.identity,
                        &object.name,
                        row,
                        &member_facts[index],
                        node,
                    )?
                    .into_iter()
                    .map(|(name, value_type, presence)| match value_type {
                        Some(value_type) => SourceRowField::declared(name, presence, &value_type),
                        None => SourceRowField::clock(name, presence),
                    })
                    .collect();
                    for operation in &row.operations {
                        let name = operation
                            .identity
                            .split_once("::")
                            .map(|(_, name)| name)
                            .ok_or_else(|| SourceModelFault::MalformedOperation {
                                identity: operation.identity.to_string(),
                                node: node.clone(),
                            })?;
                        let mut parameters = Vec::with_capacity(operation.parameters.len());
                        let mut readable = true;
                        for parameter in &operation.parameters {
                            let clock = operation.clock_parameters.contains(&parameter.name);
                            let read =
                                row_parameter(&types, parameter, clock).map_err(|fault| {
                                    SourceModelFault::ParameterTypeFault {
                                        node: node.clone(),
                                        fault,
                                    }
                                })?;
                            match read {
                                Some(read) => parameters.push(read),
                                None => {
                                    readable = false;
                                    model.unread.push(UnreadSourceParameter {
                                        object: object.name.clone(),
                                        declaring: source_type_node_key(
                                            self.package().name(),
                                            &object.name,
                                        )
                                        .ok_or_else(|| SourceModelFault::UnownedObject {
                                            object: object.name.clone(),
                                            node: node.clone(),
                                        })?,
                                        operation: name.to_owned(),
                                        parameter: parameter.name.to_string(),
                                        node: node.clone(),
                                    });
                                }
                            }
                        }
                        if readable {
                            let effect = source_operation_effect(
                                operation_effect_rows,
                                &unit.source_document,
                                node,
                                &operation.identity,
                                name,
                                &source_type_keys,
                            )?;
                            object.operations.push(SourceRowOperation {
                                name: name.to_owned(),
                                parameters,
                                effect,
                            });
                        }
                    }
                }
                model
                    .packages
                    .push(package_of_source_rows(&unit.identity, &unit.objects));
                Ok(model)
            })();
            inputs.push(SourceModelInput {
                identity,
                declarations,
                input,
            });
        }
        Ok(inputs)
    }
}

/// The fields a source-object row's type declares itself, in row order:
/// each field's name, checked type and presence. A clock entry has no Exact
/// value type and is given as `None`. The effective row also carries
/// inherited members; an original identity equal to this object's canonical
/// direct field key is the producer's ownership fact.
fn direct_fields(
    types: &TypeReader<'_>,
    unit: &str,
    object: &str,
    row: &filament_contract_model::SelectedSourceObjectRow,
    facts: &[fsl_package_base::SourceObjectMemberFacts],
    node: &CheckedNodeId,
) -> Result<Vec<(String, Option<ValueType>, filament_exact::Presence)>, SourceModelFault> {
    let mut fields = Vec::new();
    for (member, fact) in row.members.iter().zip(facts) {
        let (original_member_identity, _, presence, exact_type) =
            fsl_package_base::internal::source_object_member_facts(fact);
        let direct_identity = format!("ix://{unit}/{object}/{}", member.name);
        if original_member_identity != direct_identity {
            continue;
        }
        let Some(exact_type) = exact_type else {
            fields.push((member.name.to_string(), None, presence));
            continue;
        };
        let Some(type_node) = member.type_node.as_ref() else {
            return Err(SourceModelFault::UnreadField {
                field: member.name.to_string(),
                node: node.clone(),
            });
        };
        let checked_type = declared_value_type(types, type_node).map_err(|fault| match fault {
            TypeError::Preparation => {
                unreachable!("the ordinary source-model reader has no diagnostic caller")
            }
            TypeError::Unsupported => SourceModelFault::UnreadField {
                field: member.name.to_string(),
                node: node.clone(),
            },
            TypeError::Fault(fault) => SourceModelFault::FieldTypeFault {
                node: node.clone(),
                fault,
            },
        })?;
        if &checked_type != exact_type {
            return Err(SourceModelFault::FieldTypeFault {
                node: node.clone(),
                fault: InternalFault::new("FR-531", "source-object-member-exact-type-agrees"),
            });
        }
        fields.push((member.name.to_string(), Some(exact_type.clone()), presence));
    }
    Ok(fields)
}

/// The source declarations effect frames can name, keyed by their admitted
/// structural node and expressed using the source package's original keys.
fn source_object_declaration_keys(units: &[UnitRows]) -> BTreeMap<CheckedNodeId, DeclarationKey> {
    units
        .iter()
        .flat_map(|unit| {
            unit.objects.iter().zip(&unit.nodes).map(|(object, node)| {
                (
                    node.clone(),
                    DeclarationKey {
                        package: unit.identity.clone(),
                        node: format!("ix://{}/{}", unit.identity, object.name),
                    },
                )
            })
        })
        .collect()
}

/// Read the unique FR-496 row for a source operation and rebuild its checked
/// effect using the same declaration keys as the source model.
#[implements("FR-940-AC-39")]
fn source_operation_effect(
    rows: Option<&[CheckedOperationEffectRow]>,
    document: &str,
    declaring: &CheckedNodeId,
    source_identity: &str,
    operation: &str,
    source_types: &BTreeMap<CheckedNodeId, DeclarationKey>,
) -> Result<OperationEffect, SourceModelFault> {
    let failure = || SourceModelFault::MissingOperationEffect {
        operation: source_identity.to_owned(),
        node: declaring.clone(),
    };
    let named = rows
        .into_iter()
        .flatten()
        .filter(|row| {
            row.document.as_ref() == document
                && row.declaring == *declaring
                && row.operation.as_ref() == operation
        })
        .collect::<Vec<_>>();
    let row = match named.as_slice() {
        [] => return Err(failure()),
        [row] => *row,
        _ => {
            return Err(SourceModelFault::DuplicateOperationEffect {
                operation: source_identity.to_owned(),
                node: declaring.clone(),
            });
        }
    };
    if row.provenance.origin != CheckedOperationEffectOrigin::SourceDeclarationOperationFrame
        || row.provenance.member.as_ref() != source_identity
    {
        return Err(SourceModelFault::MismatchedOperationEffect {
            operation: source_identity.to_owned(),
            node: declaring.clone(),
        });
    }
    let unread = || SourceModelFault::UnreadOperationEffectTarget {
        operation: source_identity.to_owned(),
        node: declaring.clone(),
    };
    let type_key = |node: &CheckedNodeId| source_types.get(node).cloned().ok_or_else(unread);
    let field_key = |node: &CheckedNodeId, field: &str| {
        let owner = type_key(node)?;
        Ok(DeclarationKey {
            package: owner.package,
            node: format!("{}/{}", owner.node, field),
        })
    };
    let mut effect = OperationEffect::default();
    for modification in &row.effect.modifies {
        match modification {
            CheckedFrameModification::Field {
                declaration,
                name,
                scope,
            } => {
                let key = field_key(declaration, name)?;
                match scope {
                    CheckedFieldScope::EveryObject => effect.modifies.push(key),
                    CheckedFieldScope::Receiver => effect.receiver_modifies.push(key),
                }
            }
            CheckedFrameModification::Relationship { .. } => return Err(unread()),
        }
    }
    effect.creates = row
        .effect
        .creates
        .iter()
        .map(type_key)
        .collect::<Result<_, _>>()?;
    effect.deletes = row
        .effect
        .deletes
        .iter()
        .map(type_key)
        .collect::<Result<_, _>>()?;
    for deletion in &row.effect.deletes_scoped {
        match deletion {
            CheckedScopedDeletion::Receiver => effect.deletes_receiver = true,
            CheckedScopedDeletion::Parameter { name } => {
                effect.deletes_arguments.push(name.to_string());
            }
        }
    }
    Ok(effect)
}

/// The parameter a row's member entry states: a data entry's type is the one
/// its type node declares, any other entry is a `Clock` parameter or renders
/// its type. `None` for a type a reader does not rebuild.
///
/// # Errors
///
/// A named fault when the type node breaks an invariant admission established.
#[implements("FR-740-AC-6")]
fn row_parameter(
    types: &TypeReader<'_>,
    parameter: &SelectedSourceObjectMember,
    clock: bool,
) -> Result<Option<SourceRowParameter>, InternalFault> {
    let name = || parameter.name.to_string();
    if let Some(node) = &parameter.type_node {
        return match declared_value_type(types, node) {
            Ok(declared) => Ok(Some(SourceRowParameter::declared(
                name(),
                parameter.optional,
                &declared,
            ))),
            Err(TypeError::Preparation) => {
                unreachable!("the ordinary source-model reader has no diagnostic caller")
            }
            Err(TypeError::Unsupported) => Ok(None),
            Err(TypeError::Fault(fault)) => Err(fault),
        };
    }
    let value_type = if clock {
        Some(ValueTypeRef::Clock)
    } else {
        parameter
            .member_type
            .as_deref()
            .and_then(|rendering| rendered_scalar(rendering, &parameter.collections))
            .map(|element| ValueTypeRef::Resolved(Box::new(element)))
    };
    Ok(value_type
        .zip(multiplicity_of(&parameter.collections))
        .map(|(value_type, multiplicity)| SourceRowParameter {
            name: name(),
            optional: parameter.optional,
            multiplicity,
            value_type,
        }))
}

/// The original checked declaration identity of a source object admitted by
/// its source-object row. The synthetic `source/<package>` identity used for
/// rebuilding the source model is a separate intake identity.
pub(crate) fn source_object_effective_id(source_identity: &str, name: &str) -> EffectiveId {
    let original = filament_checked::key::DeclarationKey {
        package: source_identity.to_owned(),
        node: format!("ix://{source_identity}/{name}"),
    };
    fsl_semantics::model::key::effective_id_of(None, &original)
}

/// The value type a source operation's parameter row renders, for the types
/// a reader rebuilds from a rendering: `Boolean`, `Integer`, `Int[lower,
/// upper]`, `Text[min, max; profile]`, `Decimal[lower, upper; min scale, max
/// scale; rounding]` and the unparameterized native types. The rendering is
/// that of the whole parameter type (FR-531, FR-789): a parameter with one
/// collection layer is wrapped in the layer's kind (`Set<Int[1, 3]>`), which
/// this unwraps to the element type. `None` for any other rendering, which
/// the row does not let a reader rebuild.
#[ix_trace_rs::string_edge]
fn rendered_scalar(
    rendering: &str,
    layers: &[filament_contract_model::SelectedClockCollectionLayer],
) -> Option<ValueType> {
    use filament_exact::{DecimalType, RoundingMode, TextProfile, TextType};
    let rendering = rendering.strip_prefix("resolved:")?;
    let rendering = match layers {
        [] => rendering,
        [layer] => rendering
            .strip_prefix(collection_wrapper(&layer.kind)?)?
            .strip_prefix('<')?
            .strip_suffix('>')?,
        _ => return None,
    };
    let bounds = |text: &str| -> Option<(String, String, Option<String>)> {
        let inner = text.strip_suffix(']')?;
        let (first, rest) = inner.split_once(", ")?;
        match rest.split_once("; ") {
            Some((second, tail)) => {
                Some((first.to_owned(), second.to_owned(), Some(tail.to_owned())))
            }
            None => Some((first.to_owned(), rest.to_owned(), None)),
        }
    };
    let integer = |text: &str| text.parse::<Integer>().ok();
    match rendering {
        "Boolean" => Some(ValueType::Boolean),
        "Integer" => Some(ValueType::Integer),
        "String" => Some(ValueType::String),
        "UUID" => Some(ValueType::Uuid),
        "Timestamp" => Some(ValueType::Timestamp),
        "Bytes" => Some(ValueType::Bytes),
        "JsonObject" => Some(ValueType::JsonObject),
        other => {
            if let Some(rest) = other.strip_prefix("Int[") {
                let (lower, upper, tail) = bounds(rest)?;
                tail.is_none().then_some(())?;
                IntegerInterval::new(integer(&lower)?, integer(&upper)?)
                    .ok()
                    .map(ValueType::Int)
            } else if let Some(rest) = other.strip_prefix("Text[") {
                let (min, max, profile) = bounds(rest)?;
                let profile = match profile?.as_str() {
                    "nfc" => TextProfile::Nfc,
                    "nfd" => TextProfile::Nfd,
                    "nfkc" => TextProfile::Nfkc,
                    "nfkd" => TextProfile::Nfkd,
                    "unicode-scalars" => TextProfile::UnicodeScalars,
                    "binary-utf8" => TextProfile::BinaryUtf8,
                    _ => return None,
                };
                TextType::new(min.parse().ok()?, max.parse().ok()?, profile)
                    .ok()
                    .map(ValueType::Text)
            } else if let Some(rest) = other.strip_prefix("Decimal[") {
                let (lower, upper, tail) = bounds(rest)?;
                let tail = tail?;
                let (scales, rounding) = tail.split_once("; ")?;
                let (min_scale, max_scale) = scales.split_once(", ")?;
                DecimalType::new(
                    integer(&lower)?,
                    integer(&upper)?,
                    min_scale.parse().ok()?,
                    max_scale.parse().ok()?,
                    RoundingMode::from_code(rounding)?,
                )
                .ok()
                .map(ValueType::Decimal)
            } else {
                None
            }
        }
    }
}

impl SourceModel {
    /// The first parameter left out of the source packages whose operation a
    /// `probabilistic` node of `nodes` names: such a node cannot be rebuilt.
    pub fn unread_named(
        &self,
        nodes: &fsl_semantics::check::PackageProbabilistic,
    ) -> Option<&UnreadSourceParameter> {
        self.unread.iter().find(|unread| {
            let names = |declaring: &filament_exact::NodeKey, operation: &str| {
                *declaring == unread.declaring && operation == unread.operation
            };
            nodes
                .random_parameters
                .iter()
                .any(|read| names(&read.declaring, &read.operation))
                || nodes
                    .delays
                    .iter()
                    .any(|read| names(&read.declaring, &read.operation))
                || nodes
                    .rewards
                    .iter()
                    .any(|read| names(&read.declaring, &read.operation))
                || nodes.workloads.iter().any(|read| {
                    read.weights
                        .iter()
                        .any(|weight| names(&weight.declaring, &weight.operation))
                })
        })
    }
}

/// The FR-789 wrapper a collection layer of `kind` renders as.
#[ix_trace_rs::string_edge]
#[doc(hidden)]
pub fn collection_wrapper(kind: &str) -> Option<&'static str> {
    match kind {
        "sequence" => Some("Sequence"),
        "set" => Some("Set"),
        "ordered_set" => Some("OrderedSet"),
        "bag" => Some("Bag"),
        _ => None,
    }
}

/// The multiplicity a parameter row's collection layers spell: one value for
/// no layer, the layer's kind and bounds for one, and `None` for the nested
/// collections and kinds a reader does not rebuild.
#[ix_trace_rs::string_edge]
fn multiplicity_of(
    layers: &[filament_contract_model::SelectedClockCollectionLayer],
) -> Option<fsl_semantics::model::domain_package::Multiplicity> {
    use fsl_semantics::model::domain_package::Multiplicity;
    let layer = match layers {
        [] => {
            return Some(Multiplicity {
                lower: 1,
                upper: Some(1),
                ordered: false,
                unique: true,
            });
        }
        [layer] => layer,
        _ => return None,
    };
    let (ordered, unique) = match &*layer.kind {
        "sequence" => (true, false),
        "set" => (false, true),
        "ordered_set" => (true, true),
        "bag" => (false, false),
        _ => return None,
    };
    let upper = match &*layer.maximum {
        "unbounded" => None,
        maximum => Some(maximum.parse::<u64>().ok()?),
    };
    Some(Multiplicity {
        lower: layer.minimum.parse().ok()?,
        upper,
        ordered,
        unique,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::{CheckedOperationEffect, CheckedOperationEffectProvenance};

    fn declaring() -> CheckedNodeId {
        CheckedNodeId {
            package: "pkg".into(),
            path: vec![filament_contract_model::CheckedNodePathSegment::Name(
                "Call".into(),
            )],
            ordinal: 0,
        }
    }

    fn effect_row() -> CheckedOperationEffectRow {
        CheckedOperationEffectRow {
            document: "source-unit".into(),
            declaring: declaring(),
            operation: "send".into(),
            effect: CheckedOperationEffect {
                modifies: vec![CheckedFrameModification::Field {
                    declaration: declaring(),
                    name: "n".into(),
                    scope: CheckedFieldScope::Receiver,
                }],
                creates: Vec::new(),
                deletes: Vec::new(),
                deletes_scoped: Vec::new(),
            },
            provenance: CheckedOperationEffectProvenance {
                origin: CheckedOperationEffectOrigin::SourceDeclarationOperationFrame,
                member: "Call::send".into(),
            },
        }
    }

    #[test]
    fn source_operation_effect_join_names_missing_and_duplicate_rows() {
        let node = declaring();
        let missing = source_operation_effect(
            None,
            "source-unit",
            &node,
            "Call::send",
            "send",
            &BTreeMap::new(),
        )
        .expect_err("a missing operation effect is refused");
        assert!(matches!(
            missing,
            SourceModelFault::MissingOperationEffect { .. }
        ));
        assert_eq!(
            missing.operation_effect_cause(),
            Some("source-operation-effect-missing")
        );

        let rows = [effect_row(), effect_row()];
        let duplicate = source_operation_effect(
            Some(&rows),
            "source-unit",
            &node,
            "Call::send",
            "send",
            &BTreeMap::new(),
        )
        .expect_err("duplicate operation effects are refused");
        assert!(matches!(
            duplicate,
            SourceModelFault::DuplicateOperationEffect { .. }
        ));
        assert_eq!(
            duplicate.operation_effect_cause(),
            Some("source-operation-effect-duplicate")
        );
    }

    #[test]
    fn source_operation_effect_join_preserves_receiver_field_frames() {
        let node = declaring();
        let rows = [effect_row()];
        let types = BTreeMap::from([(
            node.clone(),
            DeclarationKey {
                package: "source/pkg".into(),
                node: "ix://source/pkg/Call".into(),
            },
        )]);
        let effect = source_operation_effect(
            Some(&rows),
            "source-unit",
            &node,
            "Call::send",
            "send",
            &types,
        )
        .expect("the unique FR-496 effect row rebuilds");
        assert_eq!(
            effect.receiver_modifies,
            [DeclarationKey {
                package: "source/pkg".into(),
                node: "ix://source/pkg/Call/n".into(),
            }]
        );
        assert!(effect.modifies.is_empty());

        let source_package = package_of_source_rows(
            "source/pkg",
            &[SourceRowObject {
                name: "Call".into(),
                abstract_type: false,
                supertypes: Vec::new(),
                fields: Vec::new(),
                operations: vec![SourceRowOperation {
                    name: "send".into(),
                    parameters: Vec::new(),
                    effect: effect.clone(),
                }],
            }],
        );
        let operation = source_package
            .records
            .iter()
            .find_map(|record| match record {
                fsl_semantics::model::domain_package::DomainPackageRecord::OperationMember(
                    operation,
                ) => Some(operation),
                _ => None,
            })
            .expect("the source operation is in the normal package operation table");
        assert_eq!(operation.effect, effect);
    }
}
