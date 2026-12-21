// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-375: a refinement's typed V2 body, written from the checker's
//! rows keyed to node keys. The checker decides whether the refinement has a
//! node and keys it; the writer orders the rows canonically and spells them
//! in the Contract IR's terms.

use crate::wire_id::{declared_id, structural_id};
use filament_checked::model::refinement::{CheckedRefinement, RefinementEmissionFailure};
use filament_contract_model::{
    CheckedArtifactRef, CheckedJson, CheckedTerm, LiteralKind, RefinementAbstractClass,
    RefinementAssume, RefinementClassCatalog, RefinementConcreteClass, RefinementDrain,
    RefinementEnsure, RefinementFairnessKind, RefinementField, RefinementGranularity,
    RefinementHistory, RefinementHistoryUpdate, RefinementKey, RefinementMemoryClass,
    RefinementMemoryModel, RefinementObject, RefinementOpen, RefinementPackageNodeKey,
    RefinementPopulation, RefinementStep, RefinementStepArgument, RefinementStepTarget,
    RefinementTsoModel,
};
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::memory::MemoryModelName;
use fsl_semantics::check::{
    quantity_spelling, AbstractSide, KeyedCatalogClass, KeyedClassCatalog, KeyedFairnessRow,
    KeyedHistoryRow, KeyedMemoryClass, KeyedObjectRow, KeyedPopulationRow, KeyedStepTarget,
    LeafTerm, LiteralValue, NodeRef,
};
use fsl_semantics::source::RefinementFacts;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use fsl_package_base::EmitRefusal;

/// A refinement's typed V2 node: its key, its body, its dependencies, the
/// source row of each step and whether it is proof-eligible.
#[derive(Debug)]
pub(crate) struct RefinementNode {
    /// The refinement's structural node key.
    pub(crate) identity: NodeKey,
    /// The FR-375 body.
    pub(crate) body: CheckedTerm,
    /// Every local node the body names, ascending by structural id.
    pub(crate) dependencies: Vec<NodeKey>,
    /// For each `steps` entry in body order, its source row's position among
    /// the authored step rows.
    pub(crate) step_sources: Vec<usize>,
    /// Whether S5 states step-simulation obligations for the refinement.
    pub(crate) proof_eligible: bool,
}

/// The typed V2 body and key of `refinement` (FSpec FR-375): its `abstract`
/// root, a protocol subject's `protocol` clause and internal list, its keyed
/// rows and its lowered class catalog. `facts` holds the authored step rows
/// in declaration order, so `step_sources` names entry `i`'s own position,
/// `i`.
///
/// # Errors
///
/// [`fsl_package_base::EmitRefusal::RefinementSubjectNotEmitted`] when a subject or the keyed
/// rows are missing, [`fsl_package_base::EmitRefusal::LiteralEncoding`] for a row literal with
/// no checked JSON value and [`fsl_package_base::EmitRefusal::RefinementIdentityEncoding`] for
/// any other row term or identity with no V2 spelling.
pub(crate) fn refinement_body(
    refinement: &CheckedRefinement,
    facts: &RefinementFacts,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<RefinementNode, EmitRefusal> {
    let (Some(abstract_subject), Some(_)) =
        (refinement.abstract_subject(), refinement.concrete_subject())
    else {
        return Err(fsl_package_base::EmitRefusal::RefinementSubjectNotEmitted);
    };
    let rows = facts
        .row_keys()
        .ok_or(fsl_package_base::EmitRefusal::RefinementSubjectNotEmitted)?;
    let local = |key: &NodeKey| RefinementKey::Local(structural_id(key));
    let selected = |key: &NodeKey, package: Option<&String>| match package {
        Some(package) => RefinementKey::External(RefinementPackageNodeKey {
            package: package.clone().into_boxed_str(),
            node: structural_id(key),
        }),
        None => local(key),
    };
    let protocol_package = match facts.abstract_side() {
        AbstractSide::Protocol {
            dependency: Some(dependency),
            ..
        } => Some(dependency.as_str().to_owned()),
        AbstractSide::Protocol {
            dependency: None, ..
        }
        | AbstractSide::Model => None,
    };
    let abstract_key = facts
        .abstract_external_subject_node()
        .map(|node| selected(node, protocol_package.as_ref()))
        .unwrap_or_else(|| local(abstract_subject));
    let arguments = |arguments: &[Option<LeafTerm>]| {
        arguments
            .iter()
            .map(|argument| match argument {
                Some(leaf) => Ok(RefinementStepArgument::Term(Box::new(leaf_checked_term(
                    leaf, bounds, storage,
                )?))),
                None => Ok(RefinementStepArgument::Open(RefinementOpen {
                    term: "open".into(),
                })),
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()
    };
    let mut keyed_populations: Vec<&KeyedPopulationRow> = rows.populations.iter().collect();
    keyed_populations
        .sort_by(|left, right| left.abstract_population.cmp(&right.abstract_population));
    let populations = keyed_populations
        .into_iter()
        .map(|row| RefinementPopulation {
            r#abstract: local(&row.abstract_population),
            concrete: structural_id(&row.concrete_population),
        })
        .collect();
    let mut keyed_objects: Vec<&KeyedObjectRow> = rows.objects.iter().collect();
    keyed_objects.sort_by(|left, right| left.abstract_type.cmp(&right.abstract_type));
    let objects = keyed_objects
        .into_iter()
        .map(|row| {
            let mut fields = row
                .fields
                .iter()
                .map(|(name, expression)| {
                    Ok(RefinementField {
                        name: name.as_str().into(),
                        expression: leaf_checked_term(expression, bounds, storage)?,
                    })
                })
                .collect::<Result<Vec<_>, EmitRefusal>>()?;
            fields.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
            Ok(RefinementObject {
                abstract_type: local(&row.abstract_type),
                concrete_type: structural_id(&row.concrete_type),
                fields,
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let mut keyed_histories: Vec<&KeyedHistoryRow> = rows.histories.iter().collect();
    keyed_histories.sort_by(|left, right| {
        left.concrete_type
            .cmp(&right.concrete_type)
            .then_with(|| left.name.as_bytes().cmp(right.name.as_bytes()))
    });
    let histories = keyed_histories
        .into_iter()
        .map(|row| {
            let mut updates = row
                .updates
                .iter()
                .map(|(operation, expression)| {
                    Ok(RefinementHistoryUpdate {
                        operation: structural_id(operation),
                        expression: leaf_checked_term(expression, bounds, storage)?,
                    })
                })
                .collect::<Result<Vec<_>, EmitRefusal>>()?;
            updates.sort_by(|left, right| left.operation.cmp(&right.operation));
            Ok(RefinementHistory {
                concrete_type: structural_id(&row.concrete_type),
                name: row.name.as_str().into(),
                type_id: structural_id(&row.type_node),
                initial: leaf_checked_term(&row.initial, bounds, storage)?,
                updates,
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let mut steps = Vec::with_capacity(rows.steps.len());
    let mut step_sources = Vec::with_capacity(rows.steps.len());
    for row in &rows.steps {
        let target = match &row.target {
            KeyedStepTarget::Operation {
                operation,
                target_type,
                receiver,
                arguments: written,
            } => RefinementStepTarget::Operation {
                operation: local(operation),
                target_type: local(target_type),
                receiver: Box::new(leaf_checked_term(receiver, bounds, storage)?),
                arguments: arguments(written)?,
            },
            KeyedStepTarget::ProtocolStep {
                class,
                node,
                arguments: written,
            } => RefinementStepTarget::ProtocolStep {
                class: class.as_str().into(),
                node: node.as_ref().map(local),
                arguments: arguments(written)?,
            },
            KeyedStepTarget::Stutter => RefinementStepTarget::Stutter,
            KeyedStepTarget::Any => RefinementStepTarget::Any,
        };
        steps.push(RefinementStep {
            source_class: row.source_class.as_str().into(),
            source_node: row.source_node.as_ref().map(structural_id),
            target,
        });
        step_sources.push(row.source);
    }
    let assume = fairness(&rows.assume)
        .into_iter()
        .map(|(operation, kind, granularity)| RefinementAssume {
            operation: structural_id(operation),
            kind,
            granularity,
        })
        .collect();
    let ensure = fairness(&rows.ensure)
        .into_iter()
        .map(|(operation, kind, granularity)| RefinementEnsure {
            operation: local(operation),
            kind,
            granularity,
        })
        .collect();
    let class_catalog = facts.class_catalog_keys();
    let body = CheckedTerm::Refinement {
        name: refinement.name().into(),
        abstract_key: Box::new(abstract_key),
        profile: CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: facts.profile().selection.identity.as_str().into(),
        },
        populations,
        objects,
        steps,
        histories,
        assume,
        ensure,
        protocol: refinement
            .abstract_protocol()
            .map(|clause| Box::new(selected(clause, protocol_package.as_ref()))),
        abstract_internal: (!facts.abstract_internal().is_empty()).then(|| {
            facts
                .abstract_internal()
                .iter()
                .map(|class| class.spelling().into())
                .collect()
        }),
        class_catalog: class_catalog.map(wire_class_catalog),
    };
    // The checker keys the node only when every term above has a spelling.
    let identity = refinement
        .identity()
        .ok_or(match refinement.emission().err() {
            Some(RefinementEmissionFailure::MissingSubject)
            | Some(RefinementEmissionFailure::MissingRows) => {
                fsl_package_base::EmitRefusal::RefinementSubjectNotEmitted
            }
            _ => fsl_package_base::EmitRefusal::RefinementIdentityEncoding,
        })?
        .clone();
    let protocol_is_external = matches!(
        facts.abstract_side(),
        AbstractSide::Protocol {
            dependency: Some(_),
            ..
        }
    );
    let mut dependencies: Vec<&NodeKey> = facts
        .abstract_external_subject_node()
        .is_none()
        .then_some(abstract_subject)
        .into_iter()
        .chain(
            refinement
                .abstract_protocol()
                .filter(|_| !protocol_is_external),
        )
        .chain(
            class_catalog
                .into_iter()
                .flat_map(KeyedClassCatalog::node_keys),
        )
        .chain(rows.node_keys())
        .collect();
    dependencies.sort();
    dependencies.dedup();
    Ok(RefinementNode {
        identity,
        body,
        dependencies: dependencies.into_iter().cloned().collect(),
        step_sources,
        proof_eligible: facts.proof_eligible(),
    })
}

/// A side's fairness rows in the order the body lists them.
fn fairness(
    rows: &[KeyedFairnessRow],
) -> Vec<(&NodeKey, RefinementFairnessKind, RefinementGranularity)> {
    let mut rows: Vec<_> = rows
        .iter()
        .map(|row| {
            (
                &row.operation,
                wire_fairness_kind(row.kind),
                wire_granularity(row.granularity),
            )
        })
        .collect();
    rows.sort_by(|left, right| {
        (left.0, fairness_label(left.1), granularity_label(left.2)).cmp(&(
            right.0,
            fairness_label(right.1),
            granularity_label(right.2),
        ))
    });
    rows
}

/// FSpec FR-375's `class_catalog` member: each declared class's node and
/// binder types as local node references, or a selected-package reference
/// for a dependency-owned abstract class node, and each memory class as its
/// closed memory entry.
fn wire_class_catalog(catalog: &KeyedClassCatalog) -> RefinementClassCatalog {
    let memory = |class: KeyedMemoryClass| match class {
        KeyedMemoryClass::Drain(model) => RefinementMemoryClass::Drain {
            memory_model: match model {
                MemoryModelName::Sc => RefinementMemoryModel::Sc,
                MemoryModelName::Tso => RefinementMemoryModel::Tso,
                MemoryModelName::Ra => RefinementMemoryModel::Ra,
            },
            drain: RefinementDrain::StoreBufferFlush,
        },
        KeyedMemoryClass::Flush => RefinementMemoryClass::Flush {
            memory_model: RefinementTsoModel::Tso,
        },
    };
    let selected = |node: &NodeKey, dependency: Option<&String>| match dependency {
        Some(package) => RefinementKey::External(RefinementPackageNodeKey {
            package: package.clone().into_boxed_str(),
            node: structural_id(node),
        }),
        None => RefinementKey::Local(structural_id(node)),
    };
    RefinementClassCatalog {
        concrete: catalog
            .concrete()
            .iter()
            .map(|class| match class {
                KeyedCatalogClass::Declared {
                    class,
                    node,
                    binder_types,
                    ..
                } => RefinementConcreteClass::Declared {
                    class: class.as_str().into(),
                    node: structural_id(node),
                    binder_types: binder_types.iter().map(structural_id).collect(),
                },
                KeyedCatalogClass::Memory(class) => RefinementConcreteClass::Memory(memory(*class)),
            })
            .collect(),
        r#abstract: catalog
            .abstract_side()
            .iter()
            .map(|class| match class {
                KeyedCatalogClass::Declared {
                    class,
                    node,
                    binder_types,
                    dependency,
                } => RefinementAbstractClass::Declared {
                    class: class.as_str().into(),
                    node: selected(node, dependency.as_ref()),
                    binder_types: binder_types
                        .iter()
                        .map(|key| selected(key, dependency.as_ref()))
                        .collect(),
                },
                KeyedCatalogClass::Memory(class) => RefinementAbstractClass::Memory(memory(*class)),
            })
            .collect(),
    }
}

fn wire_fairness_kind(kind: FairnessKind) -> RefinementFairnessKind {
    match kind {
        FairnessKind::Weak => RefinementFairnessKind::Weak,
        FairnessKind::Strong => RefinementFairnessKind::Strong,
    }
}

fn wire_granularity(granularity: FairnessGranularity) -> RefinementGranularity {
    match granularity {
        FairnessGranularity::Each => RefinementGranularity::Each,
        FairnessGranularity::Whole => RefinementGranularity::Whole,
    }
}

/// The wire spelling a fairness row orders by after its operation.
fn fairness_label(kind: RefinementFairnessKind) -> &'static str {
    match kind {
        RefinementFairnessKind::Weak => "weak",
        RefinementFairnessKind::Strong => "strong",
    }
}

/// The wire spelling a fairness row orders by after its kind.
fn granularity_label(granularity: RefinementGranularity) -> &'static str {
    match granularity {
        RefinementGranularity::Each => "each",
        RefinementGranularity::Whole => "whole",
    }
}

/// A leaf's typed V2 term, built from its structural node references and
/// literal spelling (FSpec FR-322 "Scalar literal values").
#[implements("FSpec-FR-322-AC-36")]
fn leaf_checked_term(
    leaf: &LeafTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    let admitted = |node: &NodeRef| {
        node.admitted()
            .map(structural_id)
            .ok_or(fsl_package_base::EmitRefusal::RefinementIdentityEncoding)
    };
    let spelled = |value: &filament_exact::Rational| -> Result<String, Stop> {
        let numerator = value.numerator().to_decimal_text(bounds, storage)?;
        if value.is_integer() {
            return Ok(numerator.as_str().into());
        }
        let denominator = value.denominator().to_decimal_text(bounds, storage)?;
        Ok(format!("{}/{}", numerator.as_str(), denominator.as_str()))
    };
    let term = match leaf {
        LeafTerm::Literal { ty, value } => {
            let (kind, value): (&str, Value) = match value {
                LiteralValue::Boolean(value) => ("boolean", json!(value)),
                LiteralValue::Integer(value) => (
                    "integer",
                    json!(value.to_decimal_text(bounds, storage)?.as_str()),
                ),
                LiteralValue::Count(value) => ("integer", json!(value)),
                LiteralValue::Rational(value) => ("rational", json!(spelled(value)?)),
                LiteralValue::Decimal(value) => ("decimal", json!(value)),
                LiteralValue::Float32Bits(value) => ("float32_bits", json!(format!("{value:08x}"))),
                LiteralValue::Float64Bits(value) => {
                    ("float64_bits", json!(format!("{value:016x}")))
                }
                LiteralValue::Quantity(value) => ("quantity", json!(spelled(value)?)),
                LiteralValue::ClockBound(value) => (
                    "quantity",
                    json!(quantity_spelling(value, bounds, storage)?),
                ),
                LiteralValue::Text(value) => ("text", json!(value)),
                LiteralValue::String(value) => ("string", json!(value)),
                LiteralValue::Reference(value) => ("reference", json!(value)),
                LiteralValue::Uuid(value) => ("uuid", json!(value.to_string())),
                LiteralValue::Timestamp(value) => ("timestamp", json!(value.to_string())),
                LiteralValue::Bytes(value) => ("bytes", json!(value)),
                LiteralValue::JsonObject(value) => ("json_object", json!(value)),
                LiteralValue::None => ("none", Value::Null),
                LiteralValue::Enum(case) => ("enum", json!(case)),
            };
            let type_id = admitted(ty)?;
            let value_kind = LiteralKind::from_wire(kind)
                .ok_or(fsl_package_base::EmitRefusal::RefinementIdentityEncoding)?;
            let value = CheckedJson::from_serializable(&value)
                .map_err(|_| fsl_package_base::EmitRefusal::LiteralEncoding)?;
            CheckedTerm::Literal {
                type_id,
                value_kind,
                value,
            }
        }
        LeafTerm::Reference { target } => CheckedTerm::Reference {
            target: admitted(target)?,
        },
        LeafTerm::DependencyReference { node } => {
            // FR-322 "Dependency references": a declared node, string path.
            let node = node
                .admitted()
                .and_then(|key| declared_id(key).ok())
                .ok_or(fsl_package_base::EmitRefusal::RefinementIdentityEncoding)?;
            CheckedTerm::DependencyReference {
                package: node.package.as_ref().into(),
                node,
            }
        }
    };
    // The terms are built directly: `CheckedNodeId` reads its raw JSON text,
    // which the derived `CheckedTerm` reader cannot buffer.
    Ok(term)
}

#[cfg(test)]
#[path = "refinement_body/tests.rs"]
mod tests;
