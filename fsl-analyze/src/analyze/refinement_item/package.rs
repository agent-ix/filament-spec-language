// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-refinement execution over original admitted package rows.

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::CheckedStepClass;
use filament_contract_model::{CheckedNodeId, RefinementKey, RefinementStepTarget};
use filament_exact::{Bounds, StorageBudget};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::{AnalysisView, BarePackage, RefinementView};
use fsl_replay_base::refinement::package::{prepare_package_history, PreparedPackageHistory};
use ix_trace_rs::implements;

use fsl_replay_base::refinement::package::vocabulary::{
    Expression, Field, Object, OperationTarget, Population, RefinementPackageStep as Step, Target,
};
use fsl_replay_base::refinement::package::vocabulary::{
    OpenArgumentRows, PackageRefinement, PackageRefinementRefusal,
};
use std::cmp::Ordering;
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
struct FieldKeyRef<'a>(&'a DeclarationKey);

impl Ord for FieldKeyRef<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        record_hidden_field_key_comparison();
        self.0.cmp(other.0)
    }
}

impl PartialOrd for FieldKeyRef<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for FieldKeyRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for FieldKeyRef<'_> {}

fn hidden_field_keys<'a>(
    declared_keys: Vec<DeclarationKey>,
    mapped_keys: impl IntoIterator<Item = &'a DeclarationKey>,
) -> Vec<DeclarationKey> {
    let mapped_keys: BTreeSet<_> = mapped_keys.into_iter().map(FieldKeyRef).collect();
    declared_keys
        .into_iter()
        .filter(|key| !mapped_keys.contains(&FieldKeyRef(key)))
        .collect()
}

#[cfg(test)]
thread_local! {
    static HIDDEN_FIELD_KEY_COMPARISONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn record_hidden_field_key_comparison() {
    HIDDEN_FIELD_KEY_COMPARISONS.with(|count| count.set(count.get().saturating_add(1)));
}

#[cfg(not(test))]
#[inline(always)]
fn record_hidden_field_key_comparison() {}

#[implements("FR-630-AC-13")]
fn selected<'a, 'p>(
    package: &'a BarePackage<'p>,
    key: &'a RefinementKey,
) -> Result<(&'a BarePackage<'p>, &'a CheckedNodeId), PackageRefinementRefusal> {
    match key {
        RefinementKey::Local(node) => Ok((package, node)),
        RefinementKey::External(key) => package
            .dependency_views()
            .iter()
            .find(|owner| {
                owner.package().name() == key.package.as_ref()
                    && owner.package().term(&key.node).is_some()
            })
            .map(|owner| (owner, &key.node))
            .ok_or(PackageRefinementRefusal::Unsupported(
                "external abstract owner",
            )),
    }
}

fn object_key(
    package: &BarePackage<'_>,
    node: &CheckedNodeId,
) -> Result<DeclarationKey, PackageRefinementRefusal> {
    package
        .object_declaration_key(node)
        .ok_or(PackageRefinementRefusal::Unsupported(
            "selected object identity",
        ))
}

fn operation<'a>(
    package: &BarePackage<'_>,
    input: &'a PackageModelInput<'_>,
    node: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<&'a fsl_semantics::model::domain_package::OperationMemberRecord, PackageRefinementRefusal>
{
    let unsupported = || PackageRefinementRefusal::Unsupported("selected operation declaration");
    let (context, name) = package
        .operation_anchor(node, bounds, storage)
        .map_err(|stop| PackageRefinementRefusal::Preparation(Box::new(stop.into())))?
        .ok_or_else(unsupported)?;
    let owner = object_key(package, context)?;
    input
        .refinement_model()
        .operation_declaration(&owner, &name)
        .ok_or_else(unsupported)
}

#[implements("FR-630-AC-13")]
fn source_operation<'a>(
    view: RefinementView<'_>,
    package: &BarePackage<'_>,
    input: &'a PackageModelInput<'_>,
    row: &filament_contract_model::RefinementStep,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<&'a fsl_semantics::model::domain_package::OperationMemberRecord, PackageRefinementRefusal>
{
    let unsupported =
        || PackageRefinementRefusal::Unsupported("selected operation class declaration");
    let node = row.source_node.as_ref().ok_or_else(unsupported)?;
    let Some(catalog) = view.class_catalog() else {
        return operation(package, input, node, bounds, storage);
    };
    if !catalog.concrete.iter().any(|entry| {
        matches!(entry,
        filament_contract_model::RefinementConcreteClass::Declared { class, node: declared, .. }
            if class == &row.source_class && declared == node)
    }) {
        return Err(unsupported());
    }
    let owner = object_key(package, node)?;
    let (_, name) = row.source_class.rsplit_once("::").ok_or_else(unsupported)?;
    input
        .refinement_model()
        .operation_declaration(&owner, name)
        .ok_or_else(unsupported)
}

fn read_populations(
    view: RefinementView<'_>,
    package: &BarePackage<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Population>, PackageRefinementRefusal> {
    let unsupported = PackageRefinementRefusal::Unsupported;
    let mut populations = Vec::new();
    for row in view.populations() {
        let (abstract_owner, abstract_node) = selected(package, &row.r#abstract)?;
        let abstract_key = abstract_owner
            .node_key(abstract_node, bounds, storage)
            .map_err(|stop| PackageRefinementRefusal::Preparation(Box::new(stop.into())))?
            .ok_or_else(|| unsupported("abstract population identity"))?;
        let concrete_key = package
            .node_key(&row.concrete, bounds, storage)
            .map_err(|stop| PackageRefinementRefusal::Preparation(Box::new(stop.into())))?
            .ok_or_else(|| unsupported("concrete population identity"))?;
        let (abstract_population, _) = abstract_owner
            .population_types(&abstract_key)
            .ok_or_else(|| unsupported("abstract population identity"))?;
        let (concrete_population, _) = package
            .population_types(&concrete_key)
            .ok_or_else(|| unsupported("concrete population identity"))?;
        populations.push(Population {
            abstract_population: abstract_population.clone(),
            concrete_population: concrete_population.clone(),
            order_key: abstract_key,
        });
    }
    Ok(populations)
}

/// Read original mapping rows, retaining actual model keys and byte expressions.
///
/// # Errors
/// Names unsupported row forms, unavailable original identities or projection failures.
#[implements("FR-940-AC-54")]
#[implements("FR-630-AC-13")]
#[implements("FR-940-AC-81", "FR-137-AC-1")]
pub fn read_package_refinement<'a>(
    view: RefinementView<'a>,
    package: &BarePackage<'_>,
    input: &'a PackageModelInput<'_>,
    open_arguments: OpenArgumentRows,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<PackageRefinement<'a>, PackageRefinementRefusal> {
    let unsupported = |fact| PackageRefinementRefusal::Unsupported(fact);
    let region = view
        .declaration_region()
        .ok_or_else(|| unsupported("refinement declaration source"))?;
    let world = input.refinement_world();
    let PreparedPackageHistory {
        histories,
        fields,
        steps: prepared_steps,
    } = prepare_package_history(view, package, input, bounds, storage)?;
    let mut prepared_fields = fields.into_iter();
    let mut prepared_steps = prepared_steps.into_iter();
    let populations = read_populations(view, package, bounds, storage)?;
    let mut objects = Vec::new();
    for row in view.objects() {
        let (abstract_owner, abstract_node) = selected(package, &row.abstract_type)?;
        let abstract_type = object_key(abstract_owner, abstract_node)?;
        let concrete_type = object_key(package, &row.concrete_type)?;
        let declared = abstract_owner
            .package()
            .model_object_fields(abstract_node)
            .map_err(|_| unsupported("abstract field declarations"))?;
        let identity_key = |field: &filament_contract_model::CheckedModelField|
             -> Result<DeclarationKey, PackageRefinementRefusal> {
                // FSpec's model field key is its declaring object key with
                // the field name appended (FR-106). The admitted model field
                // table supplies both facts; exact-field rows in
                // `identities.json` describe record value types instead.
                let owner = object_key(abstract_owner, field.declaring_node_id())?;
                Ok(DeclarationKey {
                    package: owner.package,
                    node: format!("{}/{}", owner.node, field.name()),
                })
            };
        let declared_keys = declared
            .fields()
            .iter()
            .map(identity_key)
            .collect::<Result<Vec<_>, _>>()?;
        let mut fields = Vec::new();
        for field in &row.fields {
            let admitted = declared
                .field(field.name.as_ref())
                .ok_or_else(|| unsupported("abstract field identity"))?;
            let key = identity_key(admitted)?;
            fields.push(Field {
                key,
                expression: Expression {
                    world,
                    projection: if histories.is_empty() {
                        package.project_refinement_row(
                            &field.expression,
                            region,
                            world,
                            bounds,
                            storage,
                        )?
                    } else {
                        prepared_fields
                            .next()
                            .ok_or_else(|| unsupported("history refinement field projection"))?
                    },
                },
            });
        }
        let hidden = hidden_field_keys(declared_keys, fields.iter().map(|field| &field.key));
        objects.push(Object {
            abstract_type,
            concrete_type,
            fields,
            hidden,
        });
    }
    let (concrete_protocol, concrete_protocol_name) =
        concrete_clause(package, view, bounds, storage)?.unzip();
    let mut steps = Vec::new();
    for (ordinal, row) in view.steps().iter().enumerate() {
        let (step_region, receiver_projection) = if histories.is_empty() {
            (
                view.step_region(ordinal)
                    .ok_or_else(|| unsupported("authored step source"))?,
                None,
            )
        } else {
            prepared_steps
                .next()
                .ok_or_else(|| unsupported("prepared refinement step"))?
        };
        let concrete = match &row.source_node {
            Some(node)
                if matches!(
                    view.package().node_kind(node),
                    Some(filament_contract_model::CheckedNodeKind::Protocol(_))
                ) =>
            {
                None
            }
            None if row.source_class.starts_with("memory ") => None,
            _ => Some(source_operation(
                view, package, input, row, bounds, storage,
            )?),
        };
        let target = match &row.target {
            RefinementStepTarget::Operation {
                operation: target,
                target_type,
                receiver,
                arguments,
            } => {
                let (operation_owner, operation_node) = selected(package, target)?;
                let abstract_operation =
                    operation(operation_owner, input, operation_node, bounds, storage)?;
                let (type_owner, type_node) = selected(package, target_type)?;
                let target_type = object_key(type_owner, type_node)?;
                if arguments.len() != abstract_operation.parameters.len() {
                    return Err(unsupported("step argument arity"));
                }
                let arguments = arguments
                    .iter()
                    .zip(&abstract_operation.parameters)
                    .map(|(argument, _)| match argument {
                        filament_contract_model::RefinementStepArgument::Term(term) => {
                            Ok(Some(Expression {
                                world,
                                projection: package.project_refinement_step_argument(
                                    term,
                                    receiver,
                                    step_region,
                                    world,
                                    bounds,
                                    storage,
                                )?,
                            }))
                        }
                        filament_contract_model::RefinementStepArgument::Open(_)
                            if open_arguments == OpenArgumentRows::Admit =>
                        {
                            Ok(None)
                        }
                        filament_contract_model::RefinementStepArgument::Open(_) => {
                            Err(unsupported("open step arguments"))
                        }
                    })
                    .collect::<Result<Vec<_>, PackageRefinementRefusal>>()?;
                Target::Operation(Box::new(OperationTarget {
                    key: abstract_operation.key.clone(),
                    target_type,
                    receiver: Expression {
                        world,
                        projection: if histories.is_empty() {
                            package.project_refinement_row(
                                receiver,
                                step_region,
                                world,
                                bounds,
                                storage,
                            )?
                        } else {
                            receiver_projection.ok_or_else(|| {
                                unsupported("history refinement receiver projection")
                            })?
                        },
                    },
                    arguments,
                    binds_result: concrete.is_some_and(|op| op.result.is_some())
                        && abstract_operation.result.is_some(),
                }))
            }
            RefinementStepTarget::Stutter => Target::Stutter,
            RefinementStepTarget::Any => Target::Any,
            RefinementStepTarget::ProtocolStep {
                class,
                node,
                arguments,
            } => {
                let node_key = node
                    .as_ref()
                    .ok_or_else(|| unsupported("abstract protocol node"))?;
                let (owner, node_key) = selected(package, node_key)?;
                if owner.package().term(node_key).is_none() {
                    return Err(unsupported("abstract protocol node"));
                }
                let (protocol, node) = class
                    .split_once("::")
                    .filter(|(protocol, _)| !protocol.contains(' '))
                    .ok_or_else(|| unsupported("abstract protocol class"))?;
                let arguments = arguments
                    .iter()
                    .map(|argument| match argument {
                        filament_contract_model::RefinementStepArgument::Term(term) => {
                            Ok(Some(Expression {
                                world,
                                projection: package.project_refinement_row(
                                    term,
                                    step_region,
                                    world,
                                    bounds,
                                    storage,
                                )?,
                            }))
                        }
                        filament_contract_model::RefinementStepArgument::Open(_)
                            if open_arguments == OpenArgumentRows::Admit =>
                        {
                            Ok(None)
                        }
                        filament_contract_model::RefinementStepArgument::Open(_) => {
                            Err(unsupported("open step arguments"))
                        }
                    })
                    .collect::<Result<Vec<_>, PackageRefinementRefusal>>()?;
                Target::ProtocolNode {
                    protocol: protocol.to_owned(),
                    node: node.replace("::", "/"),
                    arguments,
                }
            }
        };
        steps.push(Step {
            class: concrete.map(|op| CheckedStepClass::Operation(op.key.clone())),
            target,
            source_class: &row.source_class,
            source_node: row.source_node.as_ref(),
        });
    }
    let (concrete_model, abstract_model) = populations
        .first()
        .map(|row| {
            (
                row.concrete_population.package.clone(),
                row.abstract_population.package.clone(),
            )
        })
        .or_else(|| {
            objects.first().map(|row| {
                (
                    row.concrete_type.package.clone(),
                    row.abstract_type.package.clone(),
                )
            })
        })
        .ok_or_else(|| unsupported("empty mapping subjects"))?;
    let occurrences = view
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == *view.node())
        .map(|node| node.occurrences.as_slice())
        .ok_or_else(|| unsupported("refinement occurrences"))?;
    let abstract_side = match view.protocol() {
        None => fsl_semantics::check::AbstractSide::Model,
        Some(key) => {
            let (owner, node) = selected(package, key)?;
            let declaration = owner
                .package()
                .resolved_graph()
                .nodes
                .iter()
                .find(|candidate| candidate.node_id == *node)
                .and_then(|candidate| candidate.declaration.as_ref())
                .and_then(|declaration| declaration.qualified_name.last())
                .ok_or_else(|| unsupported("abstract protocol declaration"))?;
            fsl_semantics::check::AbstractSide::Protocol {
                clause: declaration.to_string(),
                dependency: None,
            }
        }
    };
    let concrete_fairness = view
        .assume()
        .iter()
        .map(|row| {
            fairness(
                package,
                input,
                &row.operation,
                row.kind,
                row.granularity,
                bounds,
                storage,
            )
        })
        .collect::<Result<_, _>>()?;
    let abstract_fairness = view
        .ensure()
        .iter()
        .map(|row| {
            let (owner, node) = selected(package, &row.operation)?;
            fairness(
                owner,
                input,
                node,
                row.kind,
                row.granularity,
                bounds,
                storage,
            )
        })
        .collect::<Result<_, _>>()?;
    Ok(PackageRefinement {
        histories,
        name: view.name(),
        concrete_model,
        concrete_protocol,
        concrete_protocol_name,
        concrete_fairness,
        abstract_fairness,
        abstract_model,
        populations,
        objects,
        steps,
        occurrences,
        abstract_side,
        protocol: view.protocol(),
        internal_classes: view.abstract_internal(),
        class_catalog: view.class_catalog(),
    })
}

#[implements("FR-137-AC-1")]
fn fairness(
    owner: &BarePackage<'_>,
    input: &PackageModelInput<'_>,
    node: &CheckedNodeId,
    kind: filament_contract_model::RefinementFairnessKind,
    granularity: filament_contract_model::RefinementGranularity,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_semantic_value::fairness::FairnessConstraint, PackageRefinementRefusal> {
    use filament_contract_model::{RefinementFairnessKind, RefinementGranularity};
    use filament_semantic_value::fairness::{
        FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
    };
    let unsupported = || PackageRefinementRefusal::Unsupported("fairness operation identity");
    let (context, name) = owner
        .operation_anchor(node, bounds, storage)
        .map_err(|stop| PackageRefinementRefusal::Preparation(Box::new(stop.into())))?
        .ok_or_else(unsupported)?;
    let declaring = input
        .refinement_model()
        .type_identity(&object_key(owner, context)?)
        .ok_or_else(unsupported)?;
    Ok(FairnessConstraint::new(
        match kind {
            RefinementFairnessKind::Weak => FairnessKind::Weak,
            RefinementFairnessKind::Strong => FairnessKind::Strong,
        },
        FairnessOperation::new(declaring, name.to_string()),
        match granularity {
            RefinementGranularity::Whole => FairnessGranularity::Whole,
            RefinementGranularity::Each => FairnessGranularity::Each,
        },
    ))
}

/// Resolve the selected clause once and require every declared protocol
/// source node to belong to its admitted control, channel or role topology.
#[implements("FR-940-AC-81", "FR-214-AC-8")]
fn concrete_clause(
    package: &BarePackage<'_>,
    view: RefinementView<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(filament_exact::NodeKey, String)>, PackageRefinementRefusal> {
    let mut protocol_rows = view
        .steps()
        .iter()
        .filter_map(|row| {
            let node = row.source_node.as_ref()?;
            matches!(
                view.package().node_kind(node),
                Some(filament_contract_model::CheckedNodeKind::Protocol(_))
            )
            .then_some(node)
        })
        .peekable();
    let Some(&member) = protocol_rows.peek() else {
        return Ok(None);
    };
    use filament_contract_model::{CheckedNodeKind, ProtocolForm};
    let missing = || PackageRefinementRefusal::Unsupported("concrete protocol declaration");
    let graph = package.package();
    let nodes = &graph.resolved_graph().nodes;
    let path = &nodes
        .iter()
        .find(|n| &n.node_id == member)
        .and_then(|node| node.declaration.as_ref())
        .ok_or_else(missing)?
        .qualified_name;
    let (_, owner) = nodes
        .iter()
        .filter_map(|node| {
            if graph.node_kind(&node.node_id)
                != Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause))
            {
                return None;
            }
            let prefix = &node.declaration.as_ref()?.qualified_name;
            path.starts_with(prefix)
                .then_some((prefix.len(), &node.node_id))
        })
        .max_by_key(|(length, _)| *length)
        .ok_or_else(missing)?;
    let form = package.protocol_execution(owner).map_err(|_| missing())?;
    let protocol = &form.protocol;
    let members: BTreeSet<_> = protocol
        .controls()
        .iter()
        .chain(protocol.channels())
        .chain(protocol.roles())
        .chain(protocol.compensations())
        .copied()
        .chain([protocol.clause(), protocol.finish()])
        .collect();
    if protocol_rows.any(|node| !members.contains(node)) {
        return Err(PackageRefinementRefusal::Unsupported(
            "different concrete protocol clauses",
        ));
    }
    Ok(Some((
        package
            .node_key(protocol.clause(), bounds, storage)
            .map_err(|stop| PackageRefinementRefusal::Preparation(Box::new(stop.into())))?
            .ok_or_else(missing)?,
        form.name,
    )))
}
