// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-refinement execution over original admitted package rows.

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::CheckedStepClass;
use filament_contract_model::{CheckedNodeId, RefinementKey, RefinementStepTarget};
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_foundation::exec::Exec;
use fsl_package_read::bare::BarePackage;
use fsl_package_read::refinement_view::RefinementView;
use fsl_replay_base::refinement::package::history::{
    prepare_package_history, PreparedPackageHistory,
};
use fsl_semantics::check::AbstractSide;
use ix_trace_rs::implements;

#[cfg(test)]
use super::read::vocabulary::RefinementRead;
use std::cmp::Ordering;
use std::collections::BTreeSet;

pub(super) use fsl_replay_base::refinement::package::vocabulary;
pub use vocabulary::{
    Expression, Field, Object, OpenArgumentRows, OperationTarget, PackageRefinement,
    PackageRefinementRefusal, Population, RefinementPackageStep, Target,
};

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

#[cfg(test)]
fn reset_hidden_field_key_comparisons() {
    HIDDEN_FIELD_KEY_COMPARISONS.with(|count| count.set(0));
}

#[cfg(test)]
fn hidden_field_key_comparisons() -> usize {
    HIDDEN_FIELD_KEY_COMPARISONS.with(std::cell::Cell::get)
}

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

/// A kernel stop of the read, carried as the preparation stop it is.
fn stopped(stop: filament_exact::Stop) -> PackageRefinementRefusal {
    fsl_package_read::input_preparation::InputPreparationFailure::from(stop).into()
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
    exec: &Exec<'_>,
) -> Result<&'a fsl_semantics::model::domain_package::OperationMemberRecord, PackageRefinementRefusal>
{
    let unsupported = || PackageRefinementRefusal::Unsupported("selected operation declaration");
    let (context, name) = package
        .operation_anchor(node, exec.bounds(), exec.storage().budget())
        .map_err(stopped)?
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
    exec: &Exec<'_>,
) -> Result<&'a fsl_semantics::model::domain_package::OperationMemberRecord, PackageRefinementRefusal>
{
    let unsupported =
        || PackageRefinementRefusal::Unsupported("selected operation class declaration");
    let node = row.source_node.as_ref().ok_or_else(unsupported)?;
    let Some(catalog) = view.class_catalog() else {
        return operation(package, input, node, exec);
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

/// Recover the operation and its declaring type under the package that
/// owns the row, including declarations named across the abstract boundary.
#[implements("FR-143-AC-5")]
fn package_fairness(
    exec: &Exec<'_>,
    package: &BarePackage<'_>,
    node: &CheckedNodeId,
    kind: &filament_contract_model::RefinementFairnessKind,
    granularity: &filament_contract_model::RefinementGranularity,
) -> Result<FairnessConstraint, PackageRefinementRefusal> {
    use filament_contract_model::{
        RefinementFairnessKind as Kind, RefinementGranularity as Granularity,
    };
    let (owner, operation) = package
        .operation_anchor(node, exec.bounds(), exec.storage().budget())
        .map_err(stopped)?
        .ok_or(PackageRefinementRefusal::Unsupported(
            "fairness operation anchor",
        ))?;
    let key = object_key(package, owner)?;
    let (bounds, storage) = (exec.bounds(), exec.storage().budget());
    let declaring =
        filament_exact::OriginalDeclarationKey::construct(key.package, key.node, bounds, storage)
            .and_then(|original| {
                filament_exact::EffectiveId::construct(None, original, bounds, storage)
            })
            .map_err(stopped)?;
    Ok(FairnessConstraint::new(
        match kind {
            Kind::Weak => FairnessKind::Weak,
            Kind::Strong => FairnessKind::Strong,
        },
        FairnessOperation::new(declaring, operation.to_string()),
        match granularity {
            Granularity::Whole => FairnessGranularity::Whole,
            Granularity::Each => FairnessGranularity::Each,
        },
    ))
}

/// A protocol class is admitted only under its own checked clause. The
/// catalog links a spelling to the exact node, whose path identifies its
/// enclosing declaration even when another protocol reuses the node name.
#[implements("FR-149-AC-13", "FR-214-AC-8")]
fn source_protocol(
    view: RefinementView<'_>,
    package: &BarePackage<'_>,
    row: &filament_contract_model::RefinementStep,
    exec: &Exec<'_>,
) -> Result<Option<(filament_exact::NodeKey, String)>, PackageRefinementRefusal> {
    use filament_contract_model::{CheckedNodeKind, ProtocolForm};
    let Some(id) = row.source_node.as_ref() else {
        return Ok(None);
    };
    let nodes = &package.package().resolved_graph().nodes;
    let kinds = package.package().node_kinds();
    let unsupported = || PackageRefinementRefusal::Unsupported("concrete protocol declaration");
    let (member, kind) = nodes
        .iter()
        .zip(kinds)
        .find(|(node, _)| node.node_id == *id)
        .ok_or_else(unsupported)?;
    if !matches!(kind, CheckedNodeKind::Protocol(_)) {
        return Ok(None);
    }
    if !view.class_catalog().is_some_and(|catalog| {
        catalog.concrete.iter().any(|class| matches!(
        class, filament_contract_model::RefinementConcreteClass::Declared { class, node, .. }
            if class == &row.source_class && node == id
    ))
    }) {
        return Err(unsupported());
    }
    let name = &member
        .declaration
        .as_ref()
        .ok_or_else(unsupported)?
        .qualified_name;
    let (id, _) = nodes
        .iter()
        .zip(kinds)
        .filter_map(|(node, kind)| {
            if *kind != CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause) {
                return None;
            }
            let path = &node.declaration.as_ref()?.qualified_name;
            name.starts_with(path)
                .then_some((&node.node_id, path.len()))
        })
        .max_by_key(|(_, length)| *length)
        .ok_or_else(unsupported)?;
    let clause_name = nodes
        .iter()
        .find(|node| &node.node_id == id)
        .and_then(|node| node.declaration.as_ref())
        .and_then(|declaration| declaration.qualified_name.last())
        .ok_or_else(unsupported)?;
    Ok(Some((
        package
            .node_key(id, exec.bounds(), exec.storage().budget())
            .map_err(stopped)?
            .ok_or_else(unsupported)?,
        clause_name.to_string(),
    )))
}

fn read_populations(
    view: RefinementView<'_>,
    package: &BarePackage<'_>,
    exec: &Exec<'_>,
) -> Result<Vec<Population>, PackageRefinementRefusal> {
    let unsupported = PackageRefinementRefusal::Unsupported;
    let mut populations = Vec::new();
    for row in view.populations() {
        let (abstract_owner, abstract_node) = selected(package, &row.r#abstract)?;
        let abstract_key = abstract_owner
            .node_key(abstract_node, exec.bounds(), exec.storage().budget())
            .map_err(stopped)?
            .ok_or_else(|| unsupported("abstract population identity"))?;
        let concrete_key = package
            .node_key(&row.concrete, exec.bounds(), exec.storage().budget())
            .map_err(stopped)?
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
pub fn read_package_refinement<'a>(
    view: RefinementView<'a>,
    package: &BarePackage<'_>,
    input: &'a PackageModelInput<'_>,
    open_arguments: OpenArgumentRows,
    exec: &Exec<'_>,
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
    } = prepare_package_history(view, package, input, exec.bounds(), exec.storage().budget())?;
    let mut prepared_fields = fields.into_iter();
    let mut prepared_steps = prepared_steps.into_iter();
    let populations = read_populations(view, package, exec)?;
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
                            exec.bounds(),
                            exec.storage().budget(),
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
    let mut concrete_protocol = None;
    let mut concrete_protocol_name = None;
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
        let concrete = if let Some((protocol, name)) = source_protocol(view, package, row, exec)? {
            if concrete_protocol
                .as_ref()
                .is_some_and(|selected| selected != &protocol)
            {
                return Err(unsupported("mixed concrete protocol owners"));
            }
            concrete_protocol = Some(protocol);
            concrete_protocol_name = Some(name);
            None
        } else if row.source_node.is_none() && row.source_class.starts_with("memory ") {
            None
        } else {
            Some(source_operation(view, package, input, row, exec)?)
        };
        let target = match &row.target {
            RefinementStepTarget::Operation {
                operation: target,
                target_type,
                receiver,
                arguments,
            } => {
                let (operation_owner, operation_node) = selected(package, target)?;
                let abstract_operation = operation(operation_owner, input, operation_node, exec)?;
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
                                    exec.bounds(),
                                    exec.storage().budget(),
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
                                exec.bounds(),
                                exec.storage().budget(),
                            )?
                        } else {
                            receiver_projection.ok_or_else(|| {
                                unsupported("history refinement receiver projection")
                            })?
                        },
                    },
                    arguments,
                    binds_result: concrete.is_some_and(|operation| operation.result.is_some())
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
                                    exec.bounds(),
                                    exec.storage().budget(),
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
        steps.push(RefinementPackageStep {
            class: concrete.map(|operation| CheckedStepClass::Operation(operation.key.clone())),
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
        None => AbstractSide::Model,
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
            AbstractSide::Protocol {
                clause: declaration.to_string(),
                dependency: None,
            }
        }
    };
    let concrete_fairness = view
        .assume()
        .iter()
        .map(|row| package_fairness(exec, package, &row.operation, &row.kind, &row.granularity))
        .collect::<Result<Vec<_>, _>>()?;
    let abstract_fairness = view
        .ensure()
        .iter()
        .map(|row| {
            let (owner, node) = selected(package, &row.operation)?;
            package_fairness(exec, owner, node, &row.kind, &row.granularity)
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(PackageRefinement {
        histories,
        concrete_fairness,
        abstract_fairness,
        name: view.name(),
        concrete_model,
        concrete_protocol,
        concrete_protocol_name,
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

#[cfg(test)]
mod transition_preparation_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refinement::protocol_system::{
        protocol_initial, protocol_model_state, protocol_state_key, protocol_successors,
    };
    use fsl_eval::simulation::model::ModelSystem;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-630-AC-13", "FSpec-FR-425-AC-1")]
    fn package_protocol_rows_open_the_admitted_protocol_with_original_internal_classes() {
        use crate::refinement_cas::{key, Variant, World, SPEC};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        let source = r#"profile p = "filament.protocol.finite-global/v1";
protocol Twice using p over (c: Spec::Counter) on origin {
role w on Spec::Counter; scheduling adversarial;
run sequence Main {
attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) { true };
attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };
}
finish Done as (d: Boolean) { true };
}
refinement CasTwice using inf abstract Spec::Twice concrete Impl {
population Spec::counters from Impl::counters;
object Spec::Counter from Impl::Counter { value = self.value; }
step Impl::Counter::commitA -> Spec::Counter::inc(self);
step Impl::Counter::commitB -> Spec::Counter::inc(self);
step Impl::Counter::beginA -> stutter;
step Impl::Counter::beginB -> stutter;
step Impl::Counter::retryA -> stutter;
step Impl::Counter::retryB -> stutter;
}"#;
        let world = World::with_internals(
            Variant {
                peek: false,
                ..Variant::CAS
            },
            source,
            serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
        );
        // The world links with a prepared source owner, so emission spends it.
        let emitted = fsl_package::emit(
            world.package(),
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
                .through_original_operation(),
        )
        .expect("the checked protocol package emits");
        let read = fsl_package_read::source_read::read_evaluation_emission(
            world.package(),
            &emitted,
            fsl_semantics::library::LibraryName::new(emitted.package().name())
                .expect("library identity"),
            world.package_provision(),
            fsl_package_base::V2ReadLimits::fixture(),
            std::collections::BTreeMap::new(),
            fsl_package_read::source_read::SourceWitnessSupplier::new(&emitted),
            &filament_exact::Cancel::new(),
        )
        .expect("the protocol package reads");
        let admitted = read.admitted();
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let (bounds, storage) = (fixture.bounds(), fixture.storage());
        let identities =
            fsl_package_read::source_read::identity_rows(
                &emitted, admitted, bounds, storage,
            )
                .expect("original identities");
        let equality =
            fsl_package_read::source_read::equality_witness(
                &emitted, admitted, bounds, storage,
            )
                .expect("original equality");
        let bare = BarePackage::new(admitted)
            .with_supply(
                fsl_package_read::bare::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                bounds,
                storage,
            )
            .expect("the package joins its own identity supply");
        let unread_transition = match PackageModelInput::of_bounded(
            &bare,
            world.package_provision(),
            ModelNormalizationLimits::default(),
            bounds,
            storage,
        ) {
            Err(fsl_eval::simulation::model::PendingPackageForm::Form {
                form: fsl_package_read::model_input_form::UnreadModelForm::State,
                node,
            }) => node,
            _ => panic!("ordinary model intake must retain its typed unread-state boundary"),
        };
        let node = admitted
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.semantic_form.as_ref() == "refinement")
            .expect("one refinement");
        let view = fsl_package_read::analysis_view::AnalysisView::refinement(&bare, &node.node_id)
            .expect("protocol view");
        assert!(view.steps().iter().all(|row|
            row.source_node.as_ref() == view.objects().first().map(|object| &object.concrete_type)),
            "the compiler's catalogued operation rows retain their actual declaring model type, not a synthesized anchor");
        let foreign_read = fsl_package_read::source_read::read_evaluation_emission(
            world.package(),
            &emitted,
            fsl_semantics::library::LibraryName::new(emitted.package().name())
                .expect("same library identity"),
            world.package_provision(),
            fsl_package_base::V2ReadLimits::fixture(),
            std::collections::BTreeMap::new(),
            fsl_package_read::source_read::SourceWitnessSupplier::new(&emitted),
            &filament_exact::Cancel::new(),
        )
        .expect("a separate bounded read of the same compiler emission");
        let foreign_bare = BarePackage::new(foreign_read.admitted())
            .with_supply(
                fsl_package_read::bare::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                bounds,
                storage,
            )
            .expect("the separate read joins its authentic witnesses");
        let foreign_view =
            fsl_package_read::analysis_view::AnalysisView::refinement(&foreign_bare, &node.node_id)
                .expect("same node ordinal and nominal refinement in the separate owner");
        let root = crate::exec_fixture::Root::new();
        let exec = root.exec();
        for views in [&[][..], std::slice::from_ref(&foreign_view)] {
            assert!(
                matches!(PackageModelInput::of_protocol_refinements_cancellable(
                &bare, views, world.package_provision(), ModelNormalizationLimits::default(),
                bounds, storage,
            ), Err(fsl_eval::simulation::model::PendingPackageForm::Form {
                form: fsl_package_read::model_input_form::UnreadModelForm::State, node,
            }) if node == unread_transition),
                "unselected or foreign same-nominal rows cannot authorize a transition"
            );
        }
        let input = PackageModelInput::of_protocol_refinements_cancellable(
            &bare,
            &[view],
            world.package_provision(),
            ModelNormalizationLimits::default(),
            bounds,
            storage,
        )
        .expect("the original selected protocol refinement covers its model derivatives");
        let missing_owner =
            RefinementKey::External(filament_contract_model::RefinementPackageNodeKey {
                package: "missing/owner".into(),
                node: view.node().clone(),
            });
        assert!(
            matches!(
                selected(&bare, &missing_owner),
                Err(PackageRefinementRefusal::Unsupported(
                    "external abstract owner"
                ))
            ),
            "a foreign key cannot borrow this root's declaration by matching node alone"
        );
        assert!(
            view.protocol().is_some(),
            "the admitted protocol is retained"
        );
        assert!(
            view.class_catalog().is_some(),
            "the admitted class correspondence is retained"
        );
        let refinement =
            read_package_refinement(view, &bare, &input, OpenArgumentRows::Refuse, &exec)
                .expect("the package rows read without a source refinement substitute");
        assert_eq!(
            refinement.abstract_internal_names().collect::<Vec<_>>(),
            ["Twice::Done"]
        );
        assert_eq!(
            refinement
                .steps
                .iter()
                .map(|row| row.source_class)
                .collect::<Vec<_>>(),
            view.steps()
                .iter()
                .map(|row| row.source_class.as_ref())
                .collect::<Vec<_>>()
        );
        let mut concrete = world.concrete_request();
        concrete.input = input.input();
        let mut ctx = root.ctx();
        super::super::subject::with_protocol_systems_with_initial_limit(
            &refinement,
            &concrete,
            &input,
            (
                super::super::vocabulary::AbstractInitial::Snapshots(
                    vec![world.abstract_initial()],
                ),
                &super::super::vocabulary::ProtocolBindingData {
                    protocol: "Twice".into(),
                    roles: vec![fsl_eval::model_subject::RoleBinding {
                        role: "w".into(),
                        model: SPEC.into(),
                    }],
                    memory: Default::default(),
                    over: fsl_eval::model_subject::ModelInstance {
                        population: key(SPEC, "counters"),
                        key: "c".to_owned(),
                    },
                    capacities: vec![],
                },
            ),
            Some(100),
            &mut ctx,
            |systems, ctx| {
                assert!(systems
                    .abstract_request
                    .input
                    .reference_source_owner()
                    .is_none());
                let protocol = systems
                    .abstract_protocol
                    .as_ref()
                    .expect("the package protocol opened");
                assert_eq!(protocol.protocol_name(), "Twice");
                let mut initial_stream = protocol_initial(protocol);
                let initial = std::iter::from_fn(|| initial_stream.next_with(ctx))
                    .collect::<Result<Vec<_>, _>>()
                    .expect("protocol initial states");
                assert_eq!(
                    initial.len(),
                    1,
                    "the declared initial counter has one protocol entry"
                );
                let expanded = protocol_successors(protocol, &initial[0], ctx)
                    .expect("the package first attempt executes");
                assert!(
                    !expanded.successors.is_empty(),
                    "the admitted protocol has an executable first attempt"
                );
                let model = ModelSystem::new(systems.abstract_request.clone(), ctx)
                    .expect("the original abstract model");
                let mut current = initial[0].clone();
                let mut distinct_control = false;
                for _ in 0..8 {
                    let Some((_, next)) = protocol_successors(protocol, &current, ctx)
                        .expect("the genuine protocol successor")
                        .successors
                        .into_iter()
                        .next()
                    else {
                        break;
                    };
                    let model_key = |state| {
                        model
                            .state_key(
                                protocol_model_state(protocol, state).expect("same protocol owner"),
                                model.identity_limits(),
                                ctx,
                            )
                            .unwrap()
                            .0
                    };
                    if model_key(&current) == model_key(&next) {
                        assert_ne!(
                            protocol_state_key(protocol, &current, ctx).unwrap().0,
                            protocol_state_key(protocol, &next, ctx).unwrap().0,
                            "equal model states retain distinct protocol control in full keys"
                        );
                        distinct_control = true;
                    }
                    current = next;
                }
                assert!(
                    distinct_control,
                    "the genuine finish changes protocol control without changing the model"
                );
            },
        )
        .expect("the admitted protocol executes through its package owner");
    }

    fn declaration_key(index: usize) -> DeclarationKey {
        DeclarationKey {
            package: "test/refinement".to_owned(),
            node: format!("Abstract/field-{index:04}"),
        }
    }

    #[trace("NFR-141-AC-26")]
    #[test]
    fn hidden_field_key_comparisons_are_bounded_and_preserve_declaration_order() {
        for count in [512, 1_024, 2_048] {
            let declared: Vec<_> = (0..count).map(declaration_key).collect();
            let mapped: Vec<_> = (0..count)
                .filter(|index| index % 2 == 0)
                .rev()
                .map(|index| &declared[index])
                .collect();
            let expected: Vec<_> = (0..count)
                .filter(|index| index % 2 == 1)
                .map(declaration_key)
                .collect();

            reset_hidden_field_key_comparisons();
            let actual = hidden_field_keys(declared.clone(), mapped.iter().copied());
            let indexed_comparisons = hidden_field_key_comparisons();
            let log_bound = usize::BITS as usize - mapped.len().leading_zeros() as usize;
            let comparison_bound = 8 * (declared.len() + mapped.len()) * log_bound;
            let mapped_count = mapped.len();
            let nested_scan_comparisons =
                mapped_count * (mapped_count + 1) / 2 + mapped_count * mapped_count;

            assert_eq!(actual, expected, "hidden keys at N = {count}");
            assert!(
                indexed_comparisons > 0,
                "index operations compare keys at N = {count}"
            );
            assert!(
                indexed_comparisons <= comparison_bound,
                "the ordered index makes {indexed_comparisons} comparisons, bound {comparison_bound}, at N = {count}"
            );
            assert!(
                nested_scan_comparisons > count * mapped_count / 2,
                "the reverse-order nested-scan fixture requires {nested_scan_comparisons} comparisons at N = {count}"
            );
            assert!(
                nested_scan_comparisons > comparison_bound,
                "the reverse-order nested-scan fixture requires {nested_scan_comparisons} comparisons, exceeding the indexed bound {comparison_bound} at N = {count}"
            );
        }
    }
}
