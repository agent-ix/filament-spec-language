// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-refinement execution over original admitted package rows.

use filament_checked::key::DeclarationKey;
use filament_checked::node::NodeKind;
use filament_contract_model::{CheckedNodeId, CheckedTerm, RefinementKey, RefinementStepTarget};
use filament_exact::{NodeKey, Value, ValueType};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput, RowReading, StateObservation};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::bound::DomainKind;
use fsl_package::{
    BarePackage, BareWorld, ReaderProtocolProjection, RefinementRowRefusal, RefinementView,
};
use fsl_semantics::check::{AbstractSide, AbstractStepClass, HistoryRow, StepClass};
use fsl_semantics::family::ClaimExtent;
use ix_trace_rs::implements;

use super::read::{
    self, FieldMapping, MappingExpression, MappingTarget, ObjectMapping, PopulationMapping,
    RefinementRead, StepMapping,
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

#[cfg(test)]
fn reset_hidden_field_key_comparisons() {
    HIDDEN_FIELD_KEY_COMPARISONS.with(|count| count.set(0));
}

#[cfg(test)]
fn hidden_field_key_comparisons() -> usize {
    HIDDEN_FIELD_KEY_COMPARISONS.with(std::cell::Cell::get)
}

/// Why no package refinement execution definition could be published.
#[derive(Debug, thiserror::Error)]
pub enum PackageRefinementRefusal {
    /// The admitted row cannot be executed by the existing package expression machine.
    #[error(transparent)]
    Row(#[from] RefinementRowRefusal),
    /// The admitted declaration requires a named unsupported execution fact.
    #[error("package refinement requires its {0} form")]
    Unsupported(&'static str),
}

impl PackageRefinementRefusal {
    /// The exact unsupported fact, when the failure is a subset boundary.
    pub fn pending_fact(&self) -> Option<&'static str> {
        match self {
            Self::Unsupported(fact) => Some(fact),
            Self::Row(RefinementRowRefusal::View(refusal)) => Some(refusal.fact),
            Self::Row(RefinementRowRefusal::Projection(_)) => None,
        }
    }
}

struct Expression<'a> {
    world: &'a BareWorld,
    projection: ReaderProtocolProjection,
}
impl read::sealed::Sealed for Expression<'_> {}
impl MappingExpression for Expression<'_> {
    fn read(
        &self,
        system: &ModelSystem<'_>,
        observed: &StateObservation,
        bindings: Vec<Value>,
    ) -> Result<RowReading, ExpansionStop> {
        system.read_package_refinement_row(self.world, &self.projection, observed, bindings)
    }
}

struct Population {
    abstract_population: DeclarationKey,
    concrete_population: DeclarationKey,
    order_key: NodeKey,
}
impl read::sealed::Sealed for Population {}
impl PopulationMapping for Population {
    fn abstract_population(&self) -> &DeclarationKey {
        &self.abstract_population
    }
    fn concrete_population(&self) -> &DeclarationKey {
        &self.concrete_population
    }
    fn order_key(&self) -> &NodeKey {
        &self.order_key
    }
}

struct Field<'a> {
    key: DeclarationKey,
    expression: Expression<'a>,
}
impl read::sealed::Sealed for Field<'_> {}
impl FieldMapping for Field<'_> {
    fn field(&self) -> &DeclarationKey {
        &self.key
    }
    fn expression(&self) -> &dyn MappingExpression {
        &self.expression
    }
}

struct Object<'a> {
    abstract_type: DeclarationKey,
    concrete_type: DeclarationKey,
    fields: Vec<Field<'a>>,
    hidden: Vec<DeclarationKey>,
}
impl read::sealed::Sealed for Object<'_> {}
impl ObjectMapping for Object<'_> {
    fn abstract_type(&self) -> &DeclarationKey {
        &self.abstract_type
    }
    fn concrete_type(&self) -> &DeclarationKey {
        &self.concrete_type
    }
    fn fields(&self) -> Box<dyn Iterator<Item = &dyn FieldMapping> + '_> {
        Box::new(self.fields.iter().map(|field| field as &dyn FieldMapping))
    }
    fn hidden(&self) -> &[DeclarationKey] {
        &self.hidden
    }
}

struct OperationTarget<'a> {
    key: DeclarationKey,
    target_type: DeclarationKey,
    receiver: Expression<'a>,
    arguments: Vec<Option<Expression<'a>>>,
    binds_result: bool,
}

enum Target<'a> {
    Operation(Box<OperationTarget<'a>>),
    Stutter,
    Any,
}
struct Step<'a> {
    class: StepClass,
    target: Target<'a>,
}
impl read::sealed::Sealed for Step<'_> {}
impl StepMapping for Step<'_> {
    fn class(&self) -> &StepClass {
        &self.class
    }
    #[implements("FR-940-AC-54")]
    fn target(&self) -> MappingTarget<'_> {
        match &self.target {
            Target::Operation(operation) => MappingTarget::Abstract {
                operation: &operation.key,
                target_type: Some(&operation.target_type),
                receiver: &operation.receiver,
                arguments: operation
                    .arguments
                    .iter()
                    .map(|argument| {
                        argument
                            .as_ref()
                            .map(|argument| argument as &dyn MappingExpression)
                    })
                    .collect(),
                binds_result: operation.binds_result,
            },
            Target::Stutter => MappingTarget::Stutter,
            Target::Any => MappingTarget::Any,
        }
    }
}

/// The authentic admitted rows read by the same refinement rules as source.
/// Construction accepts an admitted view and the existing model input only.
pub struct PackageRefinement<'a> {
    name: &'a str,
    concrete_model: String,
    abstract_model: String,
    populations: Vec<Population>,
    objects: Vec<Object<'a>>,
    steps: Vec<Step<'a>>,
    operation_identities: Vec<crate::contract_check::ContractOperationIdentity>,
    occurrences: &'a [filament_contract_model::CheckedOccurrence],
    simulation_extents: Vec<ClaimExtent>,
}

impl PackageRefinement<'_> {
    /// The authenticated concrete operation anchor for step row `row`.
    #[implements("FR-940-AC-54")]
    pub fn operation_identity(
        &self,
        row: usize,
    ) -> Option<crate::contract_check::ContractOperationIdentity> {
        self.operation_identities.get(row).cloned()
    }

    /// The FR-146 extent of generated simulation occurrence `ordinal`,
    /// rebuilt from the admitted mappings, operation and clause inputs.
    #[implements("FR-940-AC-54")]
    pub fn simulation_extent(&self, ordinal: usize) -> Option<&ClaimExtent> {
        self.simulation_extents.get(ordinal)
    }
}

#[implements("FR-940-AC-54")]
fn add_covering_population(
    model: &fsl_semantics::model::state::StateModel,
    object: filament_exact::EffectiveId,
    domains: &mut std::collections::BTreeMap<DomainKey, DomainKind>,
) -> Result<(), PackageRefinementRefusal> {
    let population = model
        .covering_population(object)
        .map_err(|_| PackageRefinementRefusal::Unsupported("ambiguous simulation population"))?;
    let Some(population) = population else {
        return Ok(());
    };
    if population.maximum().is_some() {
        return Ok(());
    }
    let key =
        model
            .population_domain_key(&population)
            .ok_or(PackageRefinementRefusal::Unsupported(
                "simulation population identity",
            ))?;
    domains.insert(key, DomainKind::Population);
    Ok(())
}

#[implements("FR-940-AC-54")]
fn add_projection_populations(
    projection: &ReaderProtocolProjection,
    model: &fsl_semantics::model::state::StateModel,
    domains: &mut std::collections::BTreeMap<DomainKey, DomainKind>,
) -> Result<(), PackageRefinementRefusal> {
    let mut pending = vec![projection.root()];
    let mut visited = BTreeSet::new();
    while let Some(index) = pending.pop() {
        if !visited.insert(index) {
            continue;
        }
        match projection
            .kind(index)
            .ok_or(PackageRefinementRefusal::Unsupported(
                "simulation projection node",
            ))? {
            NodeKind::Reaches { edge, .. } => {
                add_covering_population(model, edge.owner.clone(), domains)?;
            }
            NodeKind::ReachesEnd {
                relationship, near, ..
            } => {
                let side = *near;
                let object = model.relationship_end_object(relationship, side).ok_or(
                    PackageRefinementRefusal::Unsupported("simulation relationship end identity"),
                )?;
                add_covering_population(model, object, domains)?;
            }
            _ => {}
        }
        pending.extend(
            projection
                .children(index)
                .ok_or(PackageRefinementRefusal::Unsupported(
                    "simulation projection children",
                ))?
                .iter()
                .copied(),
        );
    }
    Ok(())
}

#[implements("FR-940-AC-54")]
fn add_clause_populations(
    package: &BarePackage<'_>,
    clause: &fsl_eval::simulation::model::StateClauseEntry,
    model: &fsl_semantics::model::state::StateModel,
    domains: &mut std::collections::BTreeMap<DomainKey, DomainKind>,
) -> Result<(), PackageRefinementRefusal> {
    add_covering_population(model, clause.context.clone(), domains)?;
    let projected = package
        .project_state_clause(&clause.identity, &clause.name)
        .map_err(|_| PackageRefinementRefusal::Unsupported("simulation clause projection"))?;
    add_projection_populations(projected.projection(), model, domains)
}

#[implements("FR-940-AC-54")]
fn operation_type_domains(
    input: &PackageModelInput<'_>,
    identity: &crate::contract_check::ContractOperationIdentity,
    open_parameter_types: &[ValueType],
    position_limit: u64,
    domains: &mut std::collections::BTreeMap<DomainKey, DomainKind>,
) -> Result<(), PackageRefinementRefusal> {
    let model_input = input.input();
    let fsl_semantics::model::operation::OperationLookup::Declared {
        declaring,
        operation,
    } = model_input.operations.resolve(
        model_input.types,
        identity.declaring.clone(),
        &identity.name,
    )
    else {
        return Err(PackageRefinementRefusal::Unsupported(
            "simulation operation signature",
        ));
    };
    let mut types = vec![ValueType::Reference(declaring)];
    if let Some(result) = operation.result() {
        types.push(result.clone());
    }
    types.extend(
        operation
            .parameters()
            .iter()
            .map(|(_, value_type)| value_type.clone()),
    );
    types.extend(open_parameter_types.iter().cloned());
    let roots = types
        .iter()
        .enumerate()
        .map(|(position, value_type)| {
            let position = u32::try_from(position).map_err(|_| {
                PackageRefinementRefusal::Unsupported("simulation operation type position")
            })?;
            Ok((identity.anchor.clone(), vec![position], value_type))
        })
        .collect::<Result<Vec<_>, PackageRefinementRefusal>>()?;
    let extent =
        fsl_semantics::family::classify_extent_at(&roots, model_input.types, position_limit)
            .map_err(|_| {
                PackageRefinementRefusal::Unsupported("simulation operation type extent")
            })?;
    if let ClaimExtent::Unbounded(unbounded) = extent {
        domains.extend(unbounded.iter().map(|(key, kind)| (key.clone(), kind)));
    }
    Ok(())
}

#[implements("FR-940-AC-54")]
fn simulation_extents(
    package: &BarePackage<'_>,
    input: &PackageModelInput<'_>,
    concrete_model: &str,
    objects: &[Object<'_>],
    operations: &[crate::contract_check::ContractOperationIdentity],
    open_parameter_types: &[Vec<ValueType>],
    position_limit: u64,
) -> Result<Vec<ClaimExtent>, PackageRefinementRefusal> {
    let model = input.refinement_model();
    let concrete_types: BTreeSet<_> = model
        .object_type_identities_for_package(concrete_model)
        .ok_or(PackageRefinementRefusal::Unsupported(
            "simulation concrete model object types",
        ))?
        .into_iter()
        .collect();
    let mut shared = std::collections::BTreeMap::new();
    for object in objects {
        let concrete = model.type_identity(&object.concrete_type).ok_or(
            PackageRefinementRefusal::Unsupported("simulation concrete object identity"),
        )?;
        add_covering_population(model, concrete, &mut shared)?;
        for field in &object.fields {
            add_projection_populations(&field.expression.projection, model, &mut shared)?;
        }
    }
    for clause in input.state_clauses() {
        if clause.invariant && concrete_types.contains(&clause.context) {
            add_clause_populations(package, clause, model, &mut shared)?;
        }
    }
    let mut extents = Vec::with_capacity(operations.len().saturating_add(1));
    extents.push(ClaimExtent::from_domains(shared.clone()));
    for (row, identity) in operations.iter().enumerate() {
        let mut domains = shared.clone();
        add_covering_population(model, identity.declaring.clone(), &mut domains)?;
        for clause in input.state_clauses() {
            if clause.operation.as_ref()
                == Some(&(identity.declaring.clone(), identity.name.clone()))
            {
                add_clause_populations(package, clause, model, &mut domains)?;
            }
        }
        operation_type_domains(
            input,
            identity,
            open_parameter_types.get(row).map_or(&[], Vec::as_slice),
            position_limit,
            &mut domains,
        )?;
        extents.push(ClaimExtent::from_domains(domains));
    }
    Ok(extents)
}

fn local(key: &RefinementKey) -> Result<&CheckedNodeId, PackageRefinementRefusal> {
    match key {
        RefinementKey::Local(node) => Ok(node),
        RefinementKey::External(_) => Err(PackageRefinementRefusal::Unsupported(
            "external abstract owner",
        )),
    }
}

fn object_key(
    package: &BarePackage<'_>,
    node: &CheckedNodeId,
) -> Result<DeclarationKey, PackageRefinementRefusal> {
    let row = package
        .identities()
        .and_then(|identities| {
            identities
                .declaration_rows()
                .find(|row| row.structural_node == *node)
        })
        .ok_or(PackageRefinementRefusal::Unsupported(
            "selected object identity",
        ))?;
    if !matches!(
        &row.exact_identity,
        filament_contract_model::SelectedExactIdentity::Object(_)
    ) {
        return Err(PackageRefinementRefusal::Unsupported(
            "selected object identity",
        ));
    }
    Ok(DeclarationKey {
        package: row.selected_document.to_string(),
        node: row.original_identity.to_string(),
    })
}

fn operation<'a>(
    package: &BarePackage<'_>,
    input: &'a PackageModelInput<'_>,
    node: &CheckedNodeId,
) -> Result<&'a fsl_semantics::model::domain_package::OperationMemberRecord, PackageRefinementRefusal>
{
    let unsupported = || PackageRefinementRefusal::Unsupported("selected operation declaration");
    let CheckedTerm::OperationAnchorBody(body) =
        package.package().term(node).ok_or_else(unsupported)?
    else {
        return Err(unsupported());
    };
    let CheckedTerm::Binding { value: context, .. } = &body.members[0] else {
        return Err(unsupported());
    };
    let CheckedTerm::Reference { target: context } = context.as_ref() else {
        return Err(unsupported());
    };
    let owner = object_key(package, context)?;
    let CheckedTerm::Binding { value, .. } = &body.members[1] else {
        return Err(unsupported());
    };
    let value = match value.as_ref() {
        CheckedTerm::Reference { target } => {
            package.package().term(target).ok_or_else(unsupported)?
        }
        value => value,
    };
    let Some(literal) = value.literal_read() else {
        return Err(unsupported());
    };
    let filament_contract_model::CheckedLiteralValue::Text(name) = literal.value else {
        return Err(unsupported());
    };
    input
        .refinement_model()
        .operation_declaration(&owner, name)
        .ok_or_else(unsupported)
}

#[implements("FR-940-AC-54")]
fn operation_name(
    package: &BarePackage<'_>,
    node: &CheckedNodeId,
) -> Result<String, PackageRefinementRefusal> {
    let unsupported = || PackageRefinementRefusal::Unsupported("selected operation declaration");
    let CheckedTerm::OperationAnchorBody(body) =
        package.package().term(node).ok_or_else(unsupported)?
    else {
        return Err(unsupported());
    };
    let CheckedTerm::Binding { value, .. } = &body.members[1] else {
        return Err(unsupported());
    };
    let value = match value.as_ref() {
        CheckedTerm::Reference { target } => {
            package.package().term(target).ok_or_else(unsupported)?
        }
        value => value,
    };
    let Some(literal) = value.literal_read() else {
        return Err(unsupported());
    };
    let filament_contract_model::CheckedLiteralValue::Text(name) = literal.value else {
        return Err(unsupported());
    };
    Ok(name.to_string())
}

#[implements("FR-940-AC-54")]
fn lift_open_parameter_type(
    lifting: &std::collections::BTreeMap<filament_exact::EffectiveId, filament_exact::EffectiveId>,
    value_type: &ValueType,
) -> Result<ValueType, PackageRefinementRefusal> {
    match value_type {
        ValueType::Reference(object) => Ok(ValueType::Reference(
            lifting.get(object).unwrap_or(object).clone(),
        )),
        ValueType::Option(payload) => Ok(ValueType::option(lift_open_parameter_type(
            lifting, payload,
        )?)),
        ValueType::Collection(collection) => {
            Ok(ValueType::collection(filament_exact::CollectionType::new(
                collection.kind(),
                lift_open_parameter_type(lifting, collection.element())?,
                collection.bound(),
            )))
        }
        ValueType::Map(map) => {
            let key = lift_open_parameter_type(lifting, map.key())?;
            let values = lift_open_parameter_type(lifting, map.values())?;
            let lifted = filament_exact::MapType::new(key, values, map.bound())
                .map_err(|_| PackageRefinementRefusal::Unsupported("open argument map key"))?;
            Ok(ValueType::Map(std::sync::Arc::new(lifted)))
        }
        other => Ok(other.clone()),
    }
}

impl<'a> PackageRefinement<'a> {
    /// Read original mapping rows, retaining actual model keys and byte expressions.
    ///
    /// # Errors
    /// Names unsupported row forms, unavailable original identities or projection failures.
    #[implements("FR-940-AC-54")]
    pub fn read(
        view: RefinementView<'a>,
        package: &BarePackage<'_>,
        input: &'a PackageModelInput<'_>,
    ) -> Result<Self, PackageRefinementRefusal> {
        Self::read_inner(view, package, input, None)
    }

    /// Read original mapping rows and classify every FR-146 generated
    /// operation-contract occurrence under the caller's type-walk limit.
    #[implements("FR-940-AC-54")]
    pub fn read_with_position_limit(
        view: RefinementView<'a>,
        package: &BarePackage<'_>,
        input: &'a PackageModelInput<'_>,
        position_limit: u64,
    ) -> Result<Self, PackageRefinementRefusal> {
        Self::read_inner(view, package, input, Some(position_limit))
    }

    #[implements("FR-940-AC-54")]
    fn read_inner(
        view: RefinementView<'a>,
        package: &BarePackage<'_>,
        input: &'a PackageModelInput<'_>,
        position_limit: Option<u64>,
    ) -> Result<Self, PackageRefinementRefusal> {
        let unsupported = |fact| PackageRefinementRefusal::Unsupported(fact);
        let region = view
            .declaration_region()
            .ok_or_else(|| unsupported("refinement declaration source"))?;
        let world = input.refinement_world();
        let mut populations = Vec::new();
        for row in view.populations() {
            let abstract_node = local(&row.r#abstract)?;
            let abstract_key = package
                .node_key(abstract_node)
                .ok_or_else(|| unsupported("abstract population identity"))?;
            let concrete_key = package
                .node_key(&row.concrete)
                .ok_or_else(|| unsupported("concrete population identity"))?;
            let (abstract_population, _) = package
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
        let mut objects = Vec::new();
        for row in view.objects() {
            let abstract_node = local(&row.abstract_type)?;
            let abstract_type = object_key(package, abstract_node)?;
            let concrete_type = object_key(package, &row.concrete_type)?;
            let declared = package
                .package()
                .model_object_fields(abstract_node)
                .map_err(|_| unsupported("abstract field declarations"))?;
            let identity_key = |field: &filament_contract_model::CheckedModelField|
             -> Result<DeclarationKey, PackageRefinementRefusal> {
                // FSpec's model field key is its declaring object key with
                // the field name appended (FR-106). The admitted model field
                // table supplies both facts; exact-field rows in
                // `identities.json` describe record value types instead.
                let owner = object_key(package, field.declaring_node_id())?;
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
                        projection: package.project_refinement_row(
                            &field.expression,
                            region,
                            world,
                        )?,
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
        let mut steps = Vec::new();
        let mut operation_identities = Vec::new();
        let mut open_parameter_types = Vec::new();
        let model = input.refinement_model();
        let lifting = if position_limit.is_some() {
            objects
                .iter()
                .map(|object| {
                    let abstract_type = model
                        .type_identity(&object.abstract_type)
                        .ok_or_else(|| unsupported("abstract object type identity"))?;
                    let concrete_type = model
                        .type_identity(&object.concrete_type)
                        .ok_or_else(|| unsupported("concrete object type identity"))?;
                    Ok((abstract_type, concrete_type))
                })
                .collect::<Result<std::collections::BTreeMap<_, _>, PackageRefinementRefusal>>()?
        } else {
            std::collections::BTreeMap::new()
        };
        for (ordinal, row) in view.steps().iter().enumerate() {
            let source_node = row
                .source_node
                .as_ref()
                .ok_or_else(|| unsupported("protocol step"))?;
            let concrete = operation(package, input, source_node)?;
            if position_limit.is_some() {
                let name = operation_name(package, source_node)?;
                let declaring = model
                    .type_identity(&concrete.owner)
                    .ok_or_else(|| unsupported("concrete operation identity"))?;
                let anchor = package
                    .node_key(source_node)
                    .ok_or_else(|| unsupported("concrete operation anchor"))?;
                operation_identities.push(crate::contract_check::ContractOperationIdentity {
                    declaring,
                    name,
                    anchor,
                });
            }
            let step_region = view
                .step_region(ordinal)
                .ok_or_else(|| unsupported("authored step source"))?;
            let mut row_open_parameter_types = Vec::new();
            let target = match &row.target {
                RefinementStepTarget::Operation {
                    operation: target,
                    target_type,
                    receiver,
                    arguments,
                } => {
                    let abstract_operation = operation(package, input, local(target)?)?;
                    let target_type = object_key(package, local(target_type)?)?;
                    if arguments.len() != abstract_operation.parameters.len() {
                        return Err(unsupported("step argument arity"));
                    }
                    let abstract_parameter_types = if position_limit.is_some()
                        && arguments.iter().any(|argument| {
                            matches!(
                                argument,
                                filament_contract_model::RefinementStepArgument::Open(_)
                            )
                        }) {
                        let abstract_name = operation_name(package, local(target)?)?;
                        let abstract_owner = model
                            .type_identity(&abstract_operation.owner)
                            .ok_or_else(|| unsupported("abstract operation owner identity"))?;
                        let model_input = input.input();
                        let fsl_semantics::model::operation::OperationLookup::Declared {
                            operation,
                            ..
                        } = model_input.operations.resolve(
                            model_input.types,
                            abstract_owner,
                            &abstract_name,
                        )
                        else {
                            return Err(unsupported("abstract operation signature"));
                        };
                        operation
                            .parameters()
                            .iter()
                            .map(|(_, parameter_type)| parameter_type.clone())
                            .collect()
                    } else {
                        Vec::new()
                    };
                    let arguments = arguments
                        .iter()
                        .zip(&abstract_operation.parameters)
                        .enumerate()
                        .map(|(index, (argument, _))| match argument {
                            filament_contract_model::RefinementStepArgument::Term(term) => {
                                Ok(Some(Expression {
                                    world,
                                    projection: package.project_refinement_step_argument(
                                        term,
                                        receiver,
                                        step_region,
                                        world,
                                    )?,
                                }))
                            }
                            filament_contract_model::RefinementStepArgument::Open(_)
                                if let Some(parameter_type) =
                                    abstract_parameter_types.get(index) =>
                            {
                                row_open_parameter_types
                                    .push(lift_open_parameter_type(&lifting, parameter_type)?);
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
                            projection: package.project_refinement_row(
                                receiver,
                                step_region,
                                world,
                            )?,
                        },
                        arguments,
                        binds_result: concrete.result.is_some()
                            && abstract_operation.result.is_some(),
                    }))
                }
                RefinementStepTarget::Stutter => Target::Stutter,
                RefinementStepTarget::Any => Target::Any,
                RefinementStepTarget::ProtocolStep { .. } => {
                    return Err(unsupported("protocol step"));
                }
            };
            steps.push(Step {
                class: StepClass::Operation(concrete.key.clone()),
                target,
            });
            if position_limit.is_some() {
                open_parameter_types.push(row_open_parameter_types);
            }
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
        let simulation_extents = position_limit
            .map(|position_limit| {
                simulation_extents(
                    package,
                    input,
                    &concrete_model,
                    &objects,
                    &operation_identities,
                    &open_parameter_types,
                    position_limit,
                )
            })
            .transpose()?
            .unwrap_or_default();
        Ok(Self {
            name: view.name(),
            concrete_model,
            abstract_model,
            populations,
            objects,
            steps,
            operation_identities,
            occurrences,
            simulation_extents,
        })
    }
}

impl read::sealed::Sealed for PackageRefinement<'_> {}
impl RefinementRead for PackageRefinement<'_> {
    fn name(&self) -> &str {
        self.name
    }
    fn concrete_model(&self) -> &str {
        &self.concrete_model
    }
    fn abstract_model(&self) -> &str {
        &self.abstract_model
    }
    fn subject_models(&self) -> Option<(&str, &str)> {
        Some((&self.concrete_model, &self.abstract_model))
    }
    fn abstract_side(&self) -> &AbstractSide {
        &AbstractSide::Model
    }
    fn concrete_protocol(&self) -> Option<&NodeKey> {
        None
    }
    fn populations(&self) -> Box<dyn Iterator<Item = &dyn PopulationMapping> + '_> {
        Box::new(
            self.populations
                .iter()
                .map(|row| row as &dyn PopulationMapping),
        )
    }
    fn objects(&self) -> Box<dyn Iterator<Item = &dyn ObjectMapping> + '_> {
        Box::new(self.objects.iter().map(|row| row as &dyn ObjectMapping))
    }
    fn steps(&self) -> Box<dyn Iterator<Item = &dyn StepMapping> + '_> {
        Box::new(self.steps.iter().map(|row| row as &dyn StepMapping))
    }
    fn step_simulation_occurrences(&self) -> Box<dyn Iterator<Item = (&str, u64)> + '_> {
        Box::new(self.occurrences.iter().filter_map(|occurrence| {
            (occurrence.role == filament_contract_model::CheckedOccurrenceRole::Generated)
                .then_some(("generated", occurrence.ordinal))
        }))
    }
    fn history(&self) -> &[HistoryRow] {
        &[]
    }
    fn abstract_internal(&self) -> &[AbstractStepClass] {
        &[]
    }
    fn concrete_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(std::iter::empty())
    }
    fn abstract_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(std::iter::empty())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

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
