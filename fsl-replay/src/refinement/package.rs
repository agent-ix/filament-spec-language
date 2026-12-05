// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-refinement execution over original admitted package rows.

use filament_checked::key::DeclarationKey;
use filament_contract_model::{CheckedNodeId, RefinementKey, RefinementStepTarget};
use filament_exact::{NodeKey, Value};
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput, RowReading, StateObservation};
use fsl_eval::simulation::ExpansionStop;
use fsl_package::{
    BarePackage, BareWorld, ReaderProtocolProjection, RefinementRowRefusal, RefinementView,
};
use fsl_semantics::check::{AbstractSide, AbstractStepClass, HistoryRow, StepClass};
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

/// An admitted row expression and its package-owned evaluation projection.
pub struct Expression<'a> {
    /// The admitted package world that owns the row expression.
    pub world: &'a BareWorld,
    /// The checked row expression and its original bindings.
    pub projection: ReaderProtocolProjection,
}
impl read::sealed::Sealed for Expression<'_> {}
impl MappingExpression for Expression<'_> {
    fn member_view(&self) -> read::MappingExpressionView<'_> {
        read::MappingExpressionView::Package(self)
    }

    fn read(
        &self,
        system: &ModelSystem<'_>,
        observed: &StateObservation,
        bindings: Vec<Value>,
    ) -> Result<RowReading, ExpansionStop> {
        system.read_package_refinement_row(self.world, &self.projection, observed, bindings)
    }
}

/// A key-preserving association of two declared populations.
pub struct Population {
    /// The abstract population named by the mapping row.
    pub abstract_population: DeclarationKey,
    /// The concrete population whose keys the row maps.
    pub concrete_population: DeclarationKey,
    /// The abstract population node used for mapping order.
    pub order_key: NodeKey,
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

/// An abstract field and its declared value expression.
pub struct Field<'a> {
    /// The abstract field's declaration identity.
    pub key: DeclarationKey,
    /// The expression that supplies this abstract field.
    pub expression: Expression<'a>,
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

/// An admitted concrete-to-abstract object mapping.
pub struct Object<'a> {
    /// The abstract object type produced by this object row.
    pub abstract_type: DeclarationKey,
    /// The concrete object type selected by this object row.
    pub concrete_type: DeclarationKey,
    /// The visible abstract fields and their row expressions.
    pub fields: Vec<Field<'a>>,
    /// The abstract fields left open by the declaration.
    pub hidden: Vec<DeclarationKey>,
}
impl read::sealed::Sealed for Object<'_> {}
impl ObjectMapping for Object<'_> {
    fn member_view(&self) -> read::ObjectMappingView<'_> {
        read::ObjectMappingView::Package(self)
    }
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

/// The abstract operation application written by a step row.
pub struct OperationTarget<'a> {
    /// The abstract operation's declaration identity.
    pub key: DeclarationKey,
    /// The declared receiver type of the abstract operation.
    pub target_type: DeclarationKey,
    /// The row expression that selects the abstract receiver.
    pub receiver: Expression<'a>,
    /// Parameter expressions in declaration order, with absent open slots.
    pub arguments: Vec<Option<Expression<'a>>>,
    /// Whether the row binds the abstract operation result.
    pub binds_result: bool,
}

/// The abstract behaviour selected by an admitted step row.
pub enum Target<'a> {
    /// A declared abstract operation application.
    Operation(Box<OperationTarget<'a>>),
    /// An authored stuttering step.
    Stutter,
    /// An authored unrestricted abstract step.
    Any,
}
/// A concrete step class and its declared abstract target.
pub struct Step<'a> {
    /// The declared concrete operation or protocol step class.
    pub class: StepClass,
    /// The abstract target written by this step row.
    pub target: Target<'a>,
}
impl read::sealed::Sealed for Step<'_> {}
impl StepMapping for Step<'_> {
    fn member_view(&self) -> read::StepMappingView<'_> {
        read::StepMappingView::Package(self)
    }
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
    /// The refinement's declared identifier.
    pub name: &'a str,
    /// The admitted concrete model package identity.
    pub concrete_model: String,
    /// The admitted abstract model package identity.
    pub abstract_model: String,
    /// The population mappings in stored declaration order.
    pub populations: Vec<Population>,
    /// The object and field mappings in stored declaration order.
    pub objects: Vec<Object<'a>>,
    /// The step mappings in stored declaration order.
    pub steps: Vec<Step<'a>>,
    /// The generated claim occurrences supplied by the admitted package.
    pub occurrences: &'a [filament_contract_model::CheckedOccurrence],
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
) -> Result<&'a fsl_semantics::model::domain_package::OperationMemberRecord, PackageRefinementRefusal>
{
    let unsupported = || PackageRefinementRefusal::Unsupported("selected operation declaration");
    let (context, name) = package.operation_anchor(node).ok_or_else(unsupported)?;
    let owner = object_key(package, context)?;
    input
        .refinement_model()
        .operation_declaration(&owner, &name)
        .ok_or_else(unsupported)
}

/// Whether a step row may leave an abstract argument open.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OpenArgumentRows {
    /// An open argument is an unsupported form.
    Refuse,
    /// An open argument reads as an unmapped argument.
    Admit,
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
        open_arguments: OpenArgumentRows,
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
        for (ordinal, row) in view.steps().iter().enumerate() {
            let source_node = row
                .source_node
                .as_ref()
                .ok_or_else(|| unsupported("protocol step"))?;
            let concrete = operation(package, input, source_node)?;
            let step_region = view
                .step_region(ordinal)
                .ok_or_else(|| unsupported("authored step source"))?;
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
        Ok(Self {
            name: view.name(),
            concrete_model,
            abstract_model,
            populations,
            objects,
            steps,
            occurrences,
        })
    }
}

impl read::sealed::Sealed for PackageRefinement<'_> {}
impl RefinementRead for PackageRefinement<'_> {
    fn member_view(&self) -> read::RefinementMemberView<'_> {
        read::RefinementMemberView::Package(self)
    }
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
