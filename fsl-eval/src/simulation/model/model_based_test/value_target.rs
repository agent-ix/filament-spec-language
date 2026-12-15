// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected value metadata; generation and shrinking stay in the one tester.

use super::*;
use ix_trace_rs::implements;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_package_read::analysis_view::AnalysisView;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;

#[derive(Clone)]
enum Owner<'a> {
    Source(&'a fsl_package_base::CheckedPackage),
    Package {
        world: std::sync::Arc<fsl_package_read::BareWorld>,
        projection: std::sync::Arc<ReaderProtocolProjection>,
    },
}

#[derive(Clone)]
pub(super) struct ValueTarget<'a> {
    owner: Owner<'a>,
    name: String,
    parameters: Vec<(String, ValueType)>,
    parameter_nodes: Vec<NodeKey>,
}

impl<'a> ValueTarget<'a> {
    #[implements("FR-1039-AC-20")]
    pub(super) fn source(
        package: &'a fsl_package_base::CheckedPackage,
        identity: &NodeKey,
    ) -> Option<Self> {
        let function = package
            .checked()
            .functions()
            .callable_by_identity(identity)?;
        Some(Self {
            owner: Owner::Source(package),
            name: function_name(package, identity)?,
            parameters: function.parameters().to_vec(),
            parameter_nodes: package
                .checked()
                .semantic_graph()
                .node(identity)?
                .function_parameters()?
                .to_vec(),
        })
    }

    #[implements("FR-1039-AC-20", "FR-752-AC-26")]
    pub(super) fn prepare_package(
        input: &super::super::PackageModelInput<'_>,
        identity: &NodeKey,
        max_value_bits: Option<u64>,
    ) -> Result<Option<Self>, ModelBasedTestError> {
        for bare in std::iter::once(input.package()).chain(input.package().dependency_views()) {
            let Some(node) = bare
                .package()
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| bare.node_key(&node.node_id).as_ref() == Some(identity))
            else {
                continue;
            };
            let Some(declaration) = &node.declaration else {
                return Ok(None);
            };
            let qualified = declaration
                .qualified_name
                .iter()
                .map(AsRef::as_ref)
                .collect::<Vec<&str>>()
                .join("::");
            let Some(function) = bare
                .value_function(&qualified)
                .filter(|function| function.node == node.node_id)
            else {
                return Ok(None);
            };
            let declaration = OccurrenceKey::new(
                identity.clone(),
                filament_exact::Origin::new(
                    filament_exact::Role::new(function.declaration.role.as_wire()),
                    function.declaration.ordinal,
                ),
            );
            let parameters = input
                .value_parameters_for(bare, &function, &declaration)
                .map_err(|failure| ModelBasedTestError::PackageValueInput {
                    node: identity.clone(),
                    failure: Box::new(failure),
                })?
                .ok_or(ModelBasedTestError::Unspelled)?;
            super::validate_value_bound(
                parameters.iter().map(|parameter| &parameter.value_type),
                max_value_bits,
            )
            .map_err(super::entry_error)?;
            let world = input.value_world_for(bare).map_err(|failure| {
                ModelBasedTestError::PackageValueInput {
                    node: identity.clone(),
                    failure: Box::new(failure),
                }
            })?;
            let projection = {
                let (original, _) = input
                    .model_test_reference_budget()
                    .ok_or_else(|| super::request_error(super::refuse_binding("package")))?;
                let mut budget = original.lock().map_err(|original| {
                    ModelBasedTestError::Fault(super::super::input::poisoned_input_lock(
                        "reference-budget",
                        original,
                    ))
                })?;
                let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
                    Some(&mut budget),
                    input.model_test_cancel(),
                    filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::Package,
                        form: "model-test-value-body",
                    },
                );
                let projection = bare
                    .project_value_function_in_world(
                        &function,
                        &declaration,
                        &world,
                        &mut preparation,
                    )
                    .map_err(|failure| ModelBasedTestError::PackageValueInput {
                        node: identity.clone(),
                        failure: Box::new(match failure {
                            fsl_package_read::CallableReadFailure::InvalidBinding => {
                                super::super::PendingPackageForm::InvalidBinding
                            }
                            fsl_package_read::CallableReadFailure::Preparation(original) => {
                                super::super::PendingPackageForm::from(original)
                            }
                            fsl_package_read::CallableReadFailure::Selection(original) => {
                                super::super::PendingPackageForm::World(Box::new(original))
                            }
                        }),
                    })?
                    .ok_or(ModelBasedTestError::Unspelled)?;
                projection
                    .selected_function()
                    .ok_or(ModelBasedTestError::Unspelled)?;
                let bytes = std::mem::size_of::<ReaderProtocolProjection>()
                    + 2 * std::mem::size_of::<usize>();
                let retain =
                    preparation.storage(1, bytes as u128).and_then(|()| {
                        filament_contract_model::CheckedTraversalBudget::charge(&mut preparation,
                        filament_contract_model::CheckedTraversalCharge::AllocationReservation {
                            bytes,
                            locus: filament_contract_model::NativeJoinLocus {
                                source: filament_contract_model::NativeJoinLocusSource::Package,
                                form: "model-test-value-body",
                            },
                        })
                    });
                retain.map_err(|failure| ModelBasedTestError::PackageValueInput {
                    node: identity.clone(),
                    failure: Box::new(super::super::PendingPackageForm::from(
                        fsl_package_read::input_preparation::InputPreparationFailure::from(failure),
                    )),
                })?;
                std::sync::Arc::new(projection)
            };
            return Ok(Some(Self {
                name: String::new(),
                parameters: Vec::new(),
                parameter_nodes: Vec::new(),
                owner: Owner::Package { world, projection },
            }));
        }
        Ok(None)
    }

    pub(super) fn name(&self) -> &str {
        match &self.owner {
            Owner::Source(_) => &self.name,
            Owner::Package { projection, .. } => {
                projection
                    .selected_function()
                    .expect("the complete private target retains its selected function")
                    .name
            }
        }
    }
    fn package_function(
        &self,
    ) -> Option<fsl_package_read::reader_protocol_projection::ReaderProtocolFunction<'_>> {
        match &self.owner {
            Owner::Source(_) => None,
            Owner::Package { projection, .. } => projection.selected_function(),
        }
    }
    pub(super) fn parameters(&self) -> impl Iterator<Item = (&String, &ValueType)> {
        self.parameters
            .iter()
            .map(|(name, value_type)| (name, value_type))
            .chain(
                self.package_function()
                    .into_iter()
                    .flat_map(|function| function.parameters)
                    .map(|parameter| (&parameter.name, &parameter.value_type)),
            )
    }
    pub(super) fn parameter_count(&self) -> usize {
        self.parameters.len()
            + self
                .package_function()
                .map_or(0, |function| function.parameters.len())
    }
    fn parameter_nodes(&self) -> impl Iterator<Item = &NodeKey> {
        self.parameter_nodes.iter().chain(
            self.package_function()
                .into_iter()
                .flat_map(|function| function.parameters)
                .map(|parameter| &parameter.node),
        )
    }
    pub(super) fn types(&self) -> &TypeEnvironment {
        match &self.owner {
            Owner::Source(package) => package.checked().scope().types(),
            Owner::Package { world, .. } => world.types(),
        }
    }

    #[implements("FR-1039-AC-20")]
    pub(super) fn evaluate(
        &self,
        function: &QualifiedName,
        assignment: &[Value],
        limits: filament_exact::ScalarLimits,
    ) -> Result<filament_eval::Evaluation, ModelBasedTestError> {
        let mut meter = Meter::new(limits);
        let objects = ObjectEnvironment::default();
        match &self.owner {
            Owner::Source(package) => {
                package.call(function, assignment.to_vec(), &objects, &mut meter)
            }
            Owner::Package { world, projection } => crate::value::call_prepared_package_function(
                world,
                projection,
                assignment.to_vec(),
                &objects,
                &mut meter,
            ),
        }
        .map_err(Into::into)
    }

    pub(super) fn locus(
        &self,
        location: &filament_semantic_value::location::ExpressionLocation,
    ) -> Option<OccurrenceKey> {
        match &self.owner {
            Owner::Source(package) => expression_locus(package, location),
            Owner::Package { projection, .. } => {
                let mut matches = projection
                    .located_applications()
                    .filter(|(at, _)| *at == location)
                    .map(|(_, occurrence)| occurrence.clone());
                let only = matches.next()?;
                matches.next().is_none().then_some(only)
            }
        }
    }

    pub(super) fn typed_assignment(
        &self,
        values: &[Value],
    ) -> Result<Vec<ModelBasedAssignedValue>, ModelBasedTestError> {
        if self.parameter_count() != values.len() {
            return Err(ModelBasedTestError::Unspelled);
        }
        self.parameter_nodes()
            .zip(values)
            .map(|(parameter, value)| {
                Ok(ModelBasedAssignedValue {
                    parameter: parameter.clone(),
                    value: super::super::typed_value_json(value, self.types(), &[], &[])
                        .ok_or(ModelBasedTestError::Unspelled)?,
                })
            })
            .collect()
    }
}
