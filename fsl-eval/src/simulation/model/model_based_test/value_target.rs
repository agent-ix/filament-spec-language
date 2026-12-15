// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected value metadata; generation and shrinking stay in the one tester.

use super::*;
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
            let projection = bare
                .project_value_function_in_world(&function, &world)
                .map_err(|failure| ModelBasedTestError::PackageValueInput {
                    node: identity.clone(),
                    failure: Box::new(super::super::PendingPackageForm::World(failure)),
                })?
                .ok_or(ModelBasedTestError::Unspelled)?;
            let selected = projection
                .selected_function()
                .ok_or(ModelBasedTestError::Unspelled)?;
            return Ok(Some(Self {
                name: selected.name.to_owned(),
                parameters: selected
                    .parameters
                    .iter()
                    .map(|parameter| (parameter.name.clone(), parameter.value_type.clone()))
                    .collect(),
                parameter_nodes: selected
                    .parameters
                    .iter()
                    .map(|parameter| parameter.node.clone())
                    .collect(),
                owner: Owner::Package {
                    world,
                    projection: std::sync::Arc::new(projection),
                },
            }));
        }
        Ok(None)
    }

    pub(super) fn name(&self) -> &str {
        &self.name
    }
    pub(super) fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }
    pub(super) fn types(&self) -> &TypeEnvironment {
        match &self.owner {
            Owner::Source(package) => package.checked().scope().types(),
            Owner::Package { world, .. } => world.types(),
        }
    }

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
        if self.parameter_nodes.len() != values.len() {
            return Err(ModelBasedTestError::Unspelled);
        }
        self.parameter_nodes
            .iter()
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
