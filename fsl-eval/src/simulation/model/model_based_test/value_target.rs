// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected value metadata; generation and shrinking stay in the one tester.

use super::*;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use ix_trace_rs::implements;

#[derive(Clone)]
enum Owner<'a> {
    Source(&'a fsl_package_base::CheckedPackage),
    Package {
        world: std::sync::Arc<fsl_package_read::BareWorld>,
        projection: std::sync::Arc<ReaderProtocolProjection>,
    },
}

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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        let Some(function) = package.checked().functions().callable_by_identity(identity) else {
            return Ok(None);
        };
        let (Some(name), Some(parameter_nodes)) = (
            function_name(package, identity),
            package
                .checked()
                .semantic_graph()
                .node(identity)
                .and_then(|node| node.function_parameters()),
        ) else {
            return Ok(None);
        };
        let parameters = function
            .parameters()
            .iter()
            .map(|(name, value_type)| {
                Ok((name.clone(), value_type.checked_copy(bounds, storage)?))
            })
            .collect::<Result<Vec<_>, Stop>>()?;
        Ok(Some(Self {
            owner: Owner::Source(package),
            name,
            parameters,
            parameter_nodes: parameter_nodes.to_vec(),
        }))
    }

    #[implements("FR-1039-AC-20", "FR-752-AC-26")]
    pub(super) fn prepare_package(
        input: &super::super::PackageModelInput<'_>,
        bare: &fsl_package_read::BarePackage<'_>,
        function: &fsl_package_read::analysis_view::ValueFunction,
        declaration: &OccurrenceKey,
        max_value_bits: Option<u64>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ModelBasedTestError> {
        let identity = declaration.node();
        let parameters = input
            .value_parameters_for(bare, function, declaration, bounds, storage)
            .map_err(|failure| super::package_input(identity, failure))?
            .ok_or(ModelBasedTestError::Unspelled)?;
        super::validate_value_bound(
            parameters.iter().map(|parameter| &parameter.value_type),
            max_value_bits,
        )
        .map_err(super::entry_error)?;
        let world = input
            .value_world_for(bare, bounds, storage)
            .map_err(|failure| super::package_input(identity, failure))?;
        let projection = {
            let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
                bounds,
                storage,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "model-test-value-body",
                },
            );
            let projection = bare
                .project_value_function_in_world(function, declaration, &world, &mut preparation)
                .map_err(|failure| {
                    super::package_input(
                        identity,
                        match failure {
                            fsl_package_read::CallableReadFailure::Selection(
                                fsl_package_read::BareSelectionFailure::Slot(
                                    fsl_package_read::SlotSelectionFailure::Stopped(stop),
                                ),
                            ) => return stop.into(),
                            fsl_package_read::CallableReadFailure::InvalidBinding => {
                                super::super::PendingPackageForm::InvalidBinding
                            }
                            fsl_package_read::CallableReadFailure::Preparation(original) => {
                                super::super::PendingPackageForm::from(original)
                            }
                            fsl_package_read::CallableReadFailure::Selection(original) => {
                                super::super::PendingPackageForm::World(Box::new(original))
                            }
                        },
                    )
                })?
                .ok_or(ModelBasedTestError::Unspelled)?;
            projection
                .selected_function()
                .ok_or(ModelBasedTestError::Unspelled)?;
            let bytes =
                std::mem::size_of::<ReaderProtocolProjection>() + 2 * std::mem::size_of::<usize>();
            preparation.storage(1, bytes as u128)?;
            std::sync::Arc::new(projection)
        };
        Ok(Self {
            name: String::new(),
            parameters: Vec::new(),
            parameter_nodes: Vec::new(),
            owner: Owner::Package { world, projection },
        })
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<filament_eval::Evaluation, ModelBasedTestError> {
        let objects = ObjectEnvironment::default();
        let arguments = super::copied_values(assignment, ctx)?;
        match &self.owner {
            Owner::Source(package) => package.call(function, arguments, &objects, ctx),
            Owner::Package { world, projection } => crate::value::call_prepared_package_function(
                world,
                projection,
                arguments,
                &objects,
                ctx,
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
