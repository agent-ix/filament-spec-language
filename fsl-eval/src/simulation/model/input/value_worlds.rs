// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected dependency worlds remain owned by the original model input.

use super::*;
use ix_trace_rs::implements;

impl PackageModelInput<'_> {
    /// Lend complete signature facts read under this invocation's original context.
    ///
    /// # Errors
    /// The typed binding, native preparation or selection owner stops the read.
    #[implements("FR-752-AC-26", "FR-753-AC-11")]
    pub fn value_parameters_for(
        &self,
        declaring: &BarePackage<'_>,
        function: &fsl_package_read::analysis_view::ValueFunction,
        declaration: &OccurrenceKey,
    ) -> Result<
        Option<
            std::sync::Arc<[fsl_package_read::reader_protocol_projection::ReaderProtocolParameter]>,
        >,
        PendingPackageForm,
    > {
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
        if !self.original_binding_valid() {
            return Err(PendingPackageForm::InvalidBinding);
        }
        let world = self.value_world_for(declaring)?;
        let key = self.prepare_node_key(declaring, &function.node)?;
        if declaration.node() != &key
            || declaration.origin().role().as_str() != function.declaration.role.as_wire()
            || declaration.origin().ordinal() != function.declaration.ordinal
        {
            return Err(PendingPackageForm::InvalidBinding);
        }
        let unavailable = || {
            PendingPackageForm::from(InputPreparationFailure::Codec(
                fsl_package_base::wire_id::WireGraphPreparationError::Denied,
            ))
        };
        let (original, _) = self.reference_budget.as_ref().ok_or_else(unavailable)?;
        let mut budget = original.lock().map_err(|original| {
            PendingPackageForm::World(Box::new(
                fsl_package_read::SlotSelectionFailure::Fault(super::poisoned_input_lock(
                    "reference-budget",
                    original,
                ))
                .into(),
            ))
        })?;
        let mut preparation = InputPreparation::new(
            Some(&mut budget),
            &self.preparation_cancel,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "callable-signature-input",
            },
        );
        let owner = declaring as *const BarePackage<'_> as usize;
        let mut facts = self.value_parameters.lock().map_err(|original| {
            PendingPackageForm::World(Box::new(
                fsl_package_read::SlotSelectionFailure::Fault(super::poisoned_input_lock(
                    "value-parameters",
                    original,
                ))
                .into(),
            ))
        })?;
        preparation.work(1).map_err(InputPreparationFailure::from)?;
        for (candidate, occurrence, parameters) in facts.iter() {
            preparation.work(1).map_err(InputPreparationFailure::from)?;
            if *candidate == owner && occurrence == declaration {
                return Ok(Some(parameters.clone()));
            }
        }
        let parameters = declaring
            .value_function_parameters_in_world(function, declaration, &world, &mut preparation)
            .map_err(|original| match original {
                fsl_package_read::CallableReadFailure::InvalidBinding => {
                    PendingPackageForm::InvalidBinding
                }
                fsl_package_read::CallableReadFailure::Preparation(original) => {
                    PendingPackageForm::from(original)
                }
                fsl_package_read::CallableReadFailure::Selection(original) => {
                    PendingPackageForm::World(Box::new(original))
                }
            })?;
        let Some(parameters) = parameters else {
            return Ok(None);
        };
        preparation
            .storage(
                1,
                std::mem::size_of::<(
                    usize,
                    OccurrenceKey,
                    std::sync::Arc<
                        [fsl_package_read::reader_protocol_projection::ReaderProtocolParameter],
                    >,
                )>() as u128,
            )
            .map_err(InputPreparationFailure::from)?;
        let entry_bytes = facts
            .len()
            .checked_add(1)
            .and_then(|length| {
                length.checked_mul(std::mem::size_of::<(
                    usize,
                    OccurrenceKey,
                    std::sync::Arc<
                        [fsl_package_read::reader_protocol_projection::ReaderProtocolParameter],
                    >,
                )>())
            })
            .ok_or_else(|| {
                InputPreparationFailure::Codec(
                    fsl_package_base::wire_id::WireGraphPreparationError::SizeOverflow,
                )
            })?;
        let arc_bytes = parameters
            .len()
            .checked_mul(std::mem::size_of::<
                fsl_package_read::reader_protocol_projection::ReaderProtocolParameter,
            >())
            .and_then(|bytes| bytes.checked_add(2 * std::mem::size_of::<usize>()))
            .ok_or_else(|| {
                InputPreparationFailure::Codec(
                    fsl_package_base::wire_id::WireGraphPreparationError::SizeOverflow,
                )
            })?;
        for bytes in [entry_bytes, arc_bytes] {
            filament_contract_model::CheckedTraversalBudget::charge(
                &mut preparation,
                filament_contract_model::CheckedTraversalCharge::AllocationReservation {
                    bytes,
                    locus: filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::Package,
                        form: "callable-signature-input",
                    },
                },
            )
            .map_err(InputPreparationFailure::from)?;
        }
        facts.try_reserve_exact(1).map_err(|original| {
            InputPreparationFailure::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::Allocation(original),
            )
        })?;
        let parameters: std::sync::Arc<
            [fsl_package_read::reader_protocol_projection::ReaderProtocolParameter],
        > = parameters.into();
        facts.push((owner, declaration.clone(), parameters.clone()));
        Ok(Some(parameters))
    }

    /// Borrow the existing world of this admitted declaring document.
    ///
    /// # Errors
    /// Retains original binding, native preparation or world-read failures.
    #[implements("FR-752-AC-26")]
    pub fn value_world_for(
        &self,
        package: &BarePackage<'_>,
    ) -> Result<std::sync::Arc<fsl_package_read::BareWorld>, PendingPackageForm> {
        if !self.original_binding_valid() {
            return Err(PendingPackageForm::InvalidBinding);
        }
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
        let unavailable = || {
            PendingPackageForm::from(InputPreparationFailure::Codec(
                fsl_package_base::wire_id::WireGraphPreparationError::Denied,
            ))
        };
        let (original, _) = self.reference_budget.as_ref().ok_or_else(unavailable)?;
        let mut budget = original.lock().map_err(|original| {
            PendingPackageForm::World(Box::new(
                fsl_package_read::SlotSelectionFailure::Fault(super::poisoned_input_lock(
                    "reference-budget",
                    original,
                ))
                .into(),
            ))
        })?;
        let mut worlds = self.value_worlds.lock().map_err(|original| {
            PendingPackageForm::World(Box::new(
                fsl_package_read::SlotSelectionFailure::Fault(super::poisoned_input_lock(
                    "value-worlds",
                    original,
                ))
                .into(),
            ))
        })?;
        {
            let mut preparation = InputPreparation::new(
                Some(&mut budget),
                &self.preparation_cancel,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "model-test-value-world",
                },
            );
            preparation.work(1).map_err(InputPreparationFailure::from)?;
            if self.world.belongs_to(package) {
                return Ok(self.world.clone());
            }
            let mut admitted = false;
            for dependency in self.package.dependency_views() {
                preparation.work(1).map_err(InputPreparationFailure::from)?;
                admitted |= std::ptr::eq(dependency, package);
            }
            if !admitted {
                return Err(unavailable());
            }
            for world in worlds.iter() {
                preparation.work(1).map_err(InputPreparationFailure::from)?;
                if world.belongs_to(package) {
                    return Ok(world.clone());
                }
            }
            preparation
                .storage(
                    1,
                    std::mem::size_of::<std::sync::Arc<fsl_package_read::BareWorld>>() as u128,
                )
                .map_err(InputPreparationFailure::from)?;
        }
        let world = std::sync::Arc::new(
            package
                .world_with_native_budget(&mut budget)
                .map_err(|original| PendingPackageForm::World(Box::new(original)))?,
        );
        worlds.try_reserve(1).map_err(|source| {
            PendingPackageForm::from(InputPreparationFailure::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::Allocation(source),
            ))
        })?;
        worlds.push(world.clone());
        Ok(world)
    }
}
