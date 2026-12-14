// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected dependency worlds remain owned by the original model input.

use super::*;

impl PackageModelInput<'_> {
    pub(in crate::simulation::model) fn value_world_for(
        &self,
        package: &BarePackage<'_>,
    ) -> Result<std::sync::Arc<fsl_package_read::BareWorld>, PendingPackageForm> {
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
        let unavailable = || {
            PendingPackageForm::Preparation(InputPreparationFailure::Codec(
                fsl_package_base::wire_id::WireGraphPreparationError::Denied,
            ))
        };
        let (original, _) = self.reference_budget.as_ref().ok_or_else(unavailable)?;
        let mut budget = original.lock().map_err(|_| unavailable())?;
        let mut worlds = self.value_worlds.lock().map_err(|_| unavailable())?;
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
                .map_err(PendingPackageForm::World)?,
        );
        worlds.try_reserve(1).map_err(|source| {
            PendingPackageForm::Preparation(InputPreparationFailure::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::Allocation(source),
            ))
        })?;
        worlds.push(world.clone());
        Ok(world)
    }
}
