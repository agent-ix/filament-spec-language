// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lend the package input's retained graph to history preparation.

use filament_checked::model::operation::OperationTable;
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::implements;

use super::PackageModelInput;

impl PackageModelInput<'_> {
    /// Lend the retained checked graph and operation table to the package
    /// refinement history reader, under the caller's bounds and storage.
    ///
    /// # Errors
    /// Returns the reader's original refusal.
    #[implements("FR-940-AC-67")]
    pub fn with_refinement_history_preparation<T, E>(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        read: impl FnOnce(
            &fsl_package_base::wire_id::WireGraph,
            &OperationTable,
            &mut fsl_package_read::input_preparation::InputPreparation<'_>,
        ) -> Result<T, E>,
    ) -> Result<T, E> {
        let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "refinement-history",
            },
        );
        read(&self.timed_keys, &self.operations, &mut preparation)
    }
}
