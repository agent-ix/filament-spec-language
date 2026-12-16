// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lend the package input's retained graph and native allowance to history preparation.

use filament_checked::model::operation::OperationTable;
use ix_trace_rs::implements;

use super::PackageModelInput;

impl PackageModelInput<'_> {
    /// Lend the retained checked graph, operation table and invocation allowance
    /// to the package refinement history reader.
    ///
    /// # Errors
    /// Returns the reader's original refusal, or a preparation failure if the
    /// invocation's required allowance cannot be borrowed.
    #[implements("FR-940-AC-67")]
    pub fn with_refinement_history_preparation<T, E>(
        &self,
        read: impl FnOnce(
            &fsl_package_base::wire_id::WireGraph,
            &OperationTable,
            &mut fsl_package_read::input_preparation::InputPreparation<'_>,
        ) -> Result<T, E>,
    ) -> Result<T, E>
    where
        E: From<fsl_package_read::input_preparation::InputPreparationFailure>,
    {
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
        let unavailable = || {
            InputPreparationFailure::Codec(
                fsl_package_base::wire_id::WireGraphPreparationError::Denied,
            )
        };
        let run = |budget| {
            let mut preparation = InputPreparation::new(
                budget,
                &self.preparation_cancel,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "refinement-history",
                },
            );
            read(&self.timed_keys, &self.operations, &mut preparation)
        };
        match &self.reference_budget {
            Some((budget, _)) => {
                let mut budget = budget.lock().map_err(|_| unavailable())?;
                run(Some(&mut *budget))
            }
            None if self.native_preparation_required => Err(unavailable().into()),
            None => run(None),
        }
    }
}
