// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyze presentation of settlement-owned per-step refinement records.

use fsl_eval::context::EvalContext;
use fsl_replay::settle::model_check::step_records as native;
pub use native::{
    StepRecordResult, StepSimulationItem, StepSimulationRecord, StepSimulationRefusal,
    StepSimulationSafety,
};

/// The original settled rows and their safety source, retained by their owner.
pub struct StepSimulationRecords {
    inner: native::StepSimulationRecords,
}

impl StepSimulationRecords {
    /// Read the original rows without replacing their source handles.
    pub fn records(&self) -> &[StepSimulationRecord] {
        self.inner.records()
    }

    /// Borrow the original aggregate or selected row safety value.
    pub fn safety(&self) -> StepSimulationSafety<'_> {
        self.inner.safety()
    }

    /// Encode each row under its same original owner, then consume only that
    /// parent's selected safety source. The output codec remains above Settle.
    pub fn into_outcome_items(
        mut self,
        ctx: &EvalContext<'_>,
    ) -> Result<
        (Vec<serde_json::Value>, fsl_replay::StepSimulationSettlement),
        fsl_replay::CauseCodecError,
    > {
        let (records, owner) = self.inner.output_parts();
        let wire = fsl_foundation::identity_text::WireLimits::new(ctx.bounds(), ctx.builder());
        let items = records
            .iter()
            .map(|record| match (record.native(), record.supplied()) {
                (Some(native), None) => {
                    fsl_replay::OutcomeItem::wire_from_terminal_using(native, owner, &wire)
                }
                (None, Some(supplied)) => {
                    fsl_replay::OutcomeItem::wire_from_terminal_using(supplied, owner, &wire)
                }
                _ => unreachable!(
                    "a settled row retains exactly its native or supplied storage owner"
                ),
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok((items, self.inner.into_safety()))
    }
}

/// Settle native row inputs in their canonical lower owner; Analyze keeps only
/// the higher-layer item-wire presentation.
pub fn settle_step_simulations(
    item: StepSimulationItem<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepSimulationRecords, StepSimulationRefusal> {
    native::settle_step_simulations(item, ctx).map(|inner| StepSimulationRecords { inner })
}
