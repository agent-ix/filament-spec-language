// SPDX-License-Identifier: AGPL-3.0-or-later
//! One record domain for newly constructed send payloads and event records.

use filament_exact::{Value, ValueType};
use ix_trace_rs::implements;

use super::program::Record;
use super::steps::Reader;
use super::{broken, MemoryModel, ProtocolSystem};
use crate::context::EvalContext;
use crate::simulation::model::{CandidateCount, ModelSimState};
use crate::simulation::ExpansionFailure;
use crate::value::record_targets;

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    #[implements("FR-206-AC-14", "FR-206-AC-15")]
    pub(super) fn record_candidates(
        &self,
        reader: Reader<'_>,
        record: &Record<'_>,
        observed: &ModelSimState,
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Vec<Value>>, ExpansionFailure> {
        let targets = if !matches!(record.record_type, ValueType::Composite(_)) {
            Vec::new()
        } else if let Some(body) = record.constraint {
            let frame = self.frame(reader.instance, reader.path, reader.node, ctx)?;
            record_targets::targets(
                body.root(),
                record.slot,
                |slot| {
                    (slot != record.slot)
                        .then(|| frame.get(slot)?.as_ref())
                        .flatten()
                },
                self.model.types(),
                ctx,
            )?
        } else if let Some((slot, binder)) = self
            .package_program
            .as_ref()
            .and_then(|program| program.controls.get(&reader.node))
            .and_then(|control| control.constraint.as_ref().zip(control.binder_key.as_ref()))
        {
            let package = self
                .model
                .input()
                .package_owner()
                .ok_or_else(broken)?
                .package();
            let mut frame = self.frame(reader.instance, reader.path, reader.node, ctx)?;
            if let Some(slot) = frame.get_mut(record.slot) {
                *slot = None;
            }
            record_targets::package_targets(
                package,
                slot,
                binder,
                &self.program.package_binder_keys,
                &frame,
                self.model.types(),
                ctx,
            )?
        } else {
            Vec::new()
        };
        self.model
            .record_values(&record.record_type, observed, budget, &targets, ctx)
    }
}
