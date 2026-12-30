// SPDX-License-Identifier: AGPL-3.0-or-later
//! Attach checked expression locations to shared executor stops for Rust callers.

use filament_eval::StopRecord;
use filament_exact::Stop;
use filament_semantic_value::catalog::CatalogCoded;
use filament_semantic_value::incomplete::UnavailableObservation;
use filament_semantic_value::location::ExpressionLocation;

use crate::executor::{Executor, Halt};
use crate::executor_data::OperandMeta;

/// A located operation stop or fault returned by the generated Rust body.
pub enum ExecutionHalt {
    /// A kernel stop with the operation location, frame stack and dispatch.
    Stop(Stop, ExpressionLocation, Box<StopRecord>),
    /// A malformed text conversion with its checked catalog identity.
    MalformedNumber(Stop, &'static str, ExpressionLocation, Box<StopRecord>),
    /// A semantic refusal owned by an evaluation family.
    FamilyRefused(Box<dyn CatalogCoded>, ExpressionLocation, Box<StopRecord>),
    /// A semantic incomplete result from a collection operation.
    FamilyIncomplete(
        Box<UnavailableObservation>,
        ExpressionLocation,
        Box<StopRecord>,
    ),
    /// A backend invariant broke.
    Fault(&'static str),
}

impl Executor<'_, '_> {
    pub(super) fn invoke_aot(
        &mut self,
        meta: &OperandMeta,
        operands: (i64, i64),
        operation: impl FnOnce(&mut Self, &ExpressionLocation) -> Result<i64, Halt>,
    ) -> Result<i64, ExecutionHalt> {
        let location = &meta.location;
        let stopped = |state: &Self, stop, location: &ExpressionLocation| {
            let record = state.stop_record(Some(&stop));
            ExecutionHalt::Stop(stop, location.clone(), record)
        };
        self.dispatch()
            .map_err(|stop| stopped(self, stop, location))?;
        if let Some((stop, location)) = self.operand_refusal_meta(meta, operands) {
            return Err(stopped(self, stop, &location));
        }
        operation(self, location).map_err(|halt| match halt {
            Halt::Stop(stop) => stopped(self, stop, location),
            Halt::MalformedNumber(stop, operation) => ExecutionHalt::MalformedNumber(
                stop,
                operation,
                location.clone(),
                self.stop_record(None),
            ),
            Halt::LocatedStop(stop, location) => stopped(self, stop, &location),
            Halt::FamilyRefused(cause) => {
                ExecutionHalt::FamilyRefused(cause, location.clone(), self.stop_record(None))
            }
            Halt::FamilyIncomplete(cause) => {
                ExecutionHalt::FamilyIncomplete(cause, location.clone(), self.stop_record(None))
            }
            // Attribute access can produce this halt, but is absent from the portable plan.
            Halt::FamilyUndefined(_) => ExecutionHalt::Fault("aot-unprojected-family-undefined"),
            Halt::Fault(invariant) => ExecutionHalt::Fault(invariant),
        })
    }
}
