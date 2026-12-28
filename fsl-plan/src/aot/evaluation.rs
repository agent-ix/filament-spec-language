// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settle generated execution through the shared interpreter outcome types.

use filament_eval::{CallFailure, Evaluation, FamilyOutcome, FamilyResult, StopRecord};
use filament_exact::{Cancel, Outcome, Refusal, SemanticStop, Stop, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::loss::LocatedLoss;
use fsl_eval::context::EvalContext;

use super::ExecutionHalt;

/// A returned exact value, or the stop incurred while retaining that value.
pub type Returned = Result<Value, (Stop, Box<StopRecord>)>;

/// Convert a generated entry's value or halt to the execution seam outcome.
pub fn finish(
    returned: Result<Returned, ExecutionHalt>,
    site: &ExpressionLocation,
    losses: Vec<LocatedLoss>,
    peak_live_occurrences: u64,
) -> Result<Evaluation, CallFailure> {
    match returned {
        Ok(Ok(value)) => Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(value)),
            location: None,
            losses,
            stop: None,
            peak_live_occurrences,
        }),
        Ok(Err((stop, record))) => stopped(stop, Some(site.clone()), record, peak_live_occurrences),
        Err(ExecutionHalt::Stop(stop, location, record)) => {
            stopped(stop, Some(location), record, peak_live_occurrences)
        }
        Err(ExecutionHalt::MalformedNumber(stop, operation, location, mut record)) => {
            record.operation = Some(operation);
            stopped(stop, Some(location), record, peak_live_occurrences)
        }
        Err(ExecutionHalt::FamilyRefused(cause, location, record)) => Ok(Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)),
            location: Some(location),
            losses,
            stop: Some(record),
            peak_live_occurrences,
        }),
        Err(ExecutionHalt::FamilyIncomplete(cause, location, record)) => Ok(Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)),
            location: Some(location),
            losses,
            stop: Some(record),
            peak_live_occurrences,
        }),
        Err(ExecutionHalt::Fault(invariant)) => {
            Err(CallFailure::Fault(InternalFault::new("FR-560", invariant)))
        }
    }
}

/// Preserve the typed semantic stop and reject an internal checked invariant.
pub fn stopped(
    stop: Stop,
    location: Option<ExpressionLocation>,
    record: Box<StopRecord>,
    peak_live_occurrences: u64,
) -> Result<Evaluation, CallFailure> {
    if let Stop::Semantic(SemanticStop::Refused(Refusal::CheckedInvariant { cause })) = stop {
        return Err(CallFailure::Fault(InternalFault::from_kernel(
            "S6a",
            "checked-program-invariant",
            cause,
        )));
    }
    Ok(Evaluation {
        outcome: FamilyOutcome::Evaluated(Outcome::Stopped(stop)),
        location,
        losses: Vec::new(),
        stop: Some(record),
        peak_live_occurrences,
    })
}

/// Settle a stop before execution, when cancellation is a call failure.
pub fn stopped_before_entry(
    stop: Stop,
    site: &ExpressionLocation,
    exec: &EvalContext<'_>,
    peak_live_occurrences: u64,
) -> Result<Evaluation, CallFailure> {
    if let Stop::Cancelled { cause } = stop {
        return Err(CallFailure::Cancelled(cause));
    }
    let record = Box::new(exec.stop_record(Some(&stop), None));
    stopped(stop, Some(site.clone()), record, peak_live_occurrences)
}

/// Poll the request's cancellation handle on both sides of the result copy.
pub fn copy_result<T>(cancel: &Cancel, copy: impl FnOnce() -> Result<T, Stop>) -> Result<T, Stop> {
    let poll = || {
        cancel
            .cause()
            .map_or(Ok(()), |cause| Err(Stop::Cancelled { cause }))
    };
    poll()?;
    let value = copy()?;
    poll()?;
    Ok(value)
}
