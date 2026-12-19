// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owned checked-call evidence of the applications an observing call completed
//! (FR-090).

use filament_eval::{CallFailure, Evaluation, FamilyOutcome};
use filament_exact::{LimitKind, Needed, Stop, Value};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::loss::LocatedLoss;

/// Explicit whole-call limits for application observation.
#[derive(Clone, Copy, Debug)]
pub struct ApplicationObservationOptions {
    /// Maximum number of function bodies evaluated, including the root call.
    pub function_case_limit: u64,
}

/// Owned evidence returned even when a checked call fails.
#[must_use = "the report owns the call result"]
pub struct ApplicationObservation {
    /// The actual result, without cloning or projecting family-owned causes.
    pub evaluation: Result<Evaluation, CallFailure>,
    /// Completed checked applications and their values, in execution order.
    pub observed: Vec<(Location, Value)>,
    /// A called dependency body was unavailable in this package.
    pub unavailable_imported_call: bool,
    /// Function bodies evaluated by this call and its nested calls.
    pub function_evaluations: u64,
    /// The case limit prevented a body evaluation.
    pub function_case_limit_reached: bool,
}

impl ApplicationObservation {
    /// Borrow the actual outcome, absent when the call failed.
    pub fn outcome(&self) -> Option<&FamilyOutcome<Value>> {
        self.evaluation
            .as_ref()
            .ok()
            .map(|evaluation| &evaluation.outcome)
    }

    /// Borrow the actual ordered losses, absent when the call failed.
    pub fn losses(&self) -> Option<&[LocatedLoss]> {
        self.evaluation
            .as_ref()
            .ok()
            .map(|evaluation| evaluation.losses.as_slice())
    }

    /// Consume the report and return its actual evaluation or call failure.
    pub fn into_evaluation(self) -> Result<Evaluation, CallFailure> {
        self.evaluation
    }
}

/// Borrowed evidence sinks used only by the shared machine.
pub(super) struct ApplicationObserver<'a> {
    pub observed: &'a mut Vec<(Location, Value)>,
    pub unavailable_imported_call: &'a mut bool,
    pub function_case_limit: u64,
    pub function_evaluations: &'a mut u64,
    pub function_case_limit_reached: &'a mut bool,
}

/// The stop of a function body that would be the `limit + 1`th evaluated by
/// one observing call. The case limit counts bodies as live frames of the
/// call, so it is reported as the live-occurrence limit it bounds.
pub(super) const fn function_case_stop(limit: u64) -> Stop {
    Stop::ValueLimit {
        limit: LimitKind::LiveOccurrences,
        bound: limit,
        needed: Needed::Exact(limit.saturating_add(1)),
    }
}
