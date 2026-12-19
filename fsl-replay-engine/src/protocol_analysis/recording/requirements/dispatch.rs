// SPDX-License-Identifier: AGPL-3.0-or-later
//! Route the original requirement selection to its canonical finite evaluator.

use super::super::{RecordingRefusal, RequirementRoute, RequirementRun, RequirementVerdict};
use ix_trace_rs::implements;

/// Read the original source or admitted-package requirement under its caller's limits.
///
/// # Errors
/// The original route's trace refusal, evaluation failure or cancellation.
#[implements("FR-895-AC-8", "FR-895-AC-68")]
pub fn monitor_requirement(
    run: RequirementRun<'_, '_>,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let RequirementRun {
        route,
        name,
        subject,
        closed,
        cancel,
        value_limits,
    } = run;
    let verdict = match route {
        RequirementRoute::Source { package, samples } => {
            super::source_requirement(package, name, subject, &samples, closed, cancel, value_limits)?
        }
        RequirementRoute::Package {
            owner,
            clause,
            key,
            records,
            budget,
        } => super::package::package_requirement(
            (owner, clause, key),
            &records,
            budget,
            name,
            closed,
            cancel,
            value_limits,
        )?,
    };
    match cancel.cause() {
        Some(cause) => Err(super::cancelled(cause)),
        None => Ok(verdict),
    }
}
