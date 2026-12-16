// SPDX-License-Identifier: AGPL-3.0-or-later
//! Route the original requirement selection to its canonical finite evaluator.

use super::super::{RecordingRefusal, RequirementRoute, RequirementRun, RequirementVerdict};

/// Read the original source or admitted-package requirement under its caller's limits.
///
/// # Errors
/// The original route's trace refusal, evaluation failure or cancellation.
pub fn monitor_requirement(
    run: RequirementRun<'_, '_>,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let RequirementRun {
        route,
        name,
        subject,
        closed,
        cancel,
        accounting,
    } = run;
    let verdict = match route {
        RequirementRoute::Source { package, samples } => {
            super::source_requirement(package, name, subject, &samples, closed, cancel, accounting)?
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
            accounting,
        )?,
    };
    match cancel.cause() {
        Some(cause) => Err(super::cancelled(cause)),
        None => Ok(verdict),
    }
}
