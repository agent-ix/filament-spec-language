// SPDX-License-Identifier: AGPL-3.0-or-later
//! Route the original requirement selection to its canonical finite evaluator.

use super::super::{RecordingRefusal, RequirementRoute, RequirementRun, RequirementVerdict};
use ix_trace_rs::implements;

/// Read the original source or admitted-package requirement under the caller's
/// route.
///
/// # Errors
/// The original route's trace refusal, evaluation failure or the route's stop.
#[implements("FR-895-AC-8", "FR-895-AC-68")]
pub fn monitor_requirement(
    run: RequirementRun<'_, '_, '_>,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let RequirementRun {
        route,
        name,
        subject,
        closed,
        ctx,
    } = run;
    let verdict = match route {
        RequirementRoute::Source { package, samples } => {
            super::source_requirement(package, name, subject, &samples, closed, ctx)?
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
            (name, closed),
            ctx,
        )?,
    };
    match ctx.bounds().cancel().cause() {
        Some(cause) => Err(super::cancelled(cause)),
        None => Ok(verdict),
    }
}
