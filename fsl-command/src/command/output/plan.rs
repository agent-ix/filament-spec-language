// SPDX-License-Identifier: AGPL-3.0-or-later
//! Render native plan refusal details through their existing legacy codec.

use super::{types, RunCause, Value};
use ix_trace_rs::implements;

/// Failure while rendering a plan failure's details.
#[derive(Debug)]
pub(super) enum PlanDetailsError {
    /// Bounded locus rendering stopped; callers must preserve this stop.
    Stopped(filament_exact::Stop),
    /// A non-key detail could not be serialized.
    Serialization(serde_json::Error),
}

#[implements("FR-286-AC-43", "FR-1012-AC-19")]
pub(super) fn original_code(cause: &RunCause) -> Option<&'static str> {
    cause
        .plan_timed_predicate_catalog()
        .or_else(|| cause.plan_transition_catalog())
        .map(|original| original.code())
}

#[implements("FR-286-AC-43", "FR-259-AC-7", "FR-1012-AC-19")]
pub(super) fn cause(cause: &RunCause) -> Option<&str> {
    use fsl_foundation::diagnostic::EncodingRefusal;

    match cause {
        RunCause::PlanTimedPredicate(_) => cause
            .plan_timed_predicate_catalog()
            .map(|original| original.cause()),
        RunCause::PlanTransition(_) | RunCause::PlanTransitionIdentity(_) => cause
            .plan_transition_catalog()
            .map(|original| original.cause()),
        RunCause::PlanEncoding(original) => Some(match original {
            EncodingRefusal::Limit(limit) => limit.kind().catalog_cause(),
            EncodingRefusal::Allocation { .. } => "allocation-failed",
            EncodingRefusal::NoEncoding(_) => "invalid-value",
        }),
        RunCause::PlanStorageCapacity { .. } => Some("reservation-size-overflow"),
        _ => None,
    }
}

#[implements("FR-286-AC-43", "FR-1012-AC-19")]
pub(super) fn details(
    cause: &RunCause,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<types::Details<'static>, PlanDetailsError> {
    let details = match cause {
        RunCause::PlanTimedPredicate(_) => cause
            .plan_timed_predicate_details()
            .map_or(types::Details::Empty {}, types::Details::Object),
        RunCause::PlanEncoding(original) => match original {
            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit) => {
                let mut fields = super::super::package_read_limit_details(limit, None);
                if let Some(locus) = limit.locus() {
                    fields.insert(
                        "locus".to_owned(),
                        serde_json::to_value(
                            fsl_replay::OutcomeLocus::of(locus, bounds, storage)
                                .map_err(PlanDetailsError::Stopped)?,
                        )
                        .map_err(PlanDetailsError::Serialization)?,
                    );
                }
                types::Details::Object(fields)
            }
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested } => {
                types::Details::Object(fsl_replay::outcome::native_allocation_details(
                    *requested, None,
                ))
            }
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => types::Details::Empty {},
        },
        RunCause::PlanTransition(_) | RunCause::PlanTransitionIdentity(_) => cause
            .plan_transition_details()
            .map_err(PlanDetailsError::Serialization)?
            .map_or(types::Details::Empty {}, types::Details::Object),
        RunCause::PlanStorageCapacity { requested } => {
            types::Details::Object(serde_json::Map::from_iter([(
                "requested".to_owned(),
                Value::String(requested.to_string()),
            )]))
        }
        _ => types::Details::Empty {},
    };
    Ok(details)
}
