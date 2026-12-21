// SPDX-License-Identifier: AGPL-3.0-or-later
//! Render native plan refusal details through their existing legacy codec.

use super::{types, RunCause, Value};
use ix_trace_rs::implements;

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
pub(super) fn details(cause: &RunCause) -> serde_json::Result<types::Details<'static>> {
    let details = match cause {
        RunCause::PlanTimedPredicate(_) => cause
            .plan_timed_predicate_details()
            .map_or(types::Details::Empty {}, types::Details::Object),
        RunCause::PlanEncoding(original) => match original {
            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit) => {
                let mut fields = super::super::package_read_limit_details(limit, None);
                if let Some(locus) = limit.locus() {
                    let wire = super::wire_limits();
                    let locus = fsl_replay::OutcomeLocus::of(locus, wire.bounds, wire.storage)
                        .map_err(|stop| {
                            serde_json::Error::io(std::io::Error::other(
                                fsl_replay::spine::NativeRunResultError::Stopped(stop),
                            ))
                        })?;
                    fields.insert(
                        "locus".to_owned(),
                        serde_json::to_value(locus)?,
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
            .plan_transition_details()?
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
