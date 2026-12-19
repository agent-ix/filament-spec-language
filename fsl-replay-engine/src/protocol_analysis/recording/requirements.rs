// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recording requirements over the original checked finite sample subject.

use super::{RecordingCause, RecordingRefusal, RecordingVerdict, RequirementVerdict};
use fsl_replay_spine::spine::temporal_verdict::{TemporalUndefinedCause, TemporalVerdict};
use ix_trace_rs::implements;

mod dispatch;
mod package;
pub use dispatch::monitor_requirement;

pub(super) fn cancelled(cause: filament_exact::CancelCause) -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(super::NativeProtocolPrefixRefusal::Cancelled(cause))
}

/// The refusal of a stop record: a deadline or cancel is the cancellation
/// refusal of the route, any other stop its own limit refusal. A stop is never
/// a verdict of the requirement.
pub(super) fn stopped(record: &fsl_foundation::stop_record::StopRecord) -> RecordingRefusal {
    use fsl_foundation::stop_record::StopCause;
    match record.cause {
        StopCause::Deadline => cancelled(filament_exact::CancelCause::Deadline),
        StopCause::Cancelled => cancelled(filament_exact::CancelCause::Requested),
        _ => RecordingRefusal::limit(
            "requirement-stopped",
            format!("the requirement evaluation stopped at {:?}", record.setting),
        ),
    }
}

fn source_failure(name: &str) -> RecordingRefusal {
    RecordingRefusal::fault(
        "requirement-evaluation",
        format!("requirement `{name}` could not be evaluated"),
    )
}

fn source_input_refusal(name: &str) -> RecordingRefusal {
    RecordingRefusal::new(
        "invalid-value",
        format!("requirement `{name}` refused the recording samples"),
        None,
    )
}

fn non_temporal(name: &str, disposition: impl std::fmt::Display) -> RecordingRefusal {
    RecordingRefusal::fault(
        "requirement-evaluation",
        format!("requirement `{name}` produced no temporal verdict: {disposition}"),
    )
}

/// Read the original checked source clause without compiling or emitting it again.
///
/// # Errors
/// Preserves sample admission, condition conversion, atom naming and cancellation order.
#[implements("FR-895-AC-67", "FR-895-AC-68", "FR-895-AC-72", "FR-895-AC-73")]
fn source_requirement(
    package: &fsl_package::CheckedPackage,
    name: &str,
    subject: filament_exact::ValueType,
    samples: &[filament_exact::Value],
    closed: bool,
    cancel: &filament_exact::Cancel,
    accounting: filament_exact::ValueLimits,
) -> Result<RequirementVerdict, RecordingRefusal> {
    use crate::source_finite_subject::{
        run_source_subject, SourceSubjectRefusal, SubjectInput, SubjectSamples,
    };
    use fsl_replay_spine::spine::call::{convert_outcome, RunRefusal};

    let bounds = fsl_replay_spine::route::route_bounds(accounting, cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    if let Some(cause) = cancel.cause() {
        return Err(cancelled(cause));
    }
    let node = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
        .ok_or_else(|| source_failure(name))?;
    // The monitor's subject check precedes its evaluator and post-run cancel check.
    if !fsl_eval::temporal::samples_subject_admitted(node.clause(), false) {
        return Err(source_input_refusal(name));
    }
    let native = run_source_subject(
        package,
        name,
        &subject,
        SubjectInput::Finite(SubjectSamples::Values(samples)),
        fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
        &exec,
    );
    let candidate = match native {
        Err(SourceSubjectRefusal::Stopped(record)) => Err(stopped(&record)),
        Err(SourceSubjectRefusal::MissingName) => Err(source_failure(name)),
        Err(SourceSubjectRefusal::InvalidValue) => Err(source_input_refusal(name)),
        Ok(native) => {
            let crate::source_finite_subject::SourceSubjectRun {
                result,
                inactive,
                undefined_atom,
                refused,
                usage: _usage,
                ..
            } = native;
            match (refused, result) {
                (
                    Some(evaluation),
                    Err(fsl_eval::temporal::TemporalRefusal::ConditionRefused { .. }),
                ) => match convert_outcome(evaluation, package.checker_record(), &[]) {
                    Ok(outcome) => Err(non_temporal(name, format!("Evaluate({outcome:?})"))),
                    Err(refusal) => match *refusal {
                        RunRefusal::Fault(_) | RunRefusal::SourceNotSupplied { .. } => {
                            Err(source_failure(name))
                        }
                        other => Err(non_temporal(name, format!("ArgumentRefusal({other:?})"))),
                    },
                },
                (_, Ok(_)) if inactive => Ok(TemporalVerdict::Inactive),
                (_, Ok(outcome)) => Ok(crate::source_finite_subject::map_outcome(
                    outcome,
                    undefined_atom,
                )),
                (_, Err(_)) => Err(source_failure(name)),
            }
        }
    };
    // The source monitor observes cancellation after evaluation and before record diagnostics.
    if let Some(cause) = cancel.cause() {
        return Err(cancelled(cause));
    }
    let verdict = candidate?;
    if let TemporalVerdict::Undefined {
        cause: TemporalUndefinedCause::InsufficientData { atom, .. },
        ..
    } = &verdict
    {
        // The original recording monitor supplies no source files. Naming is still fallible.
        crate::source_atom::render_clause_atom(package, &[], name, *atom)
            .map_err(|_| source_failure(name))?;
    }
    temporal_verdict(name, &verdict, closed, cancel)
}

/// Interpret the native verdict after the route's original report diagnostics.
#[implements(
    "FR-895-AC-8",
    "FR-895-AC-67",
    "FR-895-AC-68",
    "FR-895-AC-72",
    "FR-895-AC-73"
)]
fn temporal_verdict(
    name: &str,
    verdict: &TemporalVerdict,
    closed: bool,
    cancel: &filament_exact::Cancel,
) -> Result<RequirementVerdict, RecordingRefusal> {
    use TemporalVerdict as V;
    if let Some(cause) = cancel.cause() {
        if !matches!(verdict, V::Holds | V::Violated { .. } | V::Inactive) {
            return Err(cancelled(cause));
        }
    }
    match verdict {
        V::Holds => Ok(Some((RecordingVerdict::Satisfied, None))),
        V::Undefined {
            cause: TemporalUndefinedCause::InsufficientData { .. },
            ..
        } => Ok(None),
        V::Violated { .. } | V::Undefined { .. } | V::SharedWindowUndefined(_) => Ok(Some((
            RecordingVerdict::Violated,
            Some(RecordingCause::Unexpected),
        ))),
        V::Inactive if closed => Ok(Some((RecordingVerdict::Satisfied, None))),
        V::Inactive => Ok(Some((RecordingVerdict::Pending, None))),
        V::Pending
        | V::PendingWindow { .. }
        | V::PendingNextEvent { .. }
        | V::Indeterminate { .. }
        | V::MissingFairnessPremise { .. } => Ok(None),
        V::Cancelled(cause) => Err(cancelled(*cause)),
        V::Incomplete(_)
        | V::ActivationIncomplete { .. }
        | V::WindowLimitReached { .. }
        | V::ProgressLimitReached(_)
        | V::ExpansionLimitReached(_) => Err(RecordingRefusal::limit(
            "requirement-evaluation",
            format!("requirement `{name}` stopped at an evaluation limit: {verdict:?}"),
        )),
        V::FamilyIncomplete(_)
        | V::SharedFamilyIncomplete(_)
        | V::SharedWindowFamilyIncomplete(_) => Err(RecordingRefusal::fault(
            "requirement-evaluation",
            undecided_requirement_detail(name),
        )),
    }
}

pub(super) fn undecided_requirement_detail(name: &str) -> String {
    format!("requirement `{name}` could not be decided")
}

#[cfg(test)]
mod tests {
    #[test]
    fn monitor_failure_detail_omits_debug_variant_payload() {
        let refusal = super::source_failure("Safety");
        let detail = refusal.to_string();
        assert!(
            detail.contains("requirement `Safety` could not be evaluated"),
            "{detail}"
        );
        assert!(!detail.contains("UnknownClause"), "{detail}");
        assert!(!detail.contains('{') && !detail.contains('}'), "{detail}");
    }

    #[test]
    fn undecided_requirement_detail_has_no_temporal_variant_or_braces() {
        let detail = super::undecided_requirement_detail("Safety");
        assert_eq!(detail, "requirement `Safety` could not be decided");
        assert!(!detail.contains("FamilyIncomplete"), "{detail}");
        assert!(!detail.contains('{') && !detail.contains('}'), "{detail}");
    }
}
