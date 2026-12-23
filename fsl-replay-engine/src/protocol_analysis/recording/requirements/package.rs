// SPDX-License-Identifier: AGPL-3.0-or-later
//! The recording's admitted-package finite requirement adapter.

use super::super::{RecordingRefusal, RequirementVerdict};
use crate::package_finite_subject::{
    admitted_binding, run_package_finite_subject, PackageFiniteSubjectRefusal,
    PackageFiniteSubjectRun, PackageSampledRequest, PackageSelectionNotRead,
};
use fsl_replay_spine::spine::call::{convert_call_failure, RunRefusal};
use fsl_replay_spine::spine::temporal_verdict::{trace_refusal, verdict};
use fsl_replay_spine::spine::trace_input::{sample_position, TraceInput};
use fsl_replay_spine::spine::TemporalVerdict;
use ix_trace_rs::implements;

#[implements("FR-895-AC-68")]
fn selection_failure(
    name: &str,
    error: PackageSelectionNotRead,
    cancel: &filament_exact::Cancel,
) -> RecordingRefusal {
    let fault = |detail: std::fmt::Arguments<'_>| {
        if let Some(cause) = cancel.cause() {
            return super::cancelled(cause);
        }
        RecordingRefusal::fault(
            "requirement-evaluation",
            format!("requirement `{name}` could not be evaluated on the package route: {detail}"),
        )
    };
    match error {
        PackageSelectionNotRead::Stopped(stop) => super::recorded_stop(Box::new(stop)),
        PackageSelectionNotRead::Run(refusal) => match super::carry_call_stop(*refusal) {
            Err(stop) => stop,
            Ok(refusal) => fault(format_args!("Run({refusal:?})")),
        },
        other => fault(format_args!("{other:?}")),
    }
}

fn refusal_text(refusal: RunRefusal) -> String {
    match refusal {
        RunRefusal::Fault(fault) => format!("EvaluateFault({fault:?})"),
        other => format!("ArgumentRefusal({other:?})"),
    }
}

fn call_failure_text(
    failure: filament_eval::CallFailure,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<String, RecordingRefusal> {
    use filament_eval::CallFailure;

    match failure {
        CallFailure::Admission(failure) => Ok(format!("PackageAdmission({failure:?})")),
        CallFailure::Storage { stop, .. } => Err(super::stopped(stop)),
        CallFailure::Stopped(stop) => Err(super::recorded_stop(stop)),
        CallFailure::Cancelled(cause) => Err(super::cancelled(cause)),
        other => super::carry_call_stop(*convert_call_failure(other, exec)).map(refusal_text),
    }
}

#[implements("FR-895-AC-67", "FR-895-AC-68", "FR-895-AC-72", "FR-895-AC-73")]
pub(super) fn package_requirement(
    (owner, clause, key): (
        &fsl_eval::simulation::model::PackageModelInput<'_>,
        &filament_checked::model::temporal::CheckedTemporalClause,
        &filament_exact::NodeKey,
    ),
    records: &[String],
    budget: Option<std::sync::Arc<fsl_eval::simulation::model::ReferenceExecution>>,
    (name, closed): (&str, bool),
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let cancel = ctx.bounds().cancel();
    use fsl_eval::temporal::HoldsStop;
    use PackageFiniteSubjectRefusal as Refusal;

    let bare = owner.package();
    let trace = TraceInput::Finite(
        records
            .iter()
            .map(|record| sample_position(record))
            .collect(),
    );
    let request = PackageSampledRequest {
        package: bare,
        sources: &[],
        ledger: None,
        progress_capacity: fsl_replay_base::limits::spine_limits::SpineLimits::default()
            .progress
            .covered_positions,
        evaluator: bare.into(),
        name,
        clause: Some((clause, key)),
        types: owner.input().types,
        trace: &trace,
        authenticated: None,
        native_join_budget: budget,
    };
    let mut retained_counterexample = None;
    let candidate = match run_package_finite_subject(&request, ctx) {
        Err(Refusal::Selection(error)) => return Err(selection_failure(name, error, cancel)),
        Err(Refusal::Stopped(stop)) => return Err(super::recorded_stop(Box::new(stop))),
        Err(Refusal::Trace(refusal)) => Err(RecordingRefusal::new(
            "invalid-value",
            format!("requirement `{name}`: {}", refusal.message),
            None,
        )),
        Err(Refusal::MissingName) => Err(super::non_temporal(
            name,
            format!("MissingName {{ name: {name:?} }}"),
        )),
        Err(Refusal::Admission(record)) => {
            let failure =
                fsl_semantics::model::observation::AdmissionFailure::Refused(Box::new(record));
            Err(super::non_temporal(name, format!("Admit({failure:?})")))
        }
        Err(Refusal::Fault(fault)) => Err(super::non_temporal(
            name,
            format!("EvaluateFault({fault:?})"),
        )),
        Ok(PackageFiniteSubjectRun {
            context,
            observed,
            samples: _samples,
            ..
        }) => {
            let candidate = match observed.stopped {
                Some(HoldsStop::Refused { evaluation, .. }) => {
                    let outcome = context
                        .refused(evaluation, ctx)
                        .map_err(|error| selection_failure(name, error, cancel))?;
                    Err(super::refused_evaluation(name, outcome))
                }
                Some(HoldsStop::RefusedUse {
                    evaluation, slot, ..
                }) => {
                    let outcome = context
                        .refused_at_slot(evaluation, &slot, ctx)
                        .map_err(|error| selection_failure(name, error, cancel))?;
                    Err(super::refused_evaluation(name, outcome))
                }
                Some(HoldsStop::UseAt { failure, slot }) => {
                    return Err(selection_failure(
                        name,
                        context.use_failure_at_slot(failure, &slot),
                        cancel,
                    ));
                }
                Some(HoldsStop::Use(failure)) => {
                    return Err(selection_failure(
                        name,
                        context.use_failure(failure),
                        cancel,
                    ));
                }
                Some(HoldsStop::Failed(failure)) => Err(super::non_temporal(
                    name,
                    call_failure_text(failure, ctx.route())?,
                )),
                Some(HoldsStop::FailedUse { failure, slot }) => {
                    let original = call_failure_text(failure, ctx.route())?;
                    Err(super::non_temporal(
                        name,
                        format!("ConsumingSlot {{ original: {original}, slot: {slot:?} }}"),
                    ))
                }
                None => match observed.result {
                    Ok(_) if observed.inactive => Ok(TemporalVerdict::Inactive),
                    Ok(outcome) => Ok(verdict(outcome)),
                    Err(fsl_eval::temporal::TemporalRefusal::Fault(fault)) => Err(
                        super::non_temporal(name, format!("EvaluateFault({fault:?})")),
                    ),
                    Err(refusal) => {
                        let refusal = trace_refusal(refusal);
                        if refusal.catalog_code().code() == "invalid_runtime_input" {
                            Err(RecordingRefusal::new(
                                refusal.catalog_code().cause(),
                                format!("requirement `{name}`: {refusal}"),
                                None,
                            ))
                        } else {
                            Err(super::non_temporal(
                                name,
                                format!("TemporalRefusal({refusal:?})"),
                            ))
                        }
                    }
                },
            };
            if super::has_stop(&candidate) {
                return super::temporal_verdict(name, candidate?, closed, cancel);
            }
            let counterexample = crate::observed_counterexample::with_observed_counterexample(
                clause,
                &trace,
                candidate.as_ref().ok(),
                observed.undefined,
            );
            let candidate = match counterexample {
                Ok(counterexample) => {
                    retained_counterexample = counterexample;
                    candidate
                }
                Err(fault) => Err(super::non_temporal(
                    name,
                    format!("EvaluateFault({fault:?})"),
                )),
            };
            candidate
        }
    };
    // The original report binds even an early admission refusal before interpretation.
    let _binding = admitted_binding(bare.package(), name, Some(key), ctx.bounds(), ctx.builder())
        .map_err(|error| selection_failure(name, error, cancel))?;
    let _retained = retained_counterexample;
    super::temporal_verdict(name, candidate?, closed, cancel)
}
