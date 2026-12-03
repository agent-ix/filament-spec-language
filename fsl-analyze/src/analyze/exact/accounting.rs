// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture EN-5 configuration at the stage that consumes it.

use fsl_replay::outcome::accounting::{AccountingError, AccountingRecord};
use fsl_replay::{
    IncompleteCause, ModelCheckLimit, ProbabilityDocumentLimits, RecordedWarning, TerminalValue,
};
use ix_trace_rs::implements;

use super::{EngineReport, ExactReport, ProductRequest, Refusal};
use crate::exact_probabilistic::ExactProbLimits;

pub(super) type Capture = Result<AccountingRecord<RecordedWarning>, AccountingError>;

#[implements("FR-621-AC-33")]
fn update(
    capture: &mut Capture,
    change: impl FnOnce(&mut AccountingRecord<RecordedWarning>) -> Result<(), AccountingError>,
) {
    if let Ok(record) = capture {
        if let Err(error) = change(record) {
            *capture = Err(error);
        }
    }
}

#[implements("FR-621-AC-33")]
pub(super) fn limit(capture: &mut Capture, limit: ModelCheckLimit, value: u64) {
    update(capture, |record| record.set_limit(limit.as_str(), value));
}

#[implements("FR-621-AC-33")]
pub(super) fn count(capture: &mut Capture, limit: ModelCheckLimit, value: usize) {
    match u64::try_from(value) {
        Ok(value) => self::limit(capture, limit, value),
        Err(_) => *capture = Err(AccountingError::UnsafeCount),
    }
}

#[implements("FR-621-AC-33")]
pub(super) fn product<'a>(
    capture: &mut Capture,
    request: ProductRequest<'a>,
) -> ProductRequest<'a> {
    count(
        capture,
        ModelCheckLimit::ExactProbMaxStates,
        request.limits.model.limits.max_states,
    );
    count(
        capture,
        ModelCheckLimit::ExactProbMaxTransitions,
        request.limits.model.limits.max_transitions,
    );
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxAutomatonStates,
        request.limits.model.max_automaton_states,
    );
    limit(
        capture,
        ModelCheckLimit::MaxCandidates,
        request.subject.simulation.expansion.max_candidates,
    );
    request
}

#[implements("FR-621-AC-33")]
pub(super) fn document(
    capture: &mut Capture,
    limits: ProbabilityDocumentLimits,
) -> ProbabilityDocumentLimits {
    limit(capture, ModelCheckLimit::CertificateMaxBytes, limits.bytes);
    limit(
        capture,
        ModelCheckLimit::CertificateMaxWorkingBytes,
        limits.storage_bytes,
    );
    count(capture, ModelCheckLimit::ExactProbMaxStates, limits.states);
    count(
        capture,
        ModelCheckLimit::ExactProbMaxTransitions,
        limits.edges,
    );
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn solver<'a>(
    capture: &mut Capture,
    limits: &'a ExactProbLimits,
) -> &'a ExactProbLimits {
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxRationalBits,
        limits.max_rational_bits,
    );
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxPolicyIterations,
        limits.max_policy_iterations,
    );
    limit(
        capture,
        ModelCheckLimit::CertificateMaxWorkingBytes,
        limits.document.storage_bytes,
    );
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn bounded_solver<'a>(
    capture: &mut Capture,
    limits: &'a ExactProbLimits,
) -> &'a ExactProbLimits {
    solver(capture, limits);
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxPrecisionBits,
        u64::from(limits.max_precision_bits),
    );
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn interval_solver<'a>(
    capture: &mut Capture,
    limits: &'a ExactProbLimits,
) -> &'a ExactProbLimits {
    bounded_solver(capture, limits);
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxIterations,
        limits.max_iterations,
    );
    limits
}

#[implements("FR-621-AC-33")]
#[implements("FSpec-FR-331-AC-85")]
pub(super) fn stopped(capture: &mut Capture, report: &EngineReport) {
    let cause = match report {
        EngineReport::Exact(report) => match report.as_ref() {
            ExactReport::Settled(record) => match record.value() {
                TerminalValue::Incomplete(cause) => Some(cause),
                _ => None,
            },
            _ => None,
        },
        EngineReport::Refused(Refusal::Incomplete(cause)) => Some(cause),
        _ => None,
    };
    if let Some(IncompleteCause::LimitReached { limit, value, .. }) = cause {
        if !matches!(
            limit,
            ModelCheckLimit::ExactProbMaxStates
                | ModelCheckLimit::ExactProbMaxTransitions
                | ModelCheckLimit::ExactProbMaxAutomatonStates
                | ModelCheckLimit::ExactProbMaxIterations
                | ModelCheckLimit::ExactProbMaxPrecisionBits
                | ModelCheckLimit::ExactProbMaxRationalBits
                | ModelCheckLimit::ExactProbMaxPolicyIterations
                | ModelCheckLimit::ExactProbMaxWitnessPaths
                | ModelCheckLimit::ExactProbMaxClocks
                | ModelCheckLimit::ExactProbMaxClockScale
                | ModelCheckLimit::ExactProbMaxClockCap
                | ModelCheckLimit::MaxCandidates
        ) {
            return;
        }
        update(capture, |record| {
            if record.configured_limit(limit.as_str()) == Some(*value) {
                record.mark_reached(limit.as_str())?;
            }
            Ok(())
        });
    }
}

#[implements("FR-621-AC-33")]
pub(super) fn model<'a>(capture: &mut Capture, limits: &'a ExactProbLimits) -> &'a ExactProbLimits {
    count(
        capture,
        ModelCheckLimit::ExactProbMaxStates,
        limits.model.limits.max_states,
    );
    count(
        capture,
        ModelCheckLimit::ExactProbMaxTransitions,
        limits.model.limits.max_transitions,
    );
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn timed_model<'a>(
    capture: &mut Capture,
    limits: &'a ExactProbLimits,
) -> &'a ExactProbLimits {
    model(capture, limits);
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxClocks,
        limits.max_clocks,
    );
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxClockScale,
        limits.max_clock_scale,
    );
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxClockCap,
        limits.max_clock_cap,
    );
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxRationalBits,
        limits.max_rational_bits,
    );
    limit(
        capture,
        ModelCheckLimit::CertificateMaxWorkingBytes,
        limits.document.storage_bytes,
    );
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn witness_paths(capture: &mut Capture, paths: u64) -> u64 {
    limit(capture, ModelCheckLimit::ExactProbMaxWitnessPaths, paths);
    paths
}

#[implements("FR-621-AC-33")]
pub(super) fn replay<'a>(
    capture: &mut Capture,
    limits: &'a ExactProbLimits,
) -> &'a ExactProbLimits {
    model(capture, limits);
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxRationalBits,
        limits.max_rational_bits,
    );
    limit(
        capture,
        ModelCheckLimit::CertificateMaxBytes,
        limits.document.bytes,
    );
    limit(
        capture,
        ModelCheckLimit::CertificateMaxWorkingBytes,
        limits.document.storage_bytes,
    );
    witness_paths(capture, limits.max_witness_paths);
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn io(
    capture: &mut Capture,
    limits: fsl_replay::ProbabilityDocumentIoLimits,
) -> fsl_replay::ProbabilityDocumentIoLimits {
    limit(capture, ModelCheckLimit::CertificateMaxBytes, limits.bytes);
    limit(
        capture,
        ModelCheckLimit::CertificateMaxWorkingBytes,
        limits.storage_bytes,
    );
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn built(capture: &mut Capture, build: &crate::exact_probabilistic::ProbBuild) {
    if matches!(build, crate::exact_probabilistic::ProbBuild::Partial { .. }) {
        update(capture, |record| {
            record.mark_reached(ModelCheckLimit::ExactProbMaxStates.as_str())
        });
    }
}

#[implements("FR-621-AC-33")]
pub(super) fn timed_product<'a>(
    capture: &mut Capture,
    request: ProductRequest<'a>,
) -> ProductRequest<'a> {
    timed_model(capture, &request.limits);
    product(capture, request)
}

#[implements("FR-621-AC-33")]
pub(super) fn candidate(
    capture: &mut Capture,
    limits: ProbabilityDocumentLimits,
) -> ProbabilityDocumentLimits {
    limit(
        capture,
        ModelCheckLimit::CertificateMaxWorkingBytes,
        limits.storage_bytes,
    );
    limits
}

#[implements("FR-621-AC-33")]
pub(super) fn rational_bits(capture: &mut Capture, bound: u64) -> u64 {
    limit(capture, ModelCheckLimit::ExactProbMaxRationalBits, bound);
    bound
}

#[implements("FR-621-AC-33")]
pub(super) fn reached(capture: &mut Capture, name: ModelCheckLimit, value: u64) {
    limit(capture, name, value);
    update(capture, |record| record.mark_reached(name.as_str()));
}

#[implements("FR-621-AC-33")]
pub(super) fn precision_bits(capture: &mut Capture, bound: u32) -> u32 {
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxPrecisionBits,
        u64::from(bound),
    );
    bound
}

#[implements("FR-621-AC-33")]
pub(super) fn bounded_stop(
    capture: &mut Capture,
    limits: &ExactProbLimits,
    error: &crate::exact_probabilistic::FhError,
) {
    use crate::exact_probabilistic::FhError;
    match error {
        FhError::PolicyIterationLimit => reached(
            capture,
            ModelCheckLimit::ExactProbMaxPolicyIterations,
            limits.max_policy_iterations,
        ),
        FhError::MaxWorkingBytes => reached(
            capture,
            ModelCheckLimit::CertificateMaxWorkingBytes,
            limits.document.storage_bytes,
        ),
        FhError::InvalidState
        | FhError::MissingAction
        | FhError::InvalidProbability
        | FhError::Cycle
        | FhError::InvalidPrecision
        | FhError::Cancelled(_) => {}
    }
}

#[implements("FR-621-AC-33")]
pub(super) fn unbounded_stop(
    capture: &mut Capture,
    limits: &ExactProbLimits,
    error: &crate::exact_probabilistic::UnboundedError,
) {
    use crate::exact_probabilistic::UnboundedError;
    match error {
        UnboundedError::MaxPolicyIterations => reached(
            capture,
            ModelCheckLimit::ExactProbMaxPolicyIterations,
            limits.max_policy_iterations,
        ),
        UnboundedError::MaxRationalBits => reached(
            capture,
            ModelCheckLimit::ExactProbMaxRationalBits,
            limits.max_rational_bits,
        ),
        UnboundedError::MaxWorkingBytes => reached(
            capture,
            ModelCheckLimit::CertificateMaxWorkingBytes,
            limits.document.storage_bytes,
        ),
        UnboundedError::InvalidState
        | UnboundedError::MissingAction
        | UnboundedError::InvalidProbability
        | UnboundedError::Singular
        | UnboundedError::WorkLimit
        | UnboundedError::Accounting(_)
        | UnboundedError::MissingReward
        | UnboundedError::ZeroWeightComponent
        | UnboundedError::Cancelled(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::RequestIndex;
    use fsl_replay::outcome::accounting::AccountingSettlement;
    use ix_trace_rs::trace;

    #[trace("FR-286-AC-31", "FSpec-FR-331-AC-85")]
    #[test]
    fn auxiliary_stop_does_not_replace_the_consumed_item_limit() {
        let mut capture: Capture =
            AccountingRecord::new(RequestIndex::new(7), AccountingSettlement::Result);
        limit(
            &mut capture,
            ModelCheckLimit::ExactProbMaxAutomatonStates,
            17,
        );
        let auxiliary = crate::zone_check::ZoneCheckLimits::default();
        assert_eq!(auxiliary.max_automaton_states, 1_048_576);
        let stopped_report =
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ZoneMaxAutomatonStates,
                value: auxiliary.max_automaton_states,
                required: None,
            }));
        stopped(&mut capture, &stopped_report);
        let mut equal: Capture =
            AccountingRecord::new(RequestIndex::new(8), AccountingSettlement::Result);
        limit(
            &mut equal,
            ModelCheckLimit::ExactProbMaxAutomatonStates,
            auxiliary.max_automaton_states,
        );
        stopped(&mut equal, &stopped_report);
        assert!(
            serde_json::to_value(equal.unwrap())
                .unwrap()
                .get("reached")
                .is_none(),
            "equal counter spelling and value do not change the auxiliary setting owner"
        );
        let core = capture.expect("independent auxiliary stop leaves primary accounting valid");
        assert_eq!(
            serde_json::to_value(core).unwrap(),
            serde_json::json!({
                "request_index":7, "settled_by":"result", "limits":{"max_automaton_states":17}
            })
        );
    }
}
