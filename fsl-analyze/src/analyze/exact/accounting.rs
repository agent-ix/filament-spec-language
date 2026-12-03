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

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
pub(super) fn limit(capture: &mut Capture, limit: ModelCheckLimit, value: u64) {
    update(capture, |record| record.set_limit(limit.as_str(), value));
}

#[implements("FR-286-AC-31")]
pub(super) fn count(capture: &mut Capture, limit: ModelCheckLimit, value: usize) {
    match u64::try_from(value) {
        Ok(value) => self::limit(capture, limit, value),
        Err(_) => *capture = Err(AccountingError::UnsafeCount),
    }
}

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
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
        if matches!(limit, ModelCheckLimit::EvaluationMeter { .. }) {
            return;
        }
        reached(capture, *limit, *value);
    }
}

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
pub(super) fn witness_paths(capture: &mut Capture, paths: u64) -> u64 {
    limit(capture, ModelCheckLimit::ExactProbMaxWitnessPaths, paths);
    paths
}

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
pub(super) fn zone(
    capture: &mut Capture,
    limits: &crate::zone_check::ZoneCheckLimits,
    clocks: u64,
    stop: Option<crate::zone_check::ZoneStop>,
) {
    use crate::zone_check::{ZoneCheckLimit, ZoneStop};
    limit(capture, ModelCheckLimit::MaxClocks, clocks);
    limit(
        capture,
        ModelCheckLimit::ZoneMaxSymbolicStates,
        limits.max_symbolic_states,
    );
    limit(
        capture,
        ModelCheckLimit::ZoneMaxSymbolicTransitions,
        limits.max_symbolic_transitions,
    );
    limit(
        capture,
        ModelCheckLimit::ZoneMaxAutomatonStates,
        limits.max_automaton_states,
    );
    limit(
        capture,
        ModelCheckLimit::ZoneMaxZoneBytes,
        limits.max_zone_bytes,
    );
    if let Some(ZoneStop::LimitReached(reached)) = stop {
        let (name, bound) = match reached {
            ZoneCheckLimit::MaxSymbolicStates(bound) => {
                (ModelCheckLimit::ZoneMaxSymbolicStates, bound)
            }
            ZoneCheckLimit::MaxSymbolicTransitions(bound) => {
                (ModelCheckLimit::ZoneMaxSymbolicTransitions, bound)
            }
            ZoneCheckLimit::MaxAutomatonStates(bound) => {
                (ModelCheckLimit::ZoneMaxAutomatonStates, bound)
            }
            ZoneCheckLimit::MaxZoneBytes(bound) => (ModelCheckLimit::ZoneMaxZoneBytes, bound),
            ZoneCheckLimit::MaxClocks(bound) => (ModelCheckLimit::MaxClocks, bound),
        };
        limit(capture, name, bound);
        update(capture, |record| record.mark_reached(name.as_str()));
    }
}

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
pub(super) fn built(capture: &mut Capture, build: &crate::exact_probabilistic::ProbBuild) {
    if matches!(build, crate::exact_probabilistic::ProbBuild::Partial { .. }) {
        update(capture, |record| {
            record.mark_reached(ModelCheckLimit::ExactProbMaxStates.as_str())
        });
    }
}

#[implements("FR-286-AC-31")]
pub(super) fn timed_product<'a>(
    capture: &mut Capture,
    request: ProductRequest<'a>,
) -> ProductRequest<'a> {
    timed_model(capture, &request.limits);
    product(capture, request)
}

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
pub(super) fn rational_bits(capture: &mut Capture, bound: u64) -> u64 {
    limit(capture, ModelCheckLimit::ExactProbMaxRationalBits, bound);
    bound
}

#[implements("FR-286-AC-31")]
pub(super) fn reached(capture: &mut Capture, name: ModelCheckLimit, value: u64) {
    limit(capture, name, value);
    update(capture, |record| record.mark_reached(name.as_str()));
}

#[implements("FR-286-AC-31")]
pub(super) fn precision_bits(capture: &mut Capture, bound: u32) -> u32 {
    limit(
        capture,
        ModelCheckLimit::ExactProbMaxPrecisionBits,
        u64::from(bound),
    );
    bound
}

#[implements("FR-286-AC-31")]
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

#[implements("FR-286-AC-31")]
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
