// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-483's mapping from value-validity outcomes to terminal records.

use fsl_replay_base::proof_result::ValueCheckUnsupported;
use fsl_replay_base::outcome::engine::ValueOutcome;
use fsl_replay_base::outcome::label::Stop;
use fsl_replay_base::proof_result::settling::refuted_record;
use fsl_replay_engine::value_check::{ClaimForm, ReproducedViolation};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalRecord};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
use filament_semantic_value::catalog::Category;
use fsl_foundation::{BackendId, RequestIndex};

type ValueOutcomeInput =
    ValueOutcome<Box<ReproducedViolation>, Stop, ClaimForm, ValueCheckUnsupported>;

/// FSpec FR-483: a `refuted` record whose violating assignment the
/// native replay reproduced. The token is the only evidence accepted.
fn refuted_by_assignment(
    request_index: RequestIndex,
    backend: BackendId,
    _reproduced: &fsl_replay_engine::value_check::ReproducedViolation,
) -> TerminalRecord {
    refuted_record(request_index, backend, None)
}

/// Settle one value-validity engine outcome as its FR-331 terminal record.
pub(super) fn settle_value_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: ValueOutcomeInput,
) -> (TerminalRecord, Option<ReproducedViolation>) {
    let (record, reproduced) = match outcome {
        ValueOutcome::Proved { .. } => (TerminalRecord::exhaustive(index, backend), None),
        ValueOutcome::Refuted(reproduced) => (
            refuted_by_assignment(index, backend, &reproduced),
            Some(*reproduced),
        ),
        ValueOutcome::ReplayParity => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::ReplayParity(DisagreementCause::Verdicts {
                    proved: ReplayResultVerdict::from_category(Category::Violation),
                    replayed: ReplayResultVerdict::from_category(Category::Success),
                }),
            ),
            None,
        ),
        // FSpec FR-483 gives a no-assignment run an inconclusive result with
        // the shared vacuity cause; it is distinct from a Kani proof with
        // zero SUCCESS checks.
        ValueOutcome::Vacuous => (
            TerminalRecord::inconclusive(index, backend, InconclusiveCause::KaniVacuousProof),
            None,
        ),
        ValueOutcome::Undecided => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            ),
            None,
        ),
        ValueOutcome::MaxCases(value) => (
            TerminalRecord::incomplete(
                index,
                backend,
                IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::ValueCheckMaxCases,
                    value,
                    required: None,
                },
            ),
            None,
        ),
        ValueOutcome::Stopped(Stop::Cancelled(source)) => (
            TerminalRecord::incomplete(index, backend, IncompleteCause::Cancelled { source }),
            None,
        ),
        ValueOutcome::Stopped(Stop::Meter(incomplete)) => (
            TerminalRecord::incomplete(
                index,
                backend,
                IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::EvaluationMeter {
                        counter: incomplete.limit_kind,
                    },
                    value: incomplete.limit,
                    required: None,
                },
            ),
            None,
        ),
        ValueOutcome::Stopped(Stop::Limit(limit)) => (
            TerminalRecord::incomplete(
                index,
                backend,
                IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::from_setting(limit.setting())
                        .unwrap_or(ModelCheckLimit::ValueCheckMaxCases),
                    value: limit.configured_bound(),
                    required: None,
                },
            ),
            None,
        ),
        ValueOutcome::Unsupported { form, reason } => (
            TerminalRecord::unsupported(
                index,
                backend,
                fsl_replay_base::proof_result::UnavailabilityCause::ValueCheck { form, reason },
            ),
            None,
        ),
    };
    (record, reproduced)
}
