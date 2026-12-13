// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286's mapping from operation-contract outcomes to terminal records.

use fsl_replay_certificate_check::contract_check::{ContractCheckUnsupported, ContractForm, ReproducedContractViolation};
use fsl_replay_certificate_check::contract_check::{ContractCounterexample, ReadDocument};
use fsl_replay_base::outcome::engine::ContractOutcome;
use crate::settling::refuted_record;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use crate::TerminalRecord;
use fsl_replay_base::proof_result::{InconclusiveCause, };
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_eval::simulation::ExpansionLimit;
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

type ContractWire = Result<serde_json::Value, fsl_replay_base::outcome::counterexample::CounterexampleWireError>;
type ContractOutcomeInput = ContractOutcome<
    Box<ReproducedContractViolation>,
    Box<ContractWire>,
    ContractForm,
    ContractCheckUnsupported,
    filament_exact::CancelCause,
    fsl_eval::simulation::ExpansionStop,
    filament_exact::ScalarLimits,
>;

/// FSpec FR-483: a `refuted` record whose `contract-counterexample` the
/// native replay reproduced. The token is the only evidence accepted.
fn refuted_by_contract(
    request_index: RequestIndex,
    backend: BackendId,
    _reproduced: &fsl_replay_certificate_check::contract_check::ReproducedContractViolation,
) -> TerminalRecord {
    refuted_record(request_index, backend, None)
}

/// Settle one operation-contract outcome as its FR-331 terminal record.
#[implements("FR-1051-AC-37", "FSpec-FR-483-AC-2")]
pub(super) fn settle_contract_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: ContractOutcomeInput,
) -> (
    TerminalRecord,
    Option<(ContractCounterexample, ContractWire)>,
) {
    let incomplete = |cause| {
        (
            TerminalRecord::incomplete(index, backend.clone(), cause),
            None,
        )
    };
    match outcome {
        ContractOutcome::Proved { .. } => (TerminalRecord::exhaustive(index, backend), None),
        ContractOutcome::Refuted(reproduced, wire) => (
            refuted_by_contract(index, backend, &reproduced),
            Some((reproduced.counterexample().clone(), *wire)),
        ),
        ContractOutcome::ReplayParity => (
            TerminalRecord::inconclusive(
                index,
                backend,
                ReadDocument::NotReproduced(None)
                    .inconclusive_cause()
                    .unwrap_or(InconclusiveCause::MappingUndetermined),
            ),
            None,
        ),
        ContractOutcome::Vacuous => (
            TerminalRecord::inconclusive(index, backend, InconclusiveCause::KaniVacuousProof),
            None,
        ),
        ContractOutcome::Undecided => (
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
        ContractOutcome::MaxCases(value) => incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::ContractCheckMaxCases,
            value,
            required: None,
        }),
        ContractOutcome::Cancelled(source) => incomplete(IncompleteCause::Cancelled { source }),
        ContractOutcome::Stopped {
            stop,
            meter,
            max_candidates,
        } => incomplete(match stop.limit {
            Some(ExpansionLimit::EvaluationMeter(counter)) => IncompleteCause::LimitReached {
                limit: ModelCheckLimit::EvaluationMeter { counter },
                value: fsl_replay_base::model_check::limits::meter_bound(&meter, counter),
                required: None,
            },
            Some(ExpansionLimit::MaxCandidates) => IncompleteCause::LimitReached {
                limit: ModelCheckLimit::MaxCandidates,
                value: max_candidates,
                required: None,
            },
            None => IncompleteCause::ResourceExhausted,
        }),
        ContractOutcome::Unsupported { form, reason } => (
            TerminalRecord::unsupported(
                index,
                backend,
                fsl_replay_base::proof_result::UnavailabilityCause::ContractCheck { form, reason },
            ),
            None,
        ),
        ContractOutcome::CrossModelState { form, models } => (
            TerminalRecord::unsupported(
                index,
                backend,
                fsl_replay_base::proof_result::UnavailabilityCause::ContractCrossModelState { form, models },
            ),
            None,
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-1051-AC-37", "FSpec-FR-483-AC-2")]
    #[test]
    fn a_vacuous_contract_is_native_inconclusive_without_certification() {
        let (record, counterexample) = settle_contract_outcome(
            RequestIndex::new(0),
            BackendId::new("operation-contract"),
            ContractOutcome::Vacuous,
        );
        assert!(
            matches!(
                record.value(),
                fsl_replay_base::proof_result::TerminalValue::Inconclusive(
                    InconclusiveCause::KaniVacuousProof
                )
            ),
            "{:?}",
            record.value()
        );
        assert!(counterexample.is_none());
    }
}
