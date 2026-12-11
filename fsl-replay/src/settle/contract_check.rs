// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286's mapping from operation-contract outcomes to terminal records.

use crate::contract_check::{ContractCheckUnsupported, ContractForm, ReproducedContractViolation};
use crate::contract_check::{ContractCounterexample, ReadDocument};
use crate::outcome::engine::ContractOutcome;
use crate::{IncompleteCause, InconclusiveCause, ModelCheckLimit, TerminalRecord, TerminalValue};
use fsl_eval::simulation::ExpansionLimit;
use fsl_foundation::{BackendId, RequestIndex};

type ContractWire = Result<serde_json::Value, crate::CounterexampleWireError>;
type ContractOutcomeInput = ContractOutcome<
    Box<ReproducedContractViolation>,
    Box<ContractWire>,
    ContractForm,
    ContractCheckUnsupported,
    filament_exact::CancelCause,
    fsl_eval::simulation::ExpansionStop,
    filament_exact::ScalarLimits,
>;

impl TerminalRecord {
    /// FSpec FR-483: a `refuted` record whose `contract-counterexample` the
    /// native replay reproduced. The token is the only evidence accepted.
    pub(crate) fn refuted_by_contract(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &crate::contract_check::ReproducedContractViolation,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }
}

/// Settle one operation-contract outcome as its FR-331 terminal record.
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
            TerminalRecord::refuted_by_contract(index, backend, &reproduced),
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
        // A zero-check proof is the vacuity cause `kani_vacuous_proof`.
        ContractOutcome::Vacuous => (TerminalRecord::proved(index, backend, 0), None),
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
                value: crate::meter_bound(&meter, counter),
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
                crate::UnavailabilityCause::ContractCheck { form, reason },
            ),
            None,
        ),
        ContractOutcome::CrossModelState { form, models } => (
            TerminalRecord::unsupported(
                index,
                backend,
                crate::UnavailabilityCause::ContractCrossModelState { form, models },
            ),
            None,
        ),
    }
}
