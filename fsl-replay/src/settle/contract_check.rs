// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286's mapping from operation-contract outcomes to terminal records.

use crate::contract_check::{
    ContractCheckUnsupported, ContractCounterexample, ContractForm, ReadDocument,
};
use crate::outcome::engine::{ContractOutcome, ContractWire};
use crate::{IncompleteCause, InconclusiveCause, ModelCheckLimit, TerminalRecord};
use fsl_eval::simulation::ExpansionLimit;

/// Settle one operation-contract outcome as its FR-331 terminal record.
pub(super) fn settle_contract_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: ContractOutcome,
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
    }
}

/// Settle a contract form that the engine does not support.
pub(super) fn settle_contract_unsupported(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    form: ContractForm,
    reason: ContractCheckUnsupported,
) -> TerminalRecord {
    TerminalRecord::unsupported(
        index,
        backend,
        crate::UnavailabilityCause::ContractCheck { form, reason },
    )
}

/// Settle a contract form whose counterexample crosses model boundaries.
pub(super) fn settle_contract_cross_model_state(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    form: ContractForm,
    models: Vec<String>,
) -> TerminalRecord {
    TerminalRecord::unsupported(
        index,
        backend,
        crate::UnavailabilityCause::ContractCrossModelState { form, models },
    )
}
