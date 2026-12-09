// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement maps from checker and engine outcomes to FR-331 terminal records.

mod contract_check;
mod value_check;

/// Settle a value-validity engine outcome as its FR-331 terminal record.
pub fn settle_value_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: crate::outcome::engine::ValueOutcome,
) -> (
    crate::TerminalRecord,
    Option<crate::value_check::ReproducedViolation>,
) {
    value_check::settle_value_outcome(index, backend, outcome)
}

/// Settle a value-validity form the engine does not support.
pub fn settle_value_unsupported(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    form: crate::value_check::ClaimForm,
    reason: crate::ValueCheckUnsupported,
) -> crate::TerminalRecord {
    value_check::settle_value_unsupported(index, backend, form, reason)
}

/// Settle one operation-contract engine outcome as its FR-331 terminal record.
pub fn settle_contract_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: crate::outcome::engine::ContractOutcome,
) -> (
    crate::TerminalRecord,
    Option<(
        crate::contract_check::ContractCounterexample,
        crate::outcome::engine::ContractWire,
    )>,
) {
    contract_check::settle_contract_outcome(index, backend, outcome)
}

/// Settle a contract form that the engine does not support.
pub fn settle_contract_unsupported(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    form: crate::contract_check::ContractForm,
    reason: crate::contract_check::ContractCheckUnsupported,
) -> crate::TerminalRecord {
    contract_check::settle_contract_unsupported(index, backend, form, reason)
}

/// Settle a contract form whose counterexample crosses model boundaries.
pub fn settle_contract_cross_model_state(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    form: crate::contract_check::ContractForm,
    models: Vec<String>,
) -> crate::TerminalRecord {
    contract_check::settle_contract_cross_model_state(index, backend, form, models)
}
