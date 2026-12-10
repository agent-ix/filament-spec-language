// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement maps from checker and engine outcomes to FR-331 terminal records.

use ix_trace_rs::implements;

mod contract_check;
pub(crate) mod exact_probabilistic;
mod value_check;
pub mod zone_check;

/// Settle a value-validity engine outcome or unsupported disposition.
#[implements("FR-483-AC-1", "FR-483-AC-2", "FR-483-AC-3", "FR-483-AC-4")]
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

/// Settle one operation-contract engine outcome or unsupported disposition.
#[implements("FR-483-AC-1", "FR-483-AC-2", "FR-483-AC-3", "FR-483-AC-4")]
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
