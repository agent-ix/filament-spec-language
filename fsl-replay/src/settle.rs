// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement maps from checker and engine outcomes to FR-331 terminal records.

use ix_trace_rs::implements;

pub(crate) mod cross_check;
pub(crate) mod plugin;
pub(crate) mod plugin_replay;
pub(crate) mod settlement;

pub use cross_check::TerminalRecordCrossCheck;
pub use plugin::plugin_counterexample_record;
pub use settlement::{ProofBasisSettlement, TerminalRecordSettlement};
pub use crate::result::wire::replay::replay_result_function_json;
pub use crate::statistical::settle::vocabulary::UnsettledRefusal;
pub use crate::statistical::settle::{
    settle_statistical, settle_statistical_refusal, statistical_terminal_record,
};

mod contract_check;
pub(crate) mod exact_probabilistic;
mod value_check;
pub mod zone_check;

/// Settle a value-validity engine outcome or unsupported disposition.
#[implements("FR-483-AC-1", "FR-483-AC-2", "FR-483-AC-3", "FR-483-AC-4")]
#[allow(clippy::type_complexity)]
pub fn settle_value_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: crate::outcome::engine::ValueOutcome<
        Box<crate::value_check::ReproducedViolation>,
        crate::outcome::Stop,
        crate::value_check::ClaimForm,
        crate::ValueCheckUnsupported,
    >,
) -> (
    crate::TerminalRecord,
    Option<crate::value_check::ReproducedViolation>,
) {
    value_check::settle_value_outcome(index, backend, outcome)
}

/// Settle one operation-contract engine outcome or unsupported disposition.
#[implements("FR-483-AC-1", "FR-483-AC-2", "FR-483-AC-3", "FR-483-AC-4")]
#[allow(clippy::type_complexity)]
pub fn settle_contract_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: crate::outcome::engine::ContractOutcome<
        Box<crate::contract_check::ReproducedContractViolation>,
        Box<Result<serde_json::Value, crate::CounterexampleWireError>>,
        crate::contract_check::ContractForm,
        crate::contract_check::ContractCheckUnsupported,
        filament_exact::CancelCause,
        fsl_eval::simulation::ExpansionStop,
        filament_exact::ScalarLimits,
    >,
) -> (
    crate::TerminalRecord,
    Option<(
        crate::contract_check::ContractCounterexample,
        Result<serde_json::Value, crate::CounterexampleWireError>,
    )>,
) {
    contract_check::settle_contract_outcome(index, backend, outcome)
}
