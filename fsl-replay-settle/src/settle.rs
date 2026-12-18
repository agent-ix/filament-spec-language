// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement maps from checker and engine outcomes to FR-331 terminal records.

use fsl_replay_base::outcome::counterexample::CounterexampleWireError;
use crate::TerminalRecord;
use fsl_replay_base::proof_result::{ValueCheckUnsupported};
use ix_trace_rs::implements;

pub mod cross_check;
pub mod closed_form;
pub mod composition;
pub mod hybrid;
pub mod mismatch;
pub mod premise;
pub mod protocol_analysis;
pub mod entry;
pub mod plugin;
pub mod plugin_replay;
pub mod settlement;

pub use cross_check::TerminalRecordCrossCheck;
pub use plugin::plugin_counterexample_record;
pub use settlement::{ProofBasisSettlement, TerminalRecordSettlement};
pub use crate::result::wire::replay::{replay_report_json, replay_result_function_json, ReplayReport};
pub use crate::statistical::settle::vocabulary::UnsettledRefusal;
pub use crate::statistical::settle::{
    settle_statistical, settle_statistical_refusal, statistical_terminal_record,
};

mod contract_check;
pub use contract_check::{settle_contract_report, ContractRecordRefusal};
pub mod exact_probabilistic;
mod value_check;

/// Settle a value-validity engine outcome or unsupported disposition.
#[implements("FR-483-AC-1", "FR-483-AC-2", "FR-483-AC-3", "FR-483-AC-4")]
#[allow(clippy::type_complexity)]
pub fn settle_value_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: fsl_replay_base::outcome::engine::ValueOutcome<
        Box<fsl_replay_engine::value_check::ReproducedViolation>,
        fsl_replay_base::outcome::label::Stop,
        fsl_replay_engine::value_check::ClaimForm,
        ValueCheckUnsupported,
    >,
) -> (
    TerminalRecord,
    Option<fsl_replay_engine::value_check::ReproducedViolation>,
) {
    value_check::settle_value_outcome(index, backend, outcome)
}

/// Settle one operation-contract engine outcome or unsupported disposition.
#[implements("FR-483-AC-1", "FR-483-AC-2", "FR-483-AC-3", "FR-483-AC-4")]
#[allow(clippy::type_complexity)]
pub(crate) fn settle_contract_outcome(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    outcome: fsl_replay_base::outcome::engine::ContractOutcome<
        Box<fsl_replay_certificate_check::contract_check::ReproducedContractViolation>,
        Box<Result<serde_json::Value, CounterexampleWireError>>,
        fsl_replay_certificate_check::contract_check::ContractForm,
        fsl_replay_certificate_check::contract_check::ContractCheckUnsupported,
        filament_exact::CancelCause,
        fsl_eval::simulation::ExpansionStop,
        filament_exact::ScalarLimits,
    >,
) -> (
    TerminalRecord,
    Option<(
        fsl_replay_certificate_check::contract_check::ContractCounterexample,
        Result<serde_json::Value, CounterexampleWireError>,
    )>,
) {
    contract_check::settle_contract_outcome(index, backend, outcome)
}

pub mod zone_check;
