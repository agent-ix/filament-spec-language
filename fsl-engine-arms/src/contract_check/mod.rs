// SPDX-License-Identifier: AGPL-3.0-or-later
//! Operation-contract routing shares the canonical lower execution body.

pub mod manifest;
pub use fsl_replay_engine::contract_execution::{
    case_accounting, case_budget, check_contract, read_received, refusal, select_contract,
    select_package_contract, AbstractSubject, ContractInput, ContractOutcome,
    ContractRefusal, ContractReport, ContractRequest, ContractTarget, ContractWire,
    ReceivedContract,
};
