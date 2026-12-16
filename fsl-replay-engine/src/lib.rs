// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 3: replay execution and engine producers.

#![forbid(unsafe_code)]

mod certificate;
pub mod application;
pub mod compile_entry;
pub mod composite;
pub mod contract_execution;
pub mod execute;
pub mod document_selection;
pub mod run_binding;
pub mod instance_records;
pub mod model_check;
pub mod monitor_plan;
pub mod probability_certificate;
mod probability_certificate_wire;
pub mod protocol_analysis;
pub mod refinement_query;
pub mod scalar;
pub mod scalar_smt;
pub mod source_replay;
pub mod source_finite_subject;
pub mod clause_usage;
pub mod observed_counterexample;
pub mod trace_refusal;
pub mod package_finite_subject;
pub mod source_atom;
pub mod source_acquisition;
pub mod graph_replay_preparation;
pub mod settlement_replay;
/// Checked-owner graph replay request data.
pub mod graph_settlement_replay;
pub mod spine;
pub mod statistical;
pub mod value_check;

#[cfg(test)]
extern crate self as fsl_replay_engine;
#[cfg(test)]
#[path = "../../tests/support/replay_packages.rs"]
mod replay_packages;
#[cfg(test)]
#[path = "../../fsl-replay-certificate-check/src/request/fixture.rs"]
mod request_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-base/src/result/result_fixtures.rs"]
mod result_fixtures;
#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/composition_fixture.rs"]
mod composition_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_execution.rs"]
mod replay_execution;
#[cfg(test)]
#[path = "../../tests/support/replay_jobs.rs"]
mod replay_jobs;
#[cfg(test)]
#[path = "../../tests/support/replay_composite.rs"]
mod replay_composite;
#[cfg(test)]
#[path = "../../fsl-bench/src/rss.rs"]
mod rss_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/call/fixtures.rs"]
mod call_fixtures;

pub mod protocol_witness;

#[cfg(test)]
#[path = "../../tests/support/replay_config_version.rs"]
mod config_version_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_clause_request.rs"]
mod clause_request_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_nodes_fixture.rs"]
mod nodes_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_clause_compile.rs"]
mod clause_compile_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-clause/src/temporal_fixture.rs"]
mod temporal_fixture;

#[cfg(test)]
#[path = "../../tests/support/replay_graph_fixture.rs"]
mod graph_fixture;
