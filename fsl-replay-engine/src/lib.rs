// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 3: replay execution and engine producers.

#![forbid(unsafe_code)]

pub mod application;
mod certificate;
pub mod clause_usage;
pub mod compile_entry;
pub mod composite;
mod exact_numbers;
pub mod execute;
/// Checked-owner graph replay request data.
pub mod graph_settlement_replay;
pub mod instance_records;
pub mod model_check;
pub mod monitor_plan;
pub mod observed_counterexample;
pub mod package_finite_subject;
pub mod probability_certificate;
mod probability_certificate_wire;
pub mod protocol_analysis;
pub mod refinement_query;
pub mod run_binding;
pub mod scalar;
pub mod scalar_smt;
pub mod settlement_replay;
pub mod source_atom;
pub mod source_finite_subject;
pub mod source_replay;
pub mod spine;
pub mod statistical;
pub mod trace_refusal;
pub mod value_check;

#[cfg(test)]
extern crate self as fsl_replay_engine;
#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/call/bounded_record_fixtures.rs"]
mod call_fixtures;
#[cfg(test)]
#[path = "../../tests/support/replay_execution_composition.rs"]
mod composition_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-certificate-check/src/request/package_mutation_fixture.rs"]
mod package_mutation_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_composite.rs"]
mod replay_composite;
#[cfg(test)]
#[path = "../../tests/support/replay_execution.rs"]
mod replay_execution;
#[cfg(test)]
#[path = "../../tests/support/replay_jobs.rs"]
mod replay_jobs;
#[cfg(test)]
#[path = "../../tests/support/replay_request_packages.rs"]
mod replay_packages;
#[cfg(test)]
#[path = "../../fsl-replay-certificate-check/src/request/fixture.rs"]
mod request_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-base/src/result/result_fixtures.rs"]
mod result_fixtures;
#[cfg(test)]
#[path = "../../fsl-bench/src/rss.rs"]
mod rss_fixture;

pub mod protocol_witness;

#[cfg(test)]
#[path = "../../tests/support/replay_clause_compose.rs"]
mod clause_compile_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-clause/src/temporal_source_fixture.rs"]
mod clause_request_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_config_version_document.rs"]
mod config_version_fixture;

#[cfg(test)]
#[path = "../../tests/support/replay_graph_fixture.rs"]
mod graph_fixture;
