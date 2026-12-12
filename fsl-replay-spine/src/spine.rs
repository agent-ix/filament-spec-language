// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source stages, request admission, lifecycle and native run vocabulary.

mod bind;
mod call;
pub(crate) mod call_requirements;
pub(crate) mod call_site;
mod clause_request;
mod clocks;
pub(crate) mod compile;
mod evidence_ledger;
#[cfg(feature = "filament-extraction")]
mod filament_fences;
mod front_end_report;
mod identity_form;
mod ledger_wire;
mod lifecycle;
mod native_failure;
#[cfg(feature = "filament-extraction")]
mod native_fences;
mod native_result;
mod package_call;
mod progress;
mod protocol_proof;
pub(crate) mod protocol_replay;
pub mod query_proof;
mod refinement;
mod relationships;
mod request;
mod run_value;
mod run_vocabulary;
mod subject;
mod temporal_verdict;
mod trace_input;

#[cfg(test)]
mod call_location_fixture;
#[cfg(test)]
mod dependency_tests;
#[cfg(test)]
pub(crate) mod fixture_ids;
#[cfg(test)]
mod forms_message_tests;
#[cfg(test)]
mod located_reason_tests;
#[cfg(test)]
mod reference_codec_output_tests;
#[cfg(test)]
pub(crate) mod reference_codec_tests;
#[cfg(test)]
pub(crate) mod spine_model;
#[cfg(test)]
mod wide_integer_tests;
