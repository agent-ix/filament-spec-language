// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof-result data, retained evidence and codec support.

pub(crate) mod assumption_witness;
pub(crate) mod axes;
mod basis_wire;
pub(crate) mod certificate_locus;
pub(crate) mod certificate_refusals;
pub(crate) mod certificate_rule;
pub(crate) mod claim_forms;
pub(crate) mod closed_form_outcome;
pub(crate) mod cross_check_vocabulary;
pub(crate) mod failed_step;
pub(crate) mod graph_replay_values;
pub(crate) mod hybrid_record;
pub(crate) mod hybrid_trace;
pub(crate) mod native_prefix_refusal;
mod plugin_refusal;
pub(crate) mod proof_certificate;
pub(crate) mod protocol_causes;
pub(crate) mod protocol_evidence;
pub(crate) mod protocol_key;
mod read_proof_cap;
pub(crate) mod recorded_warning;
pub(crate) mod refinement_values;
mod retention;
pub(crate) mod scalar_agreement;
pub(crate) mod settling;
pub(crate) mod solver_basis;
pub(crate) mod state_graph_certificate;
pub(crate) mod state_graph_record;
mod tool_failure;
pub(crate) mod verdict_label;
pub(crate) mod warning_retention;
mod wire_members;

#[cfg(test)]
pub(crate) mod diagnostic_transport_tests;
#[cfg(test)]
mod refusal_value_tests;
#[cfg(test)]
pub(crate) mod tests;
