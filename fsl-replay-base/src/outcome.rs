// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared outcome data, independent of document assembly and settlement.

pub mod accounting;
mod attempt_outcome;
pub(crate) mod call_record;
pub(crate) mod call_site_refusal;
pub(crate) mod counterexample;
pub(crate) mod diagnostic;
pub mod engine;
pub(crate) mod front_end_refusal;
pub(crate) mod front_end_values;
pub mod hint;
pub(crate) mod label;
pub(crate) mod locus;
mod recording;
mod recording_header;
pub(crate) mod recording_vocabulary;
mod schema;
pub(crate) mod spine_stage;
pub(crate) mod statistical_wire;
mod unspelled;
pub(crate) mod wire_values;

#[cfg(test)]
mod selection_pair_tests {
    use super::diagnostic::OutcomeDiagnostic;
    use super::hint;
    use ix_trace_rs::trace;

    include!("outcome_selection_pair_test.rs");
}
