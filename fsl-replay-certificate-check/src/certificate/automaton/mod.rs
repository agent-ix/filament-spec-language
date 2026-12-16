// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned temporal translation and automaton kernels (FR-1051).

mod counters;
pub(in crate::certificate) mod dense_plan;
mod dnf;
mod formula;
mod gba;
mod key;
mod key_buchi;
mod key_state;
mod letter;
mod monitor;
mod numbering;
mod past;
pub(crate) mod plan_word;
pub(crate) mod shape;
mod state;
pub(crate) mod subject_context;
mod translate;

pub(crate) mod error {
    pub(crate) use fsl_eval::automaton::AutomatonError;
}
pub(crate) use error::AutomatonError;
pub(crate) use formula::plan_event_window;
pub(crate) use fsl_eval::automaton::BoundedKind;
pub(crate) use fsl_eval::automaton::{Letter, StateId};
pub(crate) use monitor::Monitor;
pub(crate) use translate::{
    translate, translate_body, translate_counted, translate_negation, translate_per_activation,
    PropertyAutomaton,
};

#[cfg(test)]
mod tests;
