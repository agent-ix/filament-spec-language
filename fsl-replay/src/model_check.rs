// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 LA-3 and LA-5: the vocabulary of EN-1, FSL's explicit-state
//! model checker, that the core owns: its run limits ([`limits`]), its
//! outcome ([`outcome`]), the item it decides ([`item`]), the counterexample it returns ([`counterexample`]),
//! the counterexample's replay ([`replay`], FR-128) and the one settlement
//! map from its outcome to a terminal record ([`settle`], FR-127), and the
//! outcome of a state-graph item instance ([`state_graph`], FR-168) and its
//! settlement map ([`graph_settle`], FR-169), the outcome of an HP-5 item
//! instance ([`existential_outcome`], FR-181), the counterexample ([`hyper_counterexample`]) and outcome
//! ([`hyper_outcome`]) of an EN-1 run over an HP-2 hyperproperty (FR-176) and
//! its replay ([`hyper_replay`], FR-183), and the settlement of a per-step
//! simulation record ([`step_settle`], FR-146). The engine itself is
//! `fsl-analyze`'s; nothing here names it.

pub(crate) mod counterexample;
mod derivation;
pub(crate) use derivation::Derived;
pub(crate) use derivation::{decisive_package_stop, decisive_stop};
pub(crate) use derivation::{derive_package_separating_witness, derive_separating_witness};
pub use derivation::{derive_state_clause_witness, DerivationRefusal};
pub(crate) mod digital_state_graph;
pub(crate) mod existential_outcome;
pub(crate) mod existential_settle;
pub(crate) mod finite_hyper_replay;
pub(crate) mod graph_evidence_read;
mod graph_hyper;
pub(crate) mod graph_replay;
pub(crate) mod graph_settle;
pub(crate) mod hyper_counterexample;
pub(crate) mod hyper_outcome;
pub(crate) mod hyper_replay;
pub(crate) mod hyper_settle;
pub(crate) mod hyper_smt_outcome;
pub(crate) mod hyper_smt_query;
pub(crate) mod identity;
pub(crate) mod item;
pub(crate) mod limits;
pub(crate) mod outcome;
pub(crate) mod race_replay;
pub(crate) mod refinement_replay;
pub(crate) mod refinement_settle;
pub(crate) mod replay;
pub(crate) mod settle;
pub(crate) mod smt_query;
pub(crate) mod state_graph;
pub(crate) mod step_safety;
pub(crate) mod step_settle;
pub(crate) mod subject_identity;
pub(crate) mod trace_engine;
