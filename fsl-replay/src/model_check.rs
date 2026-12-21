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
//! simulation record ([`step_settle`], FR-146). Each path re-exports a
//! module of a replay member crate. The engine itself is `fsl-engine-explicit`;
//! nothing here names it.

/// Original native digital state-graph execution used by analyzer adapters.
pub mod digital_graph_execution {
    pub use fsl_replay_engine::model_check::digital_graph_execution::{
        execute_digital_graph, DigitalGraphExecution, DigitalGraphExecutionRefusal,
        DigitalGraphOptions,
    };
}

pub(crate) use fsl_replay_base::model_check::counterexample;
pub(crate) use fsl_replay_base::model_check::existential_outcome;
pub(crate) use fsl_replay_base::model_check::hyper_counterexample;
pub(crate) use fsl_replay_base::model_check::hyper_outcome;
pub(crate) use fsl_replay_base::model_check::hyper_smt_outcome;
pub(crate) use fsl_replay_base::model_check::identity;
pub(crate) use fsl_replay_base::model_check::item;
pub(crate) use fsl_replay_base::model_check::limits;
pub(crate) use fsl_replay_base::model_check::outcome;
pub(crate) use fsl_replay_base::model_check::state_graph;
pub(crate) use fsl_replay_base::model_check::subject_identity;
pub(crate) use fsl_replay_certificate_check::model_check::finite_hyper_replay;
pub(crate) use fsl_replay_certificate_check::model_check::graph_evidence_read;
pub(crate) use fsl_replay_certificate_check::model_check::graph_replay;
pub(crate) use fsl_replay_certificate_check::model_check::hyper_replay;
pub(crate) use fsl_replay_certificate_check::model_check::refinement_replay;
pub(crate) use fsl_replay_certificate_check::model_check::replay;
pub(crate) use fsl_replay_engine::model_check::digital_state_graph;
pub(crate) use fsl_replay_engine::model_check::hyper_smt_query;
pub(crate) use fsl_replay_engine::model_check::smt_query;
pub(crate) use fsl_replay_engine::model_check::trace_engine;
pub(crate) use fsl_replay_settle::model_check::existential_settle;
pub(crate) use fsl_replay_settle::model_check::graph_settle;
pub(crate) use fsl_replay_settle::model_check::hyper_settle;
pub(crate) use fsl_replay_settle::model_check::refinement_settle;
pub(crate) use fsl_replay_settle::model_check::settle;
pub(crate) use fsl_replay_settle::model_check::step_safety;
pub(crate) use fsl_replay_settle::model_check::step_settle;
