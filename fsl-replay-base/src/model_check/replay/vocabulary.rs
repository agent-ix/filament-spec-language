// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain model-replay values shared with extracted engine crates.

use crate::certificate::subject::ModelTraceSubject;
use crate::model_check::counterexample::UndefinedEvaluation;
use crate::model_check::counterexample::UndefinedLocus;
use crate::model_check::hyper_counterexample::HyperUndefined;
use crate::result::terminal_data::ReachedLimit;
use crate::result::wire::fairness::StrongFairnessHint;
use crate::result::DisagreementCause;
use filament_checked::model::terminal::TerminalKeys;
use fsl_eval::model_subject::{CapacityBinding, ModelInstance, RoleBinding};
use fsl_eval::simulation::protocol::ResolvedMemory;
use fsl_eval::simulation::ExpansionStop;
use fsl_eval::temporal::TemporalOutcome;

/// FR-217's subject members beside FR-098's: the model subject's, the
/// protocol clause and its bindings (ADR-027 PS-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolTraceSubject {
    /// The model subject's members.
    pub model: ModelTraceSubject,
    /// The protocol clause's declared name.
    pub protocol: String,
    /// The object bound to its `over` parameter.
    pub over: ModelInstance,
    /// Each static role's binding.
    pub roles: Vec<RoleBinding>,
    /// Each symbolic capacity's binding (FSpec FR-785).
    pub capacities: Vec<CapacityBinding>,
    /// The resolved memory model of each outermost `parallel` (FR-227,
    /// ADR-025 MK-1).
    pub memory: ResolvedMemory,
    /// The `max_store_buffer` the run used; `None` for the default 4
    /// (FR-225).
    pub max_store_buffer: Option<u64>,
    /// The `max_messages` the run used; `None` runs with the default 4
    /// (FR-225).
    pub max_messages: Option<u64>,
    /// The `max_live_instances` the run used; `None` for the default 3
    /// (ADR-027 AE-4). A trace's `activate` steps replay under it.
    pub max_live_instances: Option<u64>,
}

/// The value a reproduced model counterexample evaluated to (FR-128
/// Outputs): the item's truth for a deadlock, or the reproduced undefined
/// evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelTraceValue {
    /// The item's value on the replayed prefix.
    Truth(bool),
    /// The undefined value reproduced at `where`.
    Undefined(UndefinedEvaluation),
    /// The undefined value a hyper counterexample reproduced at its joint
    /// position (FR-183 "Undefined evaluation").
    HyperUndefined(HyperUndefined),
}

/// FR-128's settlement of a model counterexample's replay.
#[derive(Debug)]
pub enum ModelTraceSettlement {
    /// `reproduced-with-evaluated-witness`.
    Reproduced {
        /// The evaluated value.
        value: ModelTraceValue,
        /// The counterexample's trace position.
        trace_position: Option<u64>,
    },
    /// `inconclusive`: the replay disagrees with the engine
    /// (`Verdicts`) or completed no value (`NoValue`).
    Inconclusive(DisagreementCause),
    /// Replay stopped on a semantic family incomplete result.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// The original semantic family stop already retained by its source owner.
    FamilyIncompleteShared(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// A limit stopped the replay before it settled (FR-183 "WitnessExhausted"
    /// names `max_witness_set`): no result, which FR-182 settles V-7.
    Stopped {
        /// The limit and its value.
        reached: ReachedLimit,
        /// The count a counted budget reached, one past its value (FR-184).
        count: Option<u64>,
    },
}

/// The result of [`replay_model_trace`](crate::model_check::replay::replay_model_trace):
/// the settlement, the strong-fairness hints of a reproduced liveness lasso
/// (FR-133).
#[derive(Debug)]
pub struct ModelTraceReplayResult {
    /// The settlement.
    pub settlement: ModelTraceSettlement,
    /// The hints, in the model's canonical operation order; empty unless the
    /// settlement reproduced a lasso.
    pub hints: Vec<StrongFairnessHint>,
    /// The recompiled package's terminal node key per model alias, which
    /// the replay's terminal classes were read under (FR-411
    /// "Deadlock-freedom verdict join").
    pub terminals: TerminalKeys,
}

/// The FR-517 handoff files a package-route replay reads beside the package
/// bytes (FR-850 "Admission"): the identity rows and, when the handoff holds
/// them, the equality rows.
#[derive(Clone, Copy, Debug)]
pub struct HandoffSupply<'s> {
    /// The retained unique dependency artifacts in admission order, with each owner's witnesses.
    pub dependencies: &'s [fsl_package_read::dependency_artifact::DependencyArtifact],
    /// The bytes of `identities.json`.
    pub identities: &'s [u8],
    /// The bytes of `equality.json`, when present.
    pub equality: Option<&'s [u8]>,
    /// Request-owned definition catalog used for strict package admission.
    pub definition_catalog: &'s fsl_semantics::library::bundle::DefinitionCatalog,
}

/// FR-941: the evaluator's reading of one required clause over a replayed
/// protocol behaviour.
#[derive(Debug)]
pub struct ProtocolTraceRun {
    /// What the FR-327 evaluator (FR-328 for a finite prefix) returned.
    pub outcome: Result<TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    /// The position and locus of the first undefined letter the evaluator
    /// read, when it read one.
    pub undefined: Option<(u64, UndefinedLocus)>,
    /// The number of replayed positions.
    pub positions: usize,
}

/// How [`crate::evaluate_protocol_trace`] ended.
#[derive(Debug)]
pub enum ProtocolTraceEnd {
    /// The behaviour was re-executed and the clause evaluated.
    Evaluated(Box<ProtocolTraceRun>),
    /// An expansion stopped before the behaviour was replayed.
    Stopped(ExpansionStop),
}
