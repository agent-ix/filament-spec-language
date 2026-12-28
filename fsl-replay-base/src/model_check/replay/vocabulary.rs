// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain model-replay values shared with extracted engine crates.

use crate::certificate::subject::ModelTraceSubject;
use crate::model_check::counterexample::UndefinedEvaluation;
use crate::model_check::counterexample::UndefinedLocus;
use crate::model_check::hyper_counterexample::HyperUndefined;
use fsl_eval::model_subject::{CapacityBinding, ModelInstance, RoleBinding};
use fsl_eval::simulation::protocol::{ProtocolTransition, ResolvedMemory};
use fsl_eval::simulation::ExpansionFailure;
use fsl_eval::temporal::TemporalOutcome;
use ix_trace_rs::implements;

#[path = "authored_induction_sidecars.rs"]
mod authored_induction_sidecars;
pub use authored_induction_sidecars::{
    AuthoredInductionEquality, AuthoredInductionIdentities, AuthoredInductionSidecarRefusal,
    AuthoredInductionSidecars,
};

/// Compare canonical step identity and the actor supplied by a typed witness.
/// Wire replay recovers the role from the matched native transition.
#[implements("FR-217-AC-13")]
pub fn same_typed_protocol_step(
    replayed: &ProtocolTransition,
    recorded: &ProtocolTransition,
) -> bool {
    replayed == recorded && replayed.actor() == recorded.actor()
}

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
#[derive(Debug, Eq, PartialEq)]
pub enum ModelTraceValue {
    /// The item's value on the replayed prefix.
    Truth(bool),
    /// The undefined value reproduced at `where`.
    Undefined(UndefinedEvaluation),
    /// The undefined value a hyper counterexample reproduced at its joint
    /// position (FR-183 "Undefined evaluation").
    HyperUndefined(HyperUndefined),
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

/// How `evaluate_protocol_trace` ended.
#[derive(Debug)]
pub enum ProtocolTraceEnd {
    /// The behaviour was re-executed and the clause evaluated.
    Evaluated(Box<ProtocolTraceRun>),
    /// An expansion stopped before the behaviour was replayed.
    Stopped(ExpansionFailure),
}
