// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-148's typed environment-assumption evidence, which an `inconclusive`
//! cause of a proof result holds; the refinement checker builds it.

use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::protocol::ProtocolFairness;

/// FR-148's typed reason for an assumption relation that cannot be established.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProtocolAssumptionReason {
    /// A paired lasso satisfies the specification assumptions and violates
    /// an implementation assumption.
    Strengthened,
    /// An identified source fairness predicate is undetermined at a reachable
    /// paired state, and no violating lasso is available.
    RelationUndetermined,
}

/// Which admitted system owns one environment assumption.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AssumptionSide {
    /// Concrete implementation assumptions (`assume`).
    Implementation,
    /// Abstract protocol assumptions.
    Specification,
}

/// The source of one typed environment assumption.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AssumptionOrigin {
    /// An authored checked fairness constraint.
    Authored,
    /// Derived protocol scheduler fairness.
    Scheduler,
    /// Derived protocol memory fairness.
    Memory,
}

/// One assumption's checked target and optional selected member identity.
/// The canonical bytes preserve the source identity without replacing it with
/// a display name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssumptionIdentity {
    /// Which side owns the assumption.
    pub side: AssumptionSide,
    /// How the source supplied it.
    pub origin: AssumptionOrigin,
    /// Weak or strong fairness.
    pub kind: FairnessKind,
    /// Whole-class or each-member fairness.
    pub granularity: FairnessGranularity,
    /// The exact source-checked target and fairness identity.
    pub target: AssumptionTarget,
    /// The selected application or thread identity for an `each` member.
    pub selected: Option<AssumptionSelectedMember>,
}

/// The typed checked declaration that owns an assumption.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AssumptionTarget {
    /// An authored concrete `assume` row.
    Model(FairnessConstraint),
    /// An authored or derived protocol fairness member.
    Protocol(ProtocolFairness),
    /// An authored operation-fairness row on a directly required temporal
    /// clause. The key and checked row retain the clause and operation
    /// identity that supplied the protocol-side assumption.
    RequiredTemporal {
        /// The required temporal clause's emitted node identity.
        clause: filament_exact::NodeKey,
        /// The clause's checked operation fairness row.
        constraint: FairnessConstraint,
        /// The corresponding operation class over protocol transitions.
        fairness: ProtocolFairness,
    },
}

/// The class of a protocol transition under one fairness member: the member's
/// one `whole` class, or the `each` class of one application or one thread
/// (ADR-027 PA-1). The checker derives it itself.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ProtocolClassKey {
    /// The member's `whole` class.
    Whole,
    /// The `each` class of one FR-120 application.
    Application(ModelTransition),
    /// The `each` class of one thread.
    Thread(fsl_eval::simulation::protocol::ThreadPath),
}

/// A selected class identity for an `each` fairness member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AssumptionSelectedMember {
    /// A concrete operation application identity.
    Model(ModelTransition),
    /// A protocol application or thread identity.
    Protocol(ProtocolClassKey),
}

/// One edge of a paired implementation/protocol path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairedAssumptionStep {
    /// The concrete model or protocol transition, or `None` for its terminal stutter.
    pub concrete: Option<crate::certificate::simulation::vocabulary::ConcreteTransition>,
    /// The concrete post-state's canonical key.
    pub concrete_post: fsl_eval::simulation::StateKey,
    /// The protocol transition's canonical identity, or `None` for an
    /// internal concrete step.
    pub protocol: Option<Vec<u8>>,
    /// The protocol post-state's canonical state key.
    pub protocol_post: Vec<u8>,
}

/// Paired path evidence for FR-148's assumption relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairedAssumptionPath {
    /// The concrete initial-state key.
    pub concrete_initial: fsl_eval::simulation::StateKey,
    /// The protocol initial-state key.
    pub protocol_initial: Vec<u8>,
    /// Steps after the initial states.
    pub steps: Vec<PairedAssumptionStep>,
    /// The loop entry for a strengthened-assumption lasso, absent for finite
    /// relation-undetermined prefixes.
    pub loop_entry: Option<usize>,
}

/// The typed product outcome when assumption weakening is not established.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolAssumptionWitness {
    /// Why the relation was not established.
    pub reason: ProtocolAssumptionReason,
    /// Exact source assumptions involved in the decision.
    pub identities: Vec<AssumptionIdentity>,
    /// The paired path or lasso that establishes the outcome.
    pub path: PairedAssumptionPath,
    /// Canonical checked predicate locus for relation-undetermined, if any.
    pub undecided_locus: Option<String>,
}
