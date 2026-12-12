// SPDX-License-Identifier: AGPL-3.0-or-later
//! The projection artifacts' stored records (ADR-039 rank 0): the local graph,
//! the correspondence, merge evidence and the projection witness, and the
//! assessed-root draft. Copying and reading a draft, completing a root and the
//! counterexample replay stay in the parent module.

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::CheckedNodeId;
use filament_exact::ObjectReference;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_package_read::protocol_view::PortRef;

use crate::proof_result::protocol_key::ProtocolAnalysisKey;
use crate::protocol_analysis::structure::vocabulary::ChoiceBasis;

/// The index of a local event within its graph.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LocalEventId(pub u32);

/// A join policy retained in a role's projected graph (FR-890-AC-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JoinPolicy {
    /// Every joined branch must finish.
    All,
    /// One joined branch must finish.
    Any,
    /// At least `count` joined branches must finish.
    Quorum {
        /// The minimum number of finished branches.
        count: u64,
    },
    /// The named predicate decides when the join fires.
    Predicate {
        /// The predicate function node.
        function: CheckedNodeId,
    },
}

/// What happens to branches outside the join's winning disposition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutstandingPolicy {
    /// Cancel branches that did not contribute to the join.
    Cancel,
    /// Keep remaining branches concurrent with the continuation.
    Continue,
}

/// What a local event is (PA-25).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LocalEventKind {
    /// A send to `peer`.
    Send {
        /// The receiving role.
        peer: CheckedNodeId,
        /// The message type.
        message_type: CheckedNodeId,
    },
    /// A receive from `peer`.
    Receive {
        /// The sending role.
        peer: CheckedNodeId,
        /// The message type.
        message_type: CheckedNodeId,
    },
    /// A choice the role owns.
    InternalChoice,
    /// A choice the role learns the outcome of.
    ExternalChoice,
    /// The entry of a `parallel` region.
    ParallelRegion,
    /// The protocol instance's activation event (`on each`).
    Activate {
        /// The trigger binder that identifies the instance.
        trigger: CheckedNodeId,
    },
    /// A role-owned non-communication protocol step.
    ControlAction {
        /// The control operation.
        operation: fsl_package_read::protocol_view::ControlOperation,
        /// A repeat's authored bound, when present.
        maximum: Option<u64>,
        /// A timed await's closed window and clock, when present.
        window: Option<(u64, u64, String)>,
        /// The type of a step's bound result record, when present.
        record_type: Option<CheckedNodeId>,
    },
    /// The exit of a `parallel` region, with its join semantics.
    ParallelJoin {
        /// The policy that decides when the join fires.
        policy: JoinPolicy,
        /// The labels the join waits on.
        joined: Vec<String>,
        /// How branches outside the winning set are handled.
        outstanding: Option<OutstandingPolicy>,
    },
}

/// One event of a local graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LocalEvent {
    /// The event's identity in its graph.
    pub id: LocalEventId,
    /// What it is.
    pub kind: LocalEventKind,
}

/// A role's local graph: its events and the covering edges of its induced
/// order (PA-9).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LocalGraph {
    /// The events, ascending by id.
    pub events: Vec<LocalEvent>,
    /// The covering edges `(earlier, later)`, ascending.
    pub edges: Vec<(LocalEventId, LocalEventId)>,
    /// Pairs of events that are one behaviour of the role seen in two
    /// branches of a choice it merged (PA-10): alternatives, not concurrent
    /// events. Ascending.
    pub alternatives: Vec<(LocalEventId, LocalEventId)>,
}

/// The map from each local global event to its local event and the set of
/// global-only controls whose order is retained without a local action.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Correspondence(
    /// Global events represented by a local event.
    pub BTreeMap<PortRef, LocalEventId>,
    /// Global-only events, such as `check` and `fence`.
    pub BTreeSet<PortRef>,
);

/// How the role stands at one choice, and what merged there (PA-25).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MergeEvidence {
    /// The choice event.
    pub choice: PortRef,
    /// The basis.
    pub basis: ChoiceBasis,
    /// The merged pairs of global events, for a [`ChoiceBasis::MustMerge`].
    pub merged: Vec<(PortRef, PortRef)>,
}

/// A sound projection (PA-25).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectionWitness {
    /// The structural key.
    pub key: ProtocolAnalysisKey,
    /// The role's local graph.
    pub local_graph: LocalGraph,
    /// The correspondence table.
    pub correspondence: Correspondence,
    /// One entry per choice, ascending.
    pub merge_evidence: Vec<MergeEvidence>,
}

/// The malformed member of an `assessed_root`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.path())]
pub enum AssessedRootMember {
    /// Assessed_root.
    Root,
    /// Assessed_root.observation.
    Observation,
    /// Assessed_root.subject.
    Subject,
    /// Assessed_root.observation.authority.
    ObservationAuthority,
    /// Assessed_root.observation.identity.
    ObservationIdentity,
    /// Assessed_root.subject.universe.
    SubjectUniverse,
    /// Assessed_root.subject.type.
    SubjectType,
    /// Assessed_root.subject.object_identity.
    SubjectObjectIdentity,
}

impl AssessedRootMember {
    /// The member's dotted path.
    #[must_use]
    pub const fn path(self) -> &'static str {
        match self {
            Self::Root => "assessed_root",
            Self::Observation => "assessed_root.observation",
            Self::Subject => "assessed_root.subject",
            Self::ObservationAuthority => "assessed_root.observation.authority",
            Self::ObservationIdentity => "assessed_root.observation.identity",
            Self::SubjectUniverse => "assessed_root.subject.universe",
            Self::SubjectType => "assessed_root.subject.type",
            Self::SubjectObjectIdentity => "assessed_root.subject.object_identity",
        }
    }
}

/// The claim's assessed-subject root, the one input of the FR-351 record the
/// engine does not derive (FR-574). It is not a key member.
#[derive(Clone, Debug, Default)]
pub struct AssessedRootDraft {
    /// The observation identity.
    pub observation: Option<ObservationIdentity>,
    /// The FR-204 declared object identity.
    pub object: Option<ObjectReference>,
}
