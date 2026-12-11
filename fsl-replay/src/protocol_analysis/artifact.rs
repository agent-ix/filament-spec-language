// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-24, PA-25: the projection artifacts, the FR-351 record a
//! decisive counterexample carries, and the counterexample replay walk
//! (PA-20, ADR-018 SM-7).

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::CheckedNodeId;
use filament_exact::ObjectReference;
use fsl_package::protocol_view::PortRef;
use ix_trace_rs::implements;

use super::{
    Action, BranchMerge, ChoiceBasis, DecisionKind, GlobalStructure, MissingMember,
    ProtocolAnalysisKey,
};
use crate::identity::TracePosition;
use crate::result::{DecidingElement, SeparatingWitnessRecord};
use crate::shared_wire::node_id_text::node_text;
use crate::{ObservationIdentity, RuntimeValuePath, ValuePathSubject};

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
        operation: fsl_package::protocol_view::ControlOperation,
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

/// The owner of a projection decision point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DecisionOwner {
    /// A protocol role owns the decision.
    Role(CheckedNodeId),
    /// The environment owns the decision.
    Environment,
}

/// A projection decision point that distinguishes a truthful counterexample
/// (FR-890-AC-5).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProjectionDecision {
    /// A choice or repeat guard read whose branches do not merge for the
    /// projected role.
    Choice {
        /// Whether the decision point is a `choice` or a `repeat`.
        point: DecisionKind,
        /// The decision point's node.
        choice: CheckedNodeId,
        /// The choice owner.
        owner: DecisionOwner,
        /// The two case body nodes.
        cases: [CheckedNodeId; 2],
        /// Paths from the choice to the divergent actions.
        paths: [Vec<PortRef>; 2],
        /// The divergent actions, or `None` for branch end.
        actions: Box<[Option<Action>; 2]>,
    },
    /// A replicated role instance is scheduled to act before receiving a
    /// message that pins this event to that instance.
    ActingInstance {
        /// The first send event on a possible instance thread.
        event: PortRef,
        /// Scheduling an acting instance belongs to the environment.
        owner: DecisionOwner,
        /// The two distinct live instances the environment may schedule.
        instances: [u64; 2],
        /// The authored role maximum permitting these instances.
        maximum: u64,
    },
}

/// A minimal counterexample (PA-11, PA-25).
#[derive(Debug)]
pub struct ProjectionCounterexample {
    /// The structural key.
    pub key: ProtocolAnalysisKey,
    /// The projected role.
    pub role: CheckedNodeId,
    /// The decision and its two divergent ways.
    pub decision: ProjectionDecision,
    /// The FR-351 record (PA-24).
    pub separating_witness: SeparatingWitnessRecord,
}

impl ProjectionCounterexample {
    /// The length PA-11 minimises: the sum of the two paths' event counts.
    #[must_use]
    pub fn length(&self) -> usize {
        match &self.decision {
            ProjectionDecision::Choice { paths, .. } => paths[0].len() + paths[1].len(),
            ProjectionDecision::ActingInstance { .. } => 1,
        }
    }

    /// The choice node when this is a choice counterexample.
    #[must_use]
    pub fn choice(&self) -> Option<&CheckedNodeId> {
        match &self.decision {
            ProjectionDecision::Choice { choice, .. } => Some(choice),
            ProjectionDecision::ActingInstance { .. } => None,
        }
    }

    /// The choice owner when this is a choice counterexample.
    #[must_use]
    pub fn owner(&self) -> Option<&DecisionOwner> {
        match &self.decision {
            ProjectionDecision::Choice { owner, .. } => Some(owner),
            ProjectionDecision::ActingInstance { .. } => None,
        }
    }

    /// The indexed choice case, path and action when this is a choice counterexample.
    #[must_use]
    pub fn choice_side(
        &self,
        side: usize,
    ) -> Option<(&CheckedNodeId, &[PortRef], Option<&Action>)> {
        match &self.decision {
            ProjectionDecision::Choice {
                cases,
                paths,
                actions,
                ..
            } => Some((
                cases.get(side)?,
                paths.get(side)?.as_slice(),
                actions.get(side)?.as_ref(),
            )),
            ProjectionDecision::ActingInstance { .. } => None,
        }
    }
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

impl AssessedRootDraft {
    /// Copy caller-selected recording root components through the original native
    /// resource owner. This supplies representation ownership, never native facts.
    ///
    /// # Errors
    ///
    /// Returns the original resource refusal or a failure to allocate the copy.
    #[implements("FR-896-AC-12", "FR-895-AC-58")]
    pub fn recording_copy_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
        &self,
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        use crate::NativeProtocolPrefixRefusal as P;
        use filament_contract_model::NativeJoinChargeKind as K;
        let mut charge = |kind, amount| {
            crate::protocol_analysis::admit_native_protocol_charge(
                system, original, cancel, kind, amount, locus,
            )
        };
        charge(K::Work, 1)?;
        let mut text = |value: &str| {
            charge(K::Work, value.len() as u128)?;
            charge(K::Storage, value.len() as u128)?;
            let mut copy = String::new();
            copy.try_reserve_exact(value.len()).map_err(|_| {
                P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_eval::simulation::EncodingRefusal::Allocation {
                        requested: value.len(),
                    },
                ))
            })?;
            copy.push_str(value);
            Ok::<_, P>(copy)
        };
        let observation = self
            .observation
            .as_ref()
            .map(|observation| {
                Ok::<_, P>(ObservationIdentity {
                    authority: text(&observation.authority)?,
                    identity: text(&observation.identity)?,
                })
            })
            .transpose()?;
        let object = self
            .object
            .as_ref()
            .map(|object| {
                object
                    .try_clone_with_funding(&mut |request| {
                        match request {
                            filament_exact::ValueFundingRequest::Work { units } => {
                                charge(K::Work, u128::from(units))
                            }
                            filament_exact::ValueFundingRequest::Reserve { bytes } => {
                                charge(K::Storage, bytes as u128)
                            }
                            filament_exact::ValueFundingRequest::InitializePayload {
                                initialized_bytes,
                            } => charge(K::Storage, initialized_bytes as u128),
                            // ObjectReference copies identifiers and structural-key handles;
                            // its original Exact owner never copies a numeric value buffer.
                            filament_exact::ValueFundingRequest::InitializeInteger { .. } => {
                                Err(P::Fault(
                                    "object root identity copy requested numeric value storage",
                                ))
                            }
                        }
                    })
                    .map_err(|error| match error {
                        filament_exact::ValueFundingError::Policy(error) => error,
                        filament_exact::ValueFundingError::Allocation { requested } => {
                            P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                                fsl_eval::simulation::EncodingRefusal::Allocation { requested },
                            ))
                        }
                        filament_exact::ValueFundingError::Capacity { .. } => {
                            P::Key(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)
                        }
                    })
            })
            .transpose()?;
        Ok(Self {
            observation,
            object,
        })
    }

    /// Read FR-351's object-root wire shape from a native-analyze request.
    ///
    /// # Errors
    ///
    /// Returns the malformed member when the observation or structural object
    /// identity is malformed.
    pub fn read_wire(value: &serde_json::Value) -> Result<Self, AssessedRootMember> {
        let root = value.as_object().ok_or(AssessedRootMember::Root)?;
        if root.len() != 2 {
            return Err(AssessedRootMember::Root);
        }
        let observation = root
            .get("observation")
            .and_then(serde_json::Value::as_object)
            .ok_or(AssessedRootMember::Observation)?;
        if observation.len() != 2 {
            return Err(AssessedRootMember::Observation);
        }
        let authority = observation
            .get("authority")
            .and_then(serde_json::Value::as_str)
            .filter(|value| !value.is_empty())
            .ok_or(AssessedRootMember::ObservationAuthority)?;
        let identity = observation
            .get("identity")
            .and_then(serde_json::Value::as_str)
            .filter(|value| !value.is_empty())
            .ok_or(AssessedRootMember::ObservationIdentity)?;
        let subject = root
            .get("subject")
            .and_then(serde_json::Value::as_object)
            .ok_or(AssessedRootMember::Subject)?;
        if subject.len() != 4
            || subject.get("tag").and_then(serde_json::Value::as_str) != Some("object")
        {
            return Err(AssessedRootMember::Subject);
        }
        let universe = subject
            .get("universe")
            .and_then(serde_json::Value::as_str)
            .and_then(crate::id_text::universe_from_text)
            .ok_or(AssessedRootMember::SubjectUniverse)?;
        let object_type = subject
            .get("type")
            .and_then(serde_json::Value::as_str)
            .and_then(crate::id_text::effective_from_text)
            .ok_or(AssessedRootMember::SubjectType)?;
        let object_identity = subject
            .get("object_identity")
            .and_then(serde_json::Value::as_str)
            .and_then(|value| filament_exact::ObjectId::new(value.to_owned()).ok())
            .ok_or(AssessedRootMember::SubjectObjectIdentity)?;
        Ok(Self {
            observation: Some(crate::ObservationIdentity {
                authority: authority.to_owned(),
                identity: identity.to_owned(),
            }),
            object: Some(filament_exact::ObjectReference::new(
                universe,
                object_type,
                object_identity,
            )),
        })
    }
}

/// An assessed-subject root with every component present.
#[derive(Clone, Debug)]
pub struct AssessedRoot {
    observation: ObservationIdentity,
    object: ObjectReference,
}

impl AssessedRoot {
    /// Move the already-funded caller root into its recording witness. The
    /// actual checked deciding key is encoded by the original native owner.
    /// The caller must establish whether an absent position is applicable.
    ///
    /// # Errors
    ///
    /// Returns the original resource refusal, encoding failure or size overflow.
    #[implements("FR-896-AC-12", "FR-895-AC-60", "FR-895-AC-61")]
    pub fn recording_record_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
        self,
        deciding: &filament_exact::NodeKey,
        position: Option<usize>,
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<SeparatingWitnessRecord, crate::NativeProtocolPrefixRefusal> {
        use crate::NativeProtocolPrefixRefusal as P;
        use filament_contract_model::NativeJoinChargeKind as K;
        use std::fmt::Write;
        let text =
            crate::project_native_protocol_node_text(system, original, cancel, deciding, locus)?;
        let trace_position = position
            .map(|position| {
                let position = u64::try_from(position).map_err(|_| {
                    P::Key(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)
                })?;
                let mut remaining = position;
                let mut digits = 0;
                loop {
                    crate::protocol_analysis::admit_native_protocol_charge(
                        system,
                        original,
                        cancel,
                        K::Work,
                        1,
                        locus,
                    )?;
                    digits += 1;
                    if remaining < 10 {
                        break;
                    }
                    remaining /= 10;
                }
                crate::protocol_analysis::admit_native_protocol_charge(
                    system,
                    original,
                    cancel,
                    K::Work,
                    digits as u128,
                    locus,
                )?;
                crate::protocol_analysis::admit_native_protocol_charge(
                    system,
                    original,
                    cancel,
                    K::Storage,
                    digits as u128,
                    locus,
                )?;
                let mut text = String::new();
                text.try_reserve_exact(digits).map_err(|_| {
                    P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation { requested: digits },
                    ))
                })?;
                write!(&mut text, "{position}")
                    .map_err(|_| P::Fault("a reserved recording position could not be written"))?;
                Ok::<_, P>(TracePosition::new(text))
            })
            .transpose()?;
        Ok(SeparatingWitnessRecord {
            quantifier: None,
            deciding_comparison: None,
            operands: None,
            decision_path: None,
            deciding_element: DecidingElement::Protocol(text),
            index: None,
            value_path: RuntimeValuePath {
                observation: self.observation,
                subject: ValuePathSubject::Object(self.object),
                steps: Vec::new(),
            },
            trace_position,
        })
    }

    /// Build the root, refusing the first absent component.
    ///
    /// # Errors
    ///
    /// [`MissingMember`] naming `assessed_root`, `assessed_root.observation`
    /// or `assessed_root.object`.
    pub fn new(draft: Option<AssessedRootDraft>) -> Result<Self, MissingMember> {
        let draft = draft.ok_or_else(|| MissingMember::new("assessed_root"))?;
        Ok(Self {
            observation: draft
                .observation
                .ok_or_else(|| MissingMember::new("assessed_root.observation"))?,
            object: draft
                .object
                .ok_or_else(|| MissingMember::new("assessed_root.object"))?,
        })
    }

    /// The FR-351 record of a decisive projection counterexample: the
    /// divergent action's node as `deciding_element`, the FR-207 path of the
    /// root's object with no steps, and the decimal `trace_position`.
    ///
    /// # Errors
    ///
    /// [`MissingMember`] naming `deciding_element` when the node does not
    /// encode.
    pub fn record(
        &self,
        deciding: &CheckedNodeId,
        trace_position: usize,
    ) -> Result<SeparatingWitnessRecord, MissingMember> {
        let text = node_text(deciding).map_err(|_| MissingMember::new("deciding_element"))?;
        Ok(SeparatingWitnessRecord {
            quantifier: None,
            deciding_comparison: None,
            operands: None,
            decision_path: None,
            deciding_element: DecidingElement::Protocol(text),
            index: None,
            value_path: RuntimeValuePath {
                observation: self.observation.clone(),
                subject: ValuePathSubject::Object(self.object.clone()),
                steps: Vec::new(),
            },
            trace_position: Some(TracePosition::new(trace_position.to_string())),
        })
    }
}

/// The evidence a `ReplaySource::ProtocolAnalysis` request carries: the
/// counterexample to re-walk (PA-20).
#[derive(Debug)]
pub struct ProtocolAnalysisEvidence {
    /// The counterexample.
    pub counterexample: ProjectionCounterexample,
}

impl ProtocolAnalysisEvidence {
    /// The evidence's measured encoded size.
    #[must_use]
    pub fn measured_bytes(&self) -> usize {
        let ce = &self.counterexample;
        let paths = match &ce.decision {
            ProjectionDecision::Choice { paths, .. } => {
                (paths[0].len() + paths[1].len()) * std::mem::size_of::<PortRef>()
            }
            ProjectionDecision::ActingInstance { .. } => 0,
        };
        std::mem::size_of_val(ce) + paths + ce.separating_witness.measured_bytes()
    }
}

/// Why a counterexample's replay disagrees with the checked graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WalkDisagreement {
    /// The named choice is no choice of the graph.
    UnknownChoice,
    /// The role is told the outcome (or owns the choice), so nothing need
    /// merge there.
    NotMustMerge,
    /// A step is not an admitted successor of its predecessor.
    StepNotSuccessor(PortRef),
    /// A path does not end at its stated action, or the action is not the
    /// role's.
    ActionMismatch,
    /// A path leaves the case it is stated for.
    WrongBranch,
    /// The two cases merge, or diverge elsewhere than stated.
    NotTheStatedDivergence,
    /// A branch holds events beyond the horizon.
    Cut,
}

/// The replay walk of a projection counterexample: it re-walks both paths
/// against the structure, checks each step is an admitted successor, and
/// that the walk ends in the stated divergence (PA-20).
///
/// # Errors
///
/// [`WalkDisagreement`] naming what disagrees.
pub fn replay_projection_counterexample(
    structure: &GlobalStructure,
    counterexample: &ProjectionCounterexample,
    max_depth: u64,
) -> Result<(), WalkDisagreement> {
    let ce = counterexample;
    match &ce.decision {
        ProjectionDecision::Choice {
            point: _,
            choice,
            owner: DecisionOwner::Role(_),
            cases,
            paths,
            actions,
        } => {
            let choice_port = PortRef {
                node: choice.clone(),
                port: filament_checked::model::protocol::Port::Enter,
            };
            match structure.classify(&ce.role, &choice_port) {
                None => return Err(WalkDisagreement::UnknownChoice),
                Some(ChoiceBasis::MustMerge) => {}
                Some(_) => return Err(WalkDisagreement::NotMustMerge),
            }
            for (path, action, case) in [
                (&paths[0], &actions[0], &cases[0]),
                (&paths[1], &actions[1], &cases[1]),
            ] {
                let mut previous = choice_port.clone();
                for step in path {
                    if !structure.successors(&previous).contains(&step) {
                        return Err(WalkDisagreement::StepNotSuccessor(step.clone()));
                    }
                    if !structure.in_branch(&choice_port, case, step) {
                        return Err(WalkDisagreement::WrongBranch);
                    }
                    previous = step.clone();
                }
                match action {
                    Some(action) => {
                        if path.last() != Some(&action.at)
                            || structure.action_of(&action.at, &ce.role).as_ref() != Some(action)
                        {
                            return Err(WalkDisagreement::ActionMismatch);
                        }
                    }
                    None if !path.is_empty() => return Err(WalkDisagreement::ActionMismatch),
                    None => {}
                }
            }
            let mut unlimited = u64::MAX;
            let choice_event = structure
                .event(&choice_port)
                .ok_or(WalkDisagreement::UnknownChoice)?;
            match structure.merge(
                &ce.role,
                choice_event,
                [&cases[0], &cases[1]],
                max_depth,
                &mut unlimited,
            ) {
                BranchMerge::Cut | BranchMerge::Exhausted => Err(WalkDisagreement::Cut),
                BranchMerge::Merged(_) => Err(WalkDisagreement::NotTheStatedDivergence),
                BranchMerge::Diverged(found) => {
                    if found.iter().any(|divergence| {
                        (&divergence.first, &divergence.second) == (&actions[0], &actions[1])
                    }) {
                        Ok(())
                    } else {
                        Err(WalkDisagreement::NotTheStatedDivergence)
                    }
                }
            }
        }
        ProjectionDecision::Choice { .. } => Err(WalkDisagreement::NotMustMerge),
        ProjectionDecision::ActingInstance {
            event,
            owner: DecisionOwner::Environment,
            instances,
            maximum,
        } => {
            if *maximum < 2
                || structure.depth(event).is_none_or(|depth| depth > max_depth)
                || structure.role_maximum(&ce.role) != Some(*maximum)
                || instances.iter().any(|instance| *instance >= *maximum)
                || instances[0] == instances[1]
                || structure
                    .action_of(event, &ce.role)
                    .is_none_or(|action| action.direction != super::Direction::Send)
            {
                return Err(WalkDisagreement::ActionMismatch);
            }
            let has_prior_role_event = structure.events().iter().any(|candidate| {
                candidate.at != *event
                    && structure.action_of(&candidate.at, &ce.role).is_some()
                    && structure.precedes(&candidate.at, event)
            });
            if has_prior_role_event {
                return Err(WalkDisagreement::NotTheStatedDivergence);
            }
            Ok(())
        }
        ProjectionDecision::ActingInstance { .. } => Err(WalkDisagreement::ActionMismatch),
    }
}

/// How a counterexample replay settled (ADR-018 SM-7).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolReplaySettlement {
    /// The walk reproduced the stated divergence.
    Reproduced,
    /// The walk disagrees with the checked graph.
    Inconclusive(WalkDisagreement),
}

/// The result of the `ReplaySource::ProtocolAnalysis` arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolReplayResult {
    /// The settlement.
    pub settlement: ProtocolReplaySettlement,
}

impl ProtocolReplayResult {
    /// The category the result carries: a reproduced walk is a success, a
    /// disagreeing one `inconclusive`.
    #[must_use]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        use filament_semantic_value::catalog::Category;
        match self.settlement {
            ProtocolReplaySettlement::Reproduced => Category::Success,
            ProtocolReplaySettlement::Inconclusive(_) => Category::Inconclusive,
        }
    }
}
