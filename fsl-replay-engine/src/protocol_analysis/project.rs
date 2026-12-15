// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-570: project a checked global protocol onto one role.

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_contract_model::{CheckedNodeId, CheckedPackageV2};
use filament_exact::{Cancel, CancelCause};
use fsl_package::protocol_view::{
    clause_activation_trigger, protocol_view, role_replication_maximum, PortRef, ViewRefusal,
};
use fsl_replay_base::proof_result::protocol_causes::InconclusiveCause;
use fsl_replay_base::proof_result::protocol_evidence::{
    Action, DecisionKind, DecisionOwner, ProjectionCounterexample, ProjectionDecision,
};
use fsl_replay_base::proof_result::protocol_key::{
    MissingMember, ProjectionBoundsDraft, ProjectionKeyDraft, ProtocolAnalysisKey, ProtocolPremises,
};
use fsl_replay_base::protocol_analysis::artifact::vocabulary::{
    AssessedRootDraft, Correspondence, LocalEvent, LocalEventId, LocalEventKind, LocalGraph,
    MergeEvidence, ProjectionWitness,
};
use fsl_replay_base::protocol_analysis::structure::vocabulary::{
    BranchMerge, ChoiceBasis, GlobalEventKind, RunBudget,
};
use fsl_replay_base::protocol_analysis::vocabulary::{AnalysisOutcome, PremiseRefusal, RunLimit};
use fsl_replay_base::result::replay_values::WalkDisagreement;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_base::shared_wire::node_id_text::node_text;
use fsl_replay_base::spine::protocol_structure::vocabulary::StructureError;

use super::profile::{unsupported_construct_for_profile, Profile};

mod copy;
mod native;
pub use native::project;

/// Remaining controls for one native branch merge.
pub struct ProjectionMergeControls<'a> {
    /// Maximum native merge depth.
    pub max_depth: u64,
    /// Accumulated merge calls, updated by the native merge.
    pub calls: &'a mut u64,
    /// Original cancellation handle.
    pub cancel: &'a Cancel,
}

/// Borrowed facts of the original role-events vector, sorted by the producer.
pub trait ProjectionRoleEvents {
    /// The number of selected events.
    fn len(&self) -> usize;
    /// Whether no event was selected.
    fn is_empty(&self) -> bool;
    /// Borrow an event's port and kind at its current sorted position.
    /// Returns `None` when the index is outside the selected native vector.
    fn event(&self, index: usize) -> Option<(&PortRef, &GlobalEventKind)>;
    /// Stably sort the original vector with the producer's port comparator.
    fn sort_by(&mut self, compare: &mut dyn FnMut(&PortRef, &PortRef) -> std::cmp::Ordering);
}

/// Trusted producer operations over the original projection root and structure.
///
/// Implementations must faithfully retain the original owners' validation,
/// canonical views, allocation, refusal, work and cancellation behavior. The
/// interface does not authenticate arbitrary implementations or their records.
pub trait ProjectionOperations {
    /// The original validated root, opaque to the projection algorithm.
    type Root;
    /// The original native structure, opaque to the projection algorithm.
    type Structure;

    /// Validate the supplied root at the producer's admission point.
    fn assessed_root(&self, draft: Option<AssessedRootDraft>) -> Result<Self::Root, MissingMember>;
    /// Record the deciding node and position against the original root.
    fn record(
        &self,
        root: &Self::Root,
        deciding: &CheckedNodeId,
        position: usize,
    ) -> Result<SeparatingWitnessRecord, MissingMember>;
    /// Build the native structure after the original capture and cancellation poll.
    fn build_structure(
        &self,
        package: &CheckedPackageV2,
        protocol: &CheckedNodeId,
        budget: RunBudget,
        cancel: &Cancel,
    ) -> Result<Self::Structure, StructureError>;
    /// Lazily borrow every native event in unchanged slice order and cardinality.
    /// Enumerated positions are the indices accepted by [`Self::merge_with_cancel`].
    fn events<'s>(
        &self,
        structure: &'s Self::Structure,
    ) -> impl ExactSizeIterator<Item = (&'s PortRef, &'s GlobalEventKind)> + 's;
    /// The native causal depth of a port.
    fn depth(&self, structure: &Self::Structure, at: &PortRef) -> Option<u64>;
    /// Whether the native structure extends beyond the horizon.
    fn is_cut(&self, structure: &Self::Structure, max_depth: u64) -> bool;
    /// The native covering-edge count.
    fn transition_count(&self, structure: &Self::Structure) -> u64;
    /// The original role-relative communication action.
    fn action_of(
        &self,
        structure: &Self::Structure,
        at: &PortRef,
        role: &CheckedNodeId,
    ) -> Option<Action>;
    /// Whether one native event causally precedes another.
    fn precedes(&self, structure: &Self::Structure, first: &PortRef, second: &PortRef) -> bool;
    /// Read the native decision, moving its existing cases vector without cloning.
    fn decision_point<'s>(
        &self,
        structure: &'s Self::Structure,
        at: &PortRef,
    ) -> Option<(DecisionKind, Option<&'s CheckedNodeId>, Vec<CheckedNodeId>)>;
    /// Apply the original role-relative choice classification.
    fn classify(
        &self,
        structure: &Self::Structure,
        role: &CheckedNodeId,
        choice: &PortRef,
    ) -> Option<ChoiceBasis>;
    /// Merge the original native event's cases with the original remaining budget.
    ///
    /// `event_index` must come from enumerating this same structure's unchanged
    /// [`Self::events`] iterator, not a filtered, sorted or role-events position.
    /// Returns `Ok(None)` when that required native index is absent.
    fn merge_with_cancel(
        &self,
        structure: &Self::Structure,
        role: &CheckedNodeId,
        event_index: usize,
        cases: [&CheckedNodeId; 2],
        controls: ProjectionMergeControls<'_>,
    ) -> Result<Option<BranchMerge>, CancelCause>;
    /// Find the original canonical shortest causal path.
    fn shortest_path(
        &self,
        structure: &Self::Structure,
        from: &PortRef,
        to: &PortRef,
    ) -> Option<Vec<PortRef>>;
    /// Lend the original selected vector while the producer constructs an owned result.
    fn with_role_events<R>(
        &self,
        structure: &Self::Structure,
        role: &CheckedNodeId,
        use_events: impl FnOnce(&mut dyn ProjectionRoleEvents) -> R,
    ) -> R;
    /// Compute the original induced covering relation under the native limit.
    fn induced_cover(
        &self,
        structure: &Self::Structure,
        kept: &[&PortRef],
        max_transitions: u64,
    ) -> Result<Vec<(usize, usize)>, RunLimit>;
    /// Rewalk the counterexample through the original projection replay arm.
    fn replay_projection_counterexample(
        &self,
        structure: &Self::Structure,
        counterexample: &ProjectionCounterexample,
        max_depth: u64,
        controls: Option<(RunBudget, ProjectionMergeControls<'_>)>,
    ) -> Result<Result<(), WalkDisagreement>, StructureError>;
}

/// A projection request (PA-5). Key members are optional so that the key
/// builder names the first absent one (PA-13); premises (a) and (b) are
/// read from the package (PA-6).
#[derive(Clone, Debug)]
pub struct ProjectionRequest {
    /// The `protocol_clause` node.
    pub protocol: CheckedNodeId,
    /// The FR-288 qualified definition key.
    pub definition_key: Option<String>,
    /// The role node to project onto.
    pub role: CheckedNodeId,
    /// The profile word.
    pub profile: Option<String>,
    /// The bounds.
    pub bounds: Option<ProjectionBoundsDraft>,
    /// The claim's assessed-subject root (FR-574); not a key member.
    pub assessed_root: Option<AssessedRootDraft>,
    /// The run limits (PA-14); not key members.
    pub budget: RunBudget,
}

/// A request the engine refuses before any analysis.
#[derive(Debug, thiserror::Error)]
pub enum ProjectionRefusal {
    /// The original owner refused a retained native request copy.
    #[error("projection request copy refused: {0:?}")]
    Retention(filament_exact::ValueFundingError<fsl_foundation::budget::OutputAdmissionFailure>),
    /// The checked native selection differs from its requested binding.
    #[error("projection request binding differs: {0}")]
    Binding(&'static str),
    /// A key member or the assessed-subject root is absent.
    #[error(transparent)]
    Missing(#[from] MissingMember),
    /// The profile word is not a supported profile.
    #[error(
        "invalid_runtime_input/invalid-value: the member `profile` is `{0}`, not `bounded` or `bounded-static`"
    )]
    InvalidProfile(String),
    /// The role is not a role of the clause.
    #[error("invalid_runtime_input/invalid-value: the member `role` names no role of the clause")]
    UnknownRole(CheckedNodeId),
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// Premises (a) and (b) were not built.
    #[error(transparent)]
    Premises(#[from] PremiseRefusal),
    /// The structure contradicts itself: an engine fault, never a result.
    #[error("the protocol structure is inconsistent: {0}")]
    Inconsistent(&'static str),
    /// The structure did not build for a reason other than a run limit.
    #[error(transparent)]
    Structure(StructureError),
    /// The caller cancelled the analysis.
    #[error("the projection was cancelled: {0:?}")]
    Cancelled(CancelCause),
}

/// The settlement of one projection (PA-20).
pub type ProjectionOutcome = (
    ProtocolAnalysisKey,
    AnalysisOutcome<ProjectionWitness, ProjectionCounterexample>,
);

/// Execute the concrete native projection under the original request and output owner.
/// Generic producer operations cannot construct this immutable completion.
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
pub fn project_native<'r, 'p>(
    package: &'p CheckedPackageV2,
    request: &'r ProjectionRequest,
    cancel: &'r Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> (
    Result<
        super::ProtocolAnalysisResult<'r, 'p, ProjectionWitness, ProjectionCounterexample>,
        ProjectionRefusal,
    >,
    Option<RunBudget>,
) {
    let mut budget = None;
    let outcome = project_inner(
        package,
        std::borrow::Cow::Borrowed(request),
        cancel,
        &mut |value| budget = Some(value),
        &native::NativeProjectionOperations,
        crate::spine::protocol_premises::protocol_premises_from_view,
        Some(output),
    )
    .map(|observations| {
        super::ProtocolAnalysisResult::projection(package, request, cancel, observations)
    });
    (outcome, budget)
}

fn result(
    key: ProtocolAnalysisKey,
    outcome: AnalysisOutcome<ProjectionWitness, ProjectionCounterexample>,
) -> ProjectionOutcome {
    (key, outcome)
}

/// Project the protocol using the supplied premise and structure builders,
/// capturing its budget.
///
/// The structure builder runs after admission, budget capture and the first
/// cancellation poll.
/// Premises are read first, before validation, capture or cancellation polling.
/// The caller supplies a trusted producer operation that faithfully derives
/// canonical premise groups (a) and (b) from the exact package and protocol,
/// preserving the native premise refusals. Arbitrary supplied premises are not
/// authenticated by projection replay, the assessed root or settlement.
///
/// # Errors
///
/// [`ProjectionRefusal`] for a request the engine refuses at admission, a failed
/// structure build, or cancellation while charging the run's work budget.
#[implements("FR-621-AC-37")]
#[implements("FR-276-AC-7")]
pub fn project_accounted<O: ProjectionOperations>(
    package: &CheckedPackageV2,
    request: ProjectionRequest,
    cancel: &Cancel,
    capture: &mut dyn FnMut(RunBudget),
    operations: &O,
    read_premises: fn(
        &CheckedPackageV2,
        &CheckedNodeId,
    ) -> Result<ProtocolPremises, PremiseRefusal>,
) -> Result<ProjectionOutcome, ProjectionRefusal> {
    project_inner(
        package,
        std::borrow::Cow::Owned(request),
        cancel,
        capture,
        operations,
        read_premises,
        None,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "the original producer hooks and concrete native copy owner"
)]
fn project_inner<O: ProjectionOperations>(
    package: &CheckedPackageV2,
    mut request: std::borrow::Cow<'_, ProjectionRequest>,
    cancel: &Cancel,
    capture: &mut dyn FnMut(RunBudget),
    operations: &O,
    read_premises: fn(
        &CheckedPackageV2,
        &CheckedNodeId,
    ) -> Result<ProtocolPremises, PremiseRefusal>,
    mut output: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<ProjectionOutcome, ProjectionRefusal> {
    let native_replay = output.is_some();
    let premises = read_premises(package, &request.protocol)?;
    let role_text = node_text(&request.role).map_err(|_| MissingMember::new("role"))?;
    let definition_key = match &mut request {
        std::borrow::Cow::Owned(request) => request.definition_key.take(),
        std::borrow::Cow::Borrowed(request) => request
            .definition_key
            .as_deref()
            .map(|text| {
                copy::text(
                    text,
                    output
                        .as_deref_mut()
                        .expect("borrowed native request has its original output owner"),
                )
            })
            .transpose()?,
    };
    let key = ProtocolAnalysisKey::projection(ProjectionKeyDraft {
        definition_key,
        role: Some(role_text),
        profile: request.profile.clone(),
        channels: Some(premises.channels),
        choices: Some(premises.choices),
        bounds: request.bounds,
    })?;
    let ProtocolAnalysisKey::Projection(held) = &key else {
        unreachable!("the projection builder returns a projection key");
    };
    let max_depth = held.bounds.max_depth;
    let profile = request.profile.as_deref().and_then(Profile::from_wire);
    let Some(profile) = profile else {
        return Err(ProjectionRefusal::InvalidProfile(match &mut request {
            std::borrow::Cow::Owned(request) => request.profile.take().unwrap_or_default(),
            std::borrow::Cow::Borrowed(request) => copy::text(
                request.profile.as_deref().unwrap_or_default(),
                output.as_deref_mut().expect("native request owner"),
            )?,
        }));
    };
    let root = match &mut request {
        std::borrow::Cow::Owned(request) => request.assessed_root.take(),
        std::borrow::Cow::Borrowed(request) => request
            .assessed_root
            .as_ref()
            .map(|root| copy::root(root, output.as_deref_mut().expect("native request owner")))
            .transpose()?,
    };
    let root = operations.assessed_root(root)?;
    let view = protocol_view(package, &request.protocol)?;
    if !view.roles().iter().any(|role| **role == request.role) {
        let role = match request {
            std::borrow::Cow::Owned(request) => request.role,
            std::borrow::Cow::Borrowed(request) => super::arena::copy_observation_node_funded(
                &request.role,
                output.as_deref_mut().expect("native request owner"),
            )
            .map_err(ProjectionRefusal::Retention)?,
        };
        return Err(ProjectionRefusal::UnknownRole(role));
    }
    if native_replay
        && !super::native_result::definition_matches(
            package,
            &request.protocol,
            request.definition_key.as_deref(),
        )
    {
        return Err(ProjectionRefusal::Binding("selected protocol definition"));
    }
    if let Some(cause) = unsupported_construct_for_profile(package, &request.protocol, profile)? {
        return Ok(result(key, AnalysisOutcome::Unsupported(cause)));
    }
    let replication_maximum = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == request.role)
        .map(role_replication_maximum)
        .transpose()?
        .flatten();
    capture(request.budget);
    poll_cancel(cancel)?;
    let structure =
        match operations.build_structure(package, &request.protocol, request.budget, cancel) {
            Ok(structure) => structure,
            Err(StructureError::Limit(limit)) => {
                poll_cancel(cancel)?;
                return Ok(result(key, AnalysisOutcome::Failed(limit)));
            }
            Err(StructureError::Cancelled(cause)) => {
                return Err(ProjectionRefusal::Cancelled(cause));
            }
            Err(other) => return Err(ProjectionRefusal::Structure(other)),
        };
    let role = &request.role;

    if replication_maximum.is_some_and(|maximum| maximum >= 2) {
        let role_actions: Vec<_> = operations
            .events(&structure)
            .filter_map(|(at, _)| {
                operations
                    .action_of(&structure, at, role)
                    .map(|action| (at, action))
            })
            .collect();
        if let Some((at, _)) = role_actions.iter().find(|(candidate, action)| {
            action.direction == fsl_replay_base::proof_result::protocol_evidence::Direction::Send
                && operations
                    .depth(&structure, candidate)
                    .is_some_and(|depth| depth <= max_depth)
                && !role_actions.iter().any(|(prior, _)| {
                    prior != candidate && operations.precedes(&structure, prior, candidate)
                })
        }) {
            poll_cancel(cancel)?;
            let position = operations
                .depth(&structure, at)
                .map(|depth| usize::try_from(depth.saturating_sub(1)).unwrap_or(usize::MAX))
                .unwrap_or_default();
            let separating_witness = operations.record(&root, &at.node, position)?;
            poll_cancel(cancel)?;
            let counterexample = ProjectionCounterexample {
                key: key.clone(),
                role: role.clone(),
                decision: ProjectionDecision::ActingInstance {
                    event: (*at).clone(),
                    owner: DecisionOwner::Environment,
                    instances: [0, 1],
                    maximum: replication_maximum.unwrap_or(0),
                },
                separating_witness,
            };
            let mut remaining = request
                .budget
                .max_transitions
                .saturating_sub(operations.transition_count(&structure));
            let outcome = replay_candidate(
                operations,
                &structure,
                counterexample,
                max_depth,
                native_replay.then_some((
                    request.budget,
                    ProjectionMergeControls {
                        max_depth,
                        calls: &mut remaining,
                        cancel,
                    },
                )),
            )?;
            poll_cancel(cancel)?;
            return Ok(result(key, outcome));
        }
    }

    let mut cut = operations.is_cut(&structure, max_depth);
    // Each comparison of two runs is a transition against the run limit,
    // beyond the covering edges the structure already holds.
    let mut merge_calls = request
        .budget
        .max_transitions
        .saturating_sub(operations.transition_count(&structure));
    let mut evidence = Vec::new();
    let mut best: Option<Candidate> = None;
    for (event_index, (at, _)) in operations.events(&structure).enumerate() {
        poll_cancel(cancel)?;
        let Some((_, _, cases)) = operations.decision_point(&structure, at) else {
            continue;
        };
        if operations
            .depth(&structure, at)
            .is_some_and(|depth| depth > max_depth)
        {
            continue;
        }
        let Some(basis) = operations.classify(&structure, role, at) else {
            continue;
        };
        let mut merged = Vec::new();
        if basis == ChoiceBasis::MustMerge {
            for (first, case_first) in cases.iter().enumerate() {
                for case_second in &cases[first + 1..] {
                    let merge = operations
                        .merge_with_cancel(
                            &structure,
                            role,
                            event_index,
                            [case_first, case_second],
                            ProjectionMergeControls {
                                max_depth,
                                calls: &mut merge_calls,
                                cancel,
                            },
                        )
                        .map_err(ProjectionRefusal::Cancelled)?
                        .ok_or(ProjectionRefusal::Inconsistent(
                            "merge event index is outside the native events",
                        ))?;
                    match merge {
                        BranchMerge::Merged(pairs) => merged.extend(pairs),
                        BranchMerge::Cut => cut = true,
                        BranchMerge::Exhausted => {
                            poll_cancel(cancel)?;
                            return Ok(result(
                                key,
                                AnalysisOutcome::Failed(RunLimit {
                                    limit: ModelCheckLimit::MaxTransitions,
                                    value: request.budget.max_transitions,
                                }),
                            ));
                        }
                        BranchMerge::Diverged(divergences) => {
                            for divergence in divergences {
                                let side = |action: Option<Action>, case: &CheckedNodeId| {
                                    let path = match &action {
                                        Some(action) => operations
                                            .shortest_path(&structure, at, &action.at)
                                            .ok_or_else(|| {
                                                ProjectionRefusal::Inconsistent(
                                                    "a divergent action does not follow its choice",
                                                )
                                            })?,
                                        None => Vec::new(),
                                    };
                                    Ok::<_, ProjectionRefusal>(Side {
                                        action,
                                        case: case.clone(),
                                        path,
                                    })
                                };
                                let candidate = Candidate::new(
                                    at.clone(),
                                    side(divergence.first, case_first)?,
                                    side(divergence.second, case_second)?,
                                );
                                if best
                                    .as_ref()
                                    .is_none_or(|held| candidate.rank() < held.rank())
                                {
                                    best = Some(candidate);
                                }
                            }
                        }
                    }
                }
            }
        }
        merged.retain(|(first, second)| first != second);
        merged.sort();
        merged.dedup();
        evidence.push(MergeEvidence {
            choice: at.clone(),
            basis,
            merged,
        });
    }

    poll_cancel(cancel)?;
    if let Some(candidate) = best {
        let counterexample = candidate.finish(operations, &structure, key.clone(), role, &root)?;
        let outcome = replay_candidate(
            operations,
            &structure,
            counterexample,
            max_depth,
            native_replay.then_some((
                request.budget,
                ProjectionMergeControls {
                    max_depth,
                    calls: &mut merge_calls,
                    cancel,
                },
            )),
        )?;
        poll_cancel(cancel)?;
        return Ok(result(key, outcome));
    }
    if cut {
        return Ok(result(
            key,
            AnalysisOutcome::Inconclusive(InconclusiveCause::Horizon),
        ));
    }
    let activation = clause_activation_trigger(package, &request.protocol)?;
    poll_cancel(cancel)?;
    match witness(
        operations,
        &structure,
        key.clone(),
        role,
        request.budget,
        evidence,
        activation,
    ) {
        Ok(witness) => {
            poll_cancel(cancel)?;
            Ok(result(key, AnalysisOutcome::Proved(witness)))
        }
        Err(WitnessFailure::Limit(limit)) => {
            poll_cancel(cancel)?;
            Ok(result(key, AnalysisOutcome::Failed(limit)))
        }
        Err(WitnessFailure::Inconsistent(reason)) => Err(ProjectionRefusal::Inconsistent(reason)),
    }
}

#[implements("FR-573-AC-2", "FR-573-AC-3", "FR-573-AC-5", "FR-276-AC-7")]
fn replay_candidate<O: ProjectionOperations>(
    operations: &O,
    structure: &O::Structure,
    counterexample: ProjectionCounterexample,
    max_depth: u64,
    controls: Option<(RunBudget, ProjectionMergeControls<'_>)>,
) -> Result<AnalysisOutcome<ProjectionWitness, ProjectionCounterexample>, ProjectionRefusal> {
    match operations.replay_projection_counterexample(
        structure,
        &counterexample,
        max_depth,
        controls,
    ) {
        Ok(Ok(())) => Ok(AnalysisOutcome::Refuted(counterexample)),
        Ok(Err(_)) => Ok(AnalysisOutcome::Inconclusive(
            InconclusiveCause::ReplayDisagreed,
        )),
        Err(StructureError::Limit(limit)) => Ok(AnalysisOutcome::Failed(limit)),
        Err(StructureError::Cancelled(cause)) => Err(ProjectionRefusal::Cancelled(cause)),
        Err(other) => Err(ProjectionRefusal::Structure(other)),
    }
}

#[implements("FR-276-AC-7")]
fn poll_cancel(cancel: &Cancel) -> Result<(), ProjectionRefusal> {
    if cancel.poll() {
        return Err(ProjectionRefusal::Cancelled(
            cancel
                .cause()
                .expect("a cancelled handle records its cancellation cause"),
        ));
    }
    Ok(())
}

struct Side {
    action: Option<Action>,
    case: CheckedNodeId,
    path: Vec<PortRef>,
}

struct Candidate {
    choice: PortRef,
    a: Side,
    b: Side,
}

impl Candidate {
    /// Path A is the path to an action when the other side has ended, else
    /// the canonically first path (FR-570).
    fn new(choice: PortRef, first: Side, second: Side) -> Self {
        let swap = match (&first.action, &second.action) {
            (None, Some(_)) => true,
            (Some(_), None) => false,
            _ => second.path < first.path,
        };
        if swap {
            Self {
                choice,
                a: second,
                b: first,
            }
        } else {
            Self {
                choice,
                a: first,
                b: second,
            }
        }
    }

    /// PA-11: length, then choice node id, then the two paths.
    fn rank(&self) -> (usize, &PortRef, &Vec<PortRef>, &Vec<PortRef>) {
        (
            self.a.path.len() + self.b.path.len(),
            &self.choice,
            &self.a.path,
            &self.b.path,
        )
    }

    #[implements("FR-574-AC-4")]
    fn finish<O: ProjectionOperations>(
        self,
        operations: &O,
        structure: &O::Structure,
        key: ProtocolAnalysisKey,
        role: &CheckedNodeId,
        root: &O::Root,
    ) -> Result<ProjectionCounterexample, ProjectionRefusal> {
        let point = operations.decision_point(structure, &self.choice);
        let owner = point
            .as_ref()
            .and_then(|(_, owner, _)| *owner)
            .map_or(DecisionOwner::Environment, |owner| {
                DecisionOwner::Role(owner.clone())
            });
        let kind = point.map_or(DecisionKind::Choice, |(kind, _, _)| kind);
        let deciding = self
            .a
            .action
            .as_ref()
            .map_or_else(|| self.choice.node.clone(), |action| action.at.node.clone());
        let separating_witness =
            operations.record(root, &deciding, self.a.path.len().saturating_sub(1))?;
        Ok(ProjectionCounterexample {
            key,
            role: role.clone(),
            decision: ProjectionDecision::Choice {
                point: kind,
                choice: self.choice.node,
                owner,
                cases: [self.a.case, self.b.case],
                paths: [self.a.path, self.b.path],
                actions: Box::new([self.a.action, self.b.action]),
            },
            separating_witness,
        })
    }
}

enum WitnessFailure {
    Limit(RunLimit),
    Inconsistent(&'static str),
}

#[implements("FR-570-AC-1")]
fn witness<O: ProjectionOperations>(
    operations: &O,
    structure: &O::Structure,
    key: ProtocolAnalysisKey,
    role: &CheckedNodeId,
    budget: RunBudget,
    merge_evidence: Vec<MergeEvidence>,
    activation: Option<CheckedNodeId>,
) -> Result<ProjectionWitness, WitnessFailure> {
    operations.with_role_events(structure, role, |kept| {
        kept.sort_by(&mut |left, right| {
            operations
                .depth(structure, left)
                .cmp(&operations.depth(structure, right))
                .then_with(|| left.cmp(right))
        });
        let mut correspondence = BTreeMap::new();
        let mut events = Vec::new();
        for position in 0..kept.len() {
            let (at, kind) = kept.event(position).ok_or(WitnessFailure::Inconsistent(
                "role event index is outside the selected events",
            ))?;
            let id = LocalEventId(u32::try_from(position).unwrap_or(u32::MAX));
            let kind = match kind {
                GlobalEventKind::Send(_) | GlobalEventKind::Receive(_) => {
                    let action = operations.action_of(structure, at, role);
                    match action {
                        Some(action)
                            if action.direction
                                == fsl_replay_base::proof_result::protocol_evidence::Direction::Send =>
                        {
                            LocalEventKind::Send {
                                peer: action.peer,
                                message_type: action.message_type,
                            }
                        }
                        Some(action) => LocalEventKind::Receive {
                            peer: action.peer,
                            message_type: action.message_type,
                        },
                        None => continue,
                    }
                }
                GlobalEventKind::Choice { owner, .. } if owner == role => {
                    LocalEventKind::InternalChoice
                }
                GlobalEventKind::Choice { .. } => LocalEventKind::ExternalChoice,
                GlobalEventKind::Region { .. } => LocalEventKind::ParallelRegion,
                GlobalEventKind::Join {
                    policy,
                    joined,
                    outstanding,
                    ..
                } => LocalEventKind::ParallelJoin {
                    policy: policy.clone(),
                    joined: joined.clone(),
                    outstanding: *outstanding,
                },
                GlobalEventKind::Control {
                    operation,
                    maximum,
                    window,
                    record_type,
                    ..
                } => LocalEventKind::ControlAction {
                    operation: *operation,
                    maximum: *maximum,
                    window: window.clone(),
                    record_type: record_type.clone(),
                },
            };
            correspondence.insert(at.clone(), id);
            events.push(LocalEvent { id, kind });
        }
        let mut ids: Vec<Option<LocalEventId>> = Vec::with_capacity(kept.len());
        for position in 0..kept.len() {
            let (at, _) = kept.event(position).ok_or(WitnessFailure::Inconsistent(
                "role event index is outside the selected events",
            ))?;
            ids.push(correspondence.get(at).copied());
        }
        let mut ats: Vec<&PortRef> = Vec::with_capacity(kept.len());
        for position in 0..kept.len() {
            let (at, _) = kept.event(position).ok_or(WitnessFailure::Inconsistent(
                "role event index is outside the selected events",
            ))?;
            ats.push(at);
        }
        let mut edges: Vec<(LocalEventId, LocalEventId)> = operations
            .induced_cover(structure, &ats, budget.max_transitions)
            .map_err(WitnessFailure::Limit)?
            .into_iter()
            .filter_map(|(from, to)| Some((ids[from]?, ids[to]?)))
            .collect();
        edges.sort();
        let mut alternatives: Vec<(LocalEventId, LocalEventId)> = merge_evidence
            .iter()
            .flat_map(|held| &held.merged)
            .filter_map(|(first, second)| {
                let (a, b) = (correspondence.get(first)?, correspondence.get(second)?);
                Some((*a.min(b), *a.max(b)))
            })
            .collect();
        alternatives.sort();
        alternatives.dedup();
        if let Some(trigger) = activation {
            let shift = |id: &mut LocalEventId| id.0 = id.0.saturating_add(1);
            for event in &mut events {
                shift(&mut event.id);
            }
            for id in correspondence.values_mut() {
                shift(id);
            }
            for (from, to) in &mut edges {
                shift(from);
                shift(to);
            }
            for (first, second) in &mut alternatives {
                shift(first);
                shift(second);
            }
            let mut incoming = vec![false; events.len()];
            for (_, to) in &edges {
                if let Some(marked) = incoming.get_mut(to.0.saturating_sub(1) as usize) {
                    *marked = true;
                }
            }
            let mut activation_edges: Vec<_> = incoming
                .iter()
                .enumerate()
                .filter_map(|(at, has_incoming)| {
                    (!has_incoming).then_some((LocalEventId(0), LocalEventId(at as u32 + 1)))
                })
                .collect();
            edges.append(&mut activation_edges);
            edges.sort();
            events.insert(
                0,
                LocalEvent {
                    id: LocalEventId(0),
                    kind: LocalEventKind::Activate { trigger },
                },
            );
        }
        let global_only = operations
            .events(structure)
            .filter_map(|(at, kind)| match kind {
                GlobalEventKind::Control {
                    operation:
                        fsl_package::protocol_view::ControlOperation::Check
                        | fsl_package::protocol_view::ControlOperation::Fence,
                    ..
                } => Some(at.clone()),
                _ => None,
            })
            .collect();
        Ok(ProjectionWitness {
            key,
            local_graph: LocalGraph {
                events,
                edges,
                alternatives,
            },
            correspondence: Correspondence(correspondence, global_only),
            merge_evidence,
        })
    })
}
