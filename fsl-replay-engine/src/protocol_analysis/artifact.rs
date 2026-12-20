// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-24, PA-25: the projection artifacts, the FR-351 record a
//! decisive counterexample carries, and the counterexample replay walk
//! (PA-20, ADR-018 SM-7).

use filament_contract_model::CheckedNodeId;
use filament_exact::ObjectReference;
use fsl_package::protocol_view::PortRef;
use ix_trace_rs::implements;

pub(super) use fsl_replay_base::protocol_analysis::artifact::vocabulary;
pub use vocabulary::{
    AssessedRootDraft, AssessedRootMember, Correspondence, JoinPolicy, LocalEvent, LocalEventId,
    LocalEventKind, LocalGraph, MergeEvidence, OutstandingPolicy, ProjectionWitness,
};

use super::{
    BranchMerge, ChoiceBasis, DecisionOwner, GlobalStructure, MissingMember,
    ProjectionCounterexample, ProjectionDecision, WalkDisagreement,
};
use filament_semantic_value::value_path::{
    ObservationIdentity, RuntimeValuePath, ValuePathSubject,
};
use fsl_replay_base::identity::TracePosition;
use fsl_replay_base::result::{DecidingElement, SeparatingWitnessRecord};
use fsl_replay_base::shared_wire::node_id_text::node_text;

/// Copy caller-selected recording root components through the original native
/// resource owner. This supplies representation ownership, never native facts.
/// The returned lease holds the copied text's bytes; the caller keeps it for
/// as long as the copy lives.
///
/// # Errors
///
/// Returns the original resource refusal, the route's stop, or a failure to
/// allocate the copy.
#[implements("FR-896-AC-12", "FR-895-AC-58")]
pub fn copy_assessed_root_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    draft: &AssessedRootDraft,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    bounds: &filament_exact::Bounds,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<
    (AssessedRootDraft, Option<filament_exact::StorageLease>),
    fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal,
> {
    use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal as P;
    crate::protocol_analysis::admit_native_protocol_work(system, original, bounds, locus)?;
    let text_bytes = draft.observation.as_ref().map_or(0, |observation| {
        observation
            .authority
            .len()
            .saturating_add(observation.identity.len())
    });
    let lease = if text_bytes == 0 {
        None
    } else {
        Some(crate::protocol_analysis::reserve_native_protocol_storage(
            system, original, bounds, text_bytes, locus,
        )?)
    };
    let text = |value: &str| {
        let mut copy = String::new();
        copy.try_reserve_exact(value.len()).map_err(|_| {
            P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: value.len(),
                },
            ))
        })?;
        copy.push_str(value);
        Ok::<_, P>(copy)
    };
    let observation = draft
        .observation
        .as_ref()
        .map(|observation| {
            Ok::<_, P>(ObservationIdentity {
                authority: text(&observation.authority)?,
                identity: text(&observation.identity)?,
            })
        })
        .transpose()?;
    // The kernel's reference copy shares its identity handles; it allocates
    // nothing new.
    crate::protocol_analysis::admit_native_protocol_work(system, original, bounds, locus)?;
    let object = draft.object.clone();
    Ok((
        AssessedRootDraft {
            observation,
            object,
        },
        lease,
    ))
}

/// Read FR-351's object-root wire shape from a native-analyze request, under
/// the caller's route bounds and storage.
///
/// # Errors
///
/// The route's stop. The inner error is the malformed member when the
/// observation or structural object identity is malformed.
#[implements("FR-896-AC-12")]
pub fn read_assessed_root(
    value: &serde_json::Value,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<AssessedRootDraft, AssessedRootMember>, filament_exact::Stop> {
    let wire = fsl_foundation::identity_text::WireLimits::new(bounds, storage);
    let Some(root) = value.as_object() else {
        return Ok(Err(AssessedRootMember::Root));
    };
    if root.len() != 2 {
        return Ok(Err(AssessedRootMember::Root));
    }
    let Some(observation) = root
        .get("observation")
        .and_then(serde_json::Value::as_object)
    else {
        return Ok(Err(AssessedRootMember::Observation));
    };
    if observation.len() != 2 {
        return Ok(Err(AssessedRootMember::Observation));
    }
    let Some(authority) = observation
        .get("authority")
        .and_then(serde_json::Value::as_str)
        .filter(|value| !value.is_empty())
    else {
        return Ok(Err(AssessedRootMember::ObservationAuthority));
    };
    let Some(identity) = observation
        .get("identity")
        .and_then(serde_json::Value::as_str)
        .filter(|value| !value.is_empty())
    else {
        return Ok(Err(AssessedRootMember::ObservationIdentity));
    };
    let Some(subject) = root.get("subject").and_then(serde_json::Value::as_object) else {
        return Ok(Err(AssessedRootMember::Subject));
    };
    if subject.len() != 4
        || subject.get("tag").and_then(serde_json::Value::as_str) != Some("object")
    {
        return Ok(Err(AssessedRootMember::Subject));
    }
    let universe = match subject.get("universe").and_then(serde_json::Value::as_str) {
        Some(text) => fsl_replay_base::id_text::universe_from_text(text, &wire)?,
        None => None,
    };
    let Some(universe) = universe else {
        return Ok(Err(AssessedRootMember::SubjectUniverse));
    };
    let object_type = match subject.get("type").and_then(serde_json::Value::as_str) {
        Some(text) => fsl_replay_base::id_text::effective_from_text(text, &wire)?,
        None => None,
    };
    let Some(object_type) = object_type else {
        return Ok(Err(AssessedRootMember::SubjectType));
    };
    let Some(object_identity) = subject
        .get("object_identity")
        .and_then(serde_json::Value::as_str)
    else {
        return Ok(Err(AssessedRootMember::SubjectObjectIdentity));
    };
    let object_identity =
        match filament_exact::ObjectId::construct(object_identity.to_owned(), bounds, storage) {
            Ok(identity) => identity,
            Err(filament_exact::Stop::Semantic(
                filament_exact::SemanticStop::EmptyObjectIdentity,
            )) => {
                return Ok(Err(AssessedRootMember::SubjectObjectIdentity));
            }
            Err(stop) => return Err(stop),
        };
    let object = filament_exact::ObjectReference::construct(
        universe,
        object_type,
        object_identity,
        bounds,
        storage,
    )?;
    Ok(Ok(AssessedRootDraft {
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: authority.to_owned(),
            identity: identity.to_owned(),
        }),
        object: Some(object),
    }))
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
    /// The position's text bytes are reserved through `funds` before they are
    /// allocated.
    ///
    /// # Errors
    ///
    /// Returns the original resource refusal, the route's stop, an encoding
    /// failure or size overflow.
    #[implements("FR-896-AC-12", "FR-895-AC-60", "FR-895-AC-61")]
    pub(crate) fn recording_record_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
        self,
        deciding: &filament_exact::NodeKey,
        position: Option<usize>,
        native: super::recording::NativeSubject<'_, '_, M>,
        ctx: &fsl_eval::context::EvalContext<'_>,
        funds: &mut dyn super::recording::RecordingFunds,
    ) -> Result<SeparatingWitnessRecord, Box<super::recording::RecordingRefusal>> {
        use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal as P;
        use std::fmt::Write;
        let failure = super::recording::RecordingRefusal::native_prefix_failure;
        let text = fsl_replay_certificate_check::model_check::replay::native_wire::project_native_protocol_node_text(
            native.system,
            native.original,
            ctx,
            deciding,
            native.locus,
        )
        .map_err(failure)?;
        let trace_position = position
            .map(|position| {
                let position = u64::try_from(position).map_err(|_| {
                    failure(P::Key(
                        fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                    ))
                })?;
                let mut remaining = position;
                let mut digits = 0;
                loop {
                    funds.poll()?;
                    digits += 1;
                    if remaining < 10 {
                        break;
                    }
                    remaining /= 10;
                }
                funds.reserve(digits as u128)?;
                let mut text = String::new();
                text.try_reserve_exact(digits).map_err(|_| {
                    failure(P::Key(
                        fsl_eval::simulation::model::ModelKeyError::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                requested: digits,
                            },
                        ),
                    ))
                })?;
                write!(&mut text, "{position}").map_err(|_| {
                    failure(P::Fault(
                        "a reserved recording position could not be written",
                    ))
                })?;
                Ok::<_, Box<super::recording::RecordingRefusal>>(TracePosition::new(text))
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

/// The replay walk of a projection counterexample: it re-walks both paths
/// against the structure, checks each step is an admitted successor, and
/// that the walk ends in the stated divergence (PA-20).
///
/// # Errors
///
/// [`WalkDisagreement`] naming what disagrees.
#[implements("FR-573-AC-2", "FR-573-AC-3")]
pub fn replay_projection_counterexample(
    structure: &GlobalStructure,
    counterexample: &ProjectionCounterexample,
    max_depth: u64,
) -> Result<(), WalkDisagreement> {
    replay_projection_inner(structure, counterexample, max_depth, None, &mut None)
}

#[implements("FR-573-AC-2", "FR-573-AC-3", "FR-1051-AC-43")]
/// Replay a projection counterexample under the original merge budget and controls.
pub fn replay_projection_controlled(
    structure: &GlobalStructure,
    counterexample: &ProjectionCounterexample,
    budget: super::RunBudget,
    controls: fsl_replay_base::protocol_analysis::structure::vocabulary::ProjectionMergeControls<
        '_,
    >,
) -> Result<
    Result<(), WalkDisagreement>,
    fsl_replay_base::spine::protocol_structure::vocabulary::StructureError,
> {
    let mut stop = None;
    let result = replay_projection_inner(
        structure,
        counterexample,
        controls.max_depth,
        Some((budget, controls)),
        &mut stop,
    );
    match stop {
        Some(stop) => Err(stop),
        None => Ok(result),
    }
}

fn replay_projection_inner(
    structure: &GlobalStructure,
    counterexample: &ProjectionCounterexample,
    max_depth: u64,
    controls: Option<(
        super::RunBudget,
        fsl_replay_base::protocol_analysis::structure::vocabulary::ProjectionMergeControls<'_>,
    )>,
    stop: &mut Option<fsl_replay_base::spine::protocol_structure::vocabulary::StructureError>,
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
            let merge = match controls {
                Some((budget, controls)) => match structure.merge_with_cancel(
                    &ce.role,
                    choice_event,
                    [&cases[0], &cases[1]],
                    max_depth,
                    controls.calls,
                    controls.cancel,
                ) {
                    Ok(BranchMerge::Exhausted) => {
                        *stop = Some(fsl_replay_base::spine::protocol_structure::vocabulary::StructureError::Limit(super::RunLimit {
                            limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxTransitions,
                            value: budget.max_transitions,
                        }));
                        return Err(WalkDisagreement::Cut);
                    }
                    Err(cause) => {
                        *stop = Some(fsl_replay_base::spine::protocol_structure::vocabulary::StructureError::Cancelled(cause));
                        return Err(WalkDisagreement::Cut);
                    }
                    Ok(merge) => merge,
                },
                None => structure.merge(
                    &ce.role,
                    choice_event,
                    [&cases[0], &cases[1]],
                    max_depth,
                    &mut unlimited,
                ),
            };
            match merge {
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
