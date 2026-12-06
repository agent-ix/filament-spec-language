// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-16, PA-19: how a realizability play reads the one `fsl-eval`
//! protocol transition system: which role takes a step, with what action and
//! observation, and what a state's findings decide. The engine's search, its
//! strategy replay walk and the counterexample replay arm (PA-20) all read
//! the arena through these functions, so each computes observation classes
//! with the one `observations` function.

use std::collections::BTreeMap;

use filament_contract_model::CheckedNodeId;
use fsl_eval::simulation::model::ModelFinding;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepKind,
};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_package::protocol_view::ViewRefusal;

use super::{ObservationClass, Observed, ProtocolPremises, StrategyAction};

/// Why the arena could not be read.
#[derive(Debug, thiserror::Error)]
pub enum ArenaError {
    /// The request owner refused funded comparison of the retained witness.
    #[error(transparent)]
    WitnessComparison(#[from] crate::ReplayRefusal),
    /// The request owner refused or could not type-check the protocol witness wire comparison.
    #[error(transparent)]
    WitnessCodec(#[from] crate::CauseCodecError),
    /// The protocol refused while settling an initial state.
    #[error(transparent)]
    Protocol(fsl_eval::simulation::protocol::ProtocolRefusal),
    /// The request owner refused retaining or comparing protocol observations.
    #[error("the request owner refused protocol observation work: {0:?}")]
    Admission(OutputAdmissionFailure),
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// An expansion stopped: an evaluation broke.
    #[error("the arena expansion stopped: {0:?}")]
    Stopped(ExpansionStop),
    /// A step names a node the linked package does not hold.
    #[error("the step at `{0}` names no node of the linked package")]
    UnnamedNode(String),
}

impl From<ExpansionStop> for ArenaError {
    fn from(stop: ExpansionStop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<OutputAdmissionFailure> for ArenaError {
    fn from(failure: OutputAdmissionFailure) -> Self {
        Self::Admission(failure)
    }
}

/// The names the arena's steps resolve to in the linked package.
pub struct ArenaNames {
    /// Each control by its declared name; `None` for a shared name.
    controls: BTreeMap<String, Option<CheckedNodeId>>,
    /// Each channel by its declared name; `None` for a shared name.
    channels: BTreeMap<String, Option<CheckedNodeId>>,
    /// Each channel's (sender, receiver) roles, by channel node.
    ends: BTreeMap<CheckedNodeId, (usize, usize)>,
    /// The roles, ascending.
    roles: Vec<CheckedNodeId>,
    /// The progress and terminal obligation: the `finish` member.
    finish: CheckedNodeId,
    /// The holder of the safety obligations: the clause.
    clause: CheckedNodeId,
}

impl ArenaNames {
    /// The names of one protocol clause, from its controls and channels
    /// by declared name, its roles, `finish` member and clause node, and
    /// the premises that give each channel its ends.
    pub(crate) fn from_parts(
        named_controls: Vec<(String, CheckedNodeId)>,
        named_channels: Vec<(String, CheckedNodeId)>,
        mut roles: Vec<CheckedNodeId>,
        finish: CheckedNodeId,
        clause: CheckedNodeId,
        premises: &ProtocolPremises,
    ) -> Self {
        // A name two nodes share resolves to neither.
        let by_name = |named: Vec<(String, CheckedNodeId)>| {
            let mut held: BTreeMap<String, Option<CheckedNodeId>> = BTreeMap::new();
            for (name, id) in named {
                held.entry(name)
                    .and_modify(|shared| *shared = None)
                    .or_insert_with(|| Some(id));
            }
            held
        };
        roles.sort();
        let index = |id: &CheckedNodeId| roles.binary_search(id).ok();
        let mut ends = BTreeMap::new();
        for channel in &premises.channels {
            if let (Some(sender), Some(receiver)) =
                (index(&channel.sender), index(&channel.receiver))
            {
                ends.insert(channel.channel.clone(), (sender, receiver));
            }
        }
        Self {
            controls: by_name(named_controls),
            channels: by_name(named_channels),
            ends,
            roles,
            finish,
            clause,
        }
    }

    /// The roles, ascending by node.
    #[must_use]
    pub fn roles(&self) -> &[CheckedNodeId] {
        &self.roles
    }

    /// The `finish` member: the progress and terminal obligation.
    #[must_use]
    pub fn finish(&self) -> &CheckedNodeId {
        &self.finish
    }

    /// Borrow the stored control-name entries, including their ambiguity marks.
    pub fn control_members(&self) -> &BTreeMap<String, Option<CheckedNodeId>> {
        &self.controls
    }

    /// Borrow the stored channel-name entries, including their ambiguity marks.
    pub fn channel_members(&self) -> &BTreeMap<String, Option<CheckedNodeId>> {
        &self.channels
    }

    /// The clause: the holder of the safety obligations.
    #[must_use]
    pub fn clause(&self) -> &CheckedNodeId {
        &self.clause
    }

    /// The control `fsl-eval` names by the path `path`: `fsl-eval` exposes
    /// a step's control only as this string.
    #[ix_trace_rs::string_edge]
    pub(crate) fn node(&self, path: &str) -> Result<&CheckedNodeId, ArenaError> {
        let name = path.rsplit('/').next().unwrap_or(path);
        self.controls
            .get(name)
            .and_then(Option::as_ref)
            .ok_or_else(|| ArenaError::UnnamedNode(path.to_owned()))
    }

    /// The channel `fsl-eval` names `qualified`: `fsl-eval` exposes a
    /// step's channel only as this string.
    #[ix_trace_rs::string_edge]
    pub(crate) fn channel_node(&self, qualified: &str) -> Result<&CheckedNodeId, ArenaError> {
        let name = qualified.rsplit("::").next().unwrap_or(qualified);
        self.channels
            .get(name)
            .and_then(Option::as_ref)
            .ok_or_else(|| ArenaError::UnnamedNode(qualified.to_owned()))
    }

    /// The (sender, receiver) roles of the channel `fsl-eval` names
    /// `qualified`.
    fn channel(&self, qualified: &str) -> Result<(usize, usize), ArenaError> {
        self.ends
            .get(self.channel_node(qualified)?)
            .copied()
            .ok_or_else(|| ArenaError::UnnamedNode(qualified.to_owned()))
    }
}

/// A role's step: the role (an index into [`ArenaNames::roles`]), its action
/// and what it observes.
#[derive(Clone, Debug)]
pub struct RoleStep {
    /// The role's index.
    pub role: usize,
    /// The action.
    pub action: StrategyAction,
    /// What the role observes at this step, in order.
    pub observed: Vec<Observed>,
}

/// What a play has shown its roles: each started instance's captures, as
/// bound when the play first reached the instance live, by ordinal, and
/// each role's own sends and receives with their records, in step order.
#[derive(Clone)]
pub struct Seen {
    captures: BTreeMap<u64, Vec<u8>>,
    steps: Vec<ObservationClass>,
}

impl Seen {
    /// Nothing shown to any of `roles` roles.
    #[must_use]
    pub fn new(roles: usize) -> Self {
        Self {
            captures: BTreeMap::new(),
            steps: vec![Vec::new(); roles],
        }
    }

    /// This play extended by `step`, when a role takes it.
    #[must_use]
    pub fn extended(
        &self,
        step: Option<&RoleStep>,
        owner: &mut OutputAdmission,
    ) -> Result<Self, ArenaError> {
        if let Some(step) = step {
            charge_observation_work(&step.observed, owner)?;
        }
        let mut next = self.clone();
        if let Some(step) = step {
            next.steps[step.role].extend(step.observed.iter().cloned());
        }
        Ok(next)
    }

    /// Whether some role's own steps exceed `max_history`.
    #[must_use]
    pub fn exceeds(&self, max_history: u64) -> bool {
        self.steps
            .iter()
            .any(|own| u64::try_from(own.len()).unwrap_or(u64::MAX) > max_history)
    }

    /// The observation of every role after this play: the bound captures
    /// every role holds (FR-218), then the role's own sends and receives in
    /// step order (PA-16). The one function the search, the strategy walk
    /// and the counterexample replay compute classes with.
    #[must_use]
    pub fn observations(
        &self,
        owner: &mut OutputAdmission,
    ) -> Result<Vec<ObservationClass>, ArenaError> {
        for observations in &self.steps {
            let capture_work = self.captures.values().fold(0u64, |total, payload| {
                total.saturating_add(observation_work_bytes(payload.len()))
            });
            owner.admit_work(capture_work)?;
            charge_observation_work(observations, owner)?;
        }
        let observations = self
            .steps
            .iter()
            .map(|own| {
                self.captures
                    .iter()
                    .map(|(instance, payload)| Observed::Captures {
                        instance: *instance,
                        payload: payload.clone(),
                    })
                    .chain(own.iter().cloned())
                    .collect()
            })
            .collect();
        Ok(observations)
    }

    /// Whether this role's observation class matches another under the
    /// request's funded work budget, without copying either class.
    pub(crate) fn same_observations(
        &self,
        other: &Self,
        role: usize,
        owner: &mut OutputAdmission,
    ) -> Result<bool, ArenaError> {
        if self.captures.len() != other.captures.len()
            || self.steps.get(role).map(Vec::len) != other.steps.get(role).map(Vec::len)
        {
            return Ok(false);
        }
        let mut left_captures = self.captures.iter();
        let mut right_captures = other.captures.iter();
        loop {
            match (left_captures.next(), right_captures.next()) {
                (Some((left_id, left_payload)), Some((right_id, right_payload))) => {
                    owner.admit_work(
                        observation_work_bytes(left_payload.len())
                            .saturating_add(observation_work_bytes(right_payload.len())),
                    )?;
                    if left_id != right_id || left_payload != right_payload {
                        return Ok(false);
                    }
                }
                (None, None) => break,
                _ => return Ok(false),
            }
        }
        let (Some(left_steps), Some(right_steps)) = (self.steps.get(role), other.steps.get(role))
        else {
            return Ok(false);
        };
        for (left, right) in left_steps.iter().zip(right_steps) {
            let work = observation_work(left).saturating_add(observation_work(right));
            owner.admit_work(work)?;
            if left != right {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn observation_work(observed: &Observed) -> u64 {
    let payload = match observed {
        Observed::Captures { payload, .. }
        | Observed::Sent { payload, .. }
        | Observed::Received { payload, .. } => payload.len(),
        Observed::ActingInstance { .. } => 0,
    };
    observation_work_bytes(std::mem::size_of_val(observed).saturating_add(payload))
}

fn observation_work_bytes(bytes: usize) -> u64 {
    u64::try_from(bytes).unwrap_or(u64::MAX)
}

fn charge_observation_work(
    observations: &[Observed],
    owner: &mut OutputAdmission,
) -> Result<(), ArenaError> {
    let work = observations.iter().fold(0u64, |total, observed| {
        total.saturating_add(observation_work(observed))
    });
    owner.admit_work(work)?;
    Ok(())
}

/// What a state's findings decide about a play.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FindingValue {
    /// A violated invariant loses the play.
    Lose,
    /// An undecided evaluation, or a weak-access shape (which `fsl-eval`
    /// reports with no successor, so the terminal class would otherwise blame
    /// `finish`), leaves it open.
    Undecided,
}

/// The findings' value; the FR-220 deferred and shared records classify
/// accesses without violating an obligation.
#[must_use]
pub fn finding_value(findings: &[ModelFinding]) -> Option<FindingValue> {
    let mut value = None;
    for finding in findings {
        match finding {
            ModelFinding::InvariantViolated { .. } => return Some(FindingValue::Lose),
            ModelFinding::InvariantUndetermined { .. }
            | ModelFinding::ProtocolExpressionUndetermined { .. }
            | ModelFinding::ContractUndetermined { .. }
            | ModelFinding::WeakAccessShape(_) => {
                value.get_or_insert(FindingValue::Undecided);
            }
            ModelFinding::WeakAccessDeferred { .. } | ModelFinding::WeakAccessShared { .. } => {}
        }
    }
    value
}

/// The arena: the one `fsl-eval` protocol system and the names its steps
/// resolve to.
pub struct Arena<'s, 'a> {
    /// The protocol system.
    pub system: &'s ProtocolSystem<'a, Sc>,
    /// The names.
    pub names: ArenaNames,
}

impl Arena<'_, '_> {
    /// The role that takes `transition`, with its action and observation;
    /// `None` for an environment step (PA-16).
    ///
    /// # Errors
    ///
    /// [`ArenaError`] when the step names no node or its record does not
    /// encode.
    pub fn classify(
        &self,
        transition: &ProtocolTransition,
        owner: &mut OutputAdmission,
    ) -> Result<Option<RoleStep>, ArenaError> {
        let unnamed = |what: &str| ArenaError::UnnamedNode(what.to_owned());
        let path = transition.node().unwrap_or_default();
        let (role, receive_from) = match transition.kind() {
            StepKind::Send => {
                let channel = transition
                    .send_record()
                    .map(|record| record.channel())
                    .ok_or_else(|| unnamed(path))?;
                (self.names.channel(channel)?.0, None)
            }
            StepKind::Receive => {
                let (channel, _, _) = transition.received().ok_or_else(|| unnamed(path))?;
                let (sender, receiver) = self.names.channel(channel)?;
                (receiver, Some(sender))
            }
            _ => return Ok(None),
        };
        let node = self.names.node(path)?.clone();
        let payload = self
            .system
            .binder_record_bytes(transition)?
            .unwrap_or_default();
        owner.admit_output_bytes(payload.len())?;
        let mut observed = Vec::new();
        if let Some(actor) = transition.actor() {
            observed.push(Observed::ActingInstance {
                object: actor.object.clone(),
            });
        }
        let (action, event) = match receive_from {
            Some(sender) => (
                StrategyAction::Receive {
                    peer: self.names.roles[sender].clone(),
                },
                Observed::Received { node, payload },
            ),
            None => (
                StrategyAction::Send { node: node.clone() },
                Observed::Sent { node, payload },
            ),
        };
        observed.push(event);
        Ok(Some(RoleStep {
            role,
            action,
            observed,
        }))
    }

    /// `seen` with the captures of every instance live at `state` that it
    /// has not bound yet. An instance's captures are bound once, when the
    /// play first reaches it live, and never re-read: they are frozen while
    /// it lives and gone once it finishes.
    ///
    /// # Errors
    ///
    /// [`ArenaError::Stopped`] when a capture does not evaluate.
    pub fn bind(
        &self,
        state: &ProtocolState<Sc>,
        mut seen: Seen,
        owner: &mut OutputAdmission,
    ) -> Result<Seen, ArenaError> {
        for (instance, payload) in self.system.capture_bytes(state)? {
            owner.admit_output_bytes(payload.len())?;
            seen.captures.entry(instance).or_insert(payload);
        }
        Ok(seen)
    }
}
