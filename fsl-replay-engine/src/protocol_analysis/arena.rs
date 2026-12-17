// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-16, PA-19: how a realizability play reads the one `fsl-eval`
//! protocol transition system: which role takes a step, with what action and
//! observation, and what a state's findings decide. The engine's search, its
//! strategy replay walk and the counterexample replay arm (PA-20) all read
//! the arena through these functions, so each computes observation classes
//! with the one `observations` function.

use fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNamesExt as _;
use std::collections::BTreeMap;

use filament_contract_model::CheckedNodeId;
use fsl_eval::simulation::model::ModelFinding;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepKind,
};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_package::protocol_view::ViewRefusal;
use ix_trace_rs::implements;

/// Public vocabulary types.
pub mod vocabulary {
    pub use fsl_replay_base::protocol_analysis::arena::vocabulary::{
        ArenaNames, FindingValue, RoleStep,
    };
}
use vocabulary::{ArenaNames, FindingValue, RoleStep};

use super::{ObservationClass, Observed, ProtocolPremises, StrategyAction};

/// Why the arena could not be read.
#[derive(Debug, thiserror::Error)]
pub enum ArenaError {
    /// A retained observation's native value could not be copied under its request owner.
    #[error("protocol observation value copy refused: {0:?}")]
    ValueCopy(filament_exact::ValueFundingError<OutputAdmissionFailure>),
    /// The request owner refused funded comparison of the retained witness.
    #[error(transparent)]
    WitnessComparison(Box<fsl_replay_certificate_check::execute::refusal::ReplayRefusal>),
    /// The request owner refused or could not type-check the protocol witness wire comparison.
    #[error(transparent)]
    WitnessCodec(#[from] fsl_replay_base::result::CauseCodecError),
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

impl From<fsl_replay_certificate_check::execute::refusal::ReplayRefusal> for ArenaError {
    fn from(refusal: fsl_replay_certificate_check::execute::refusal::ReplayRefusal) -> Self {
        Self::WitnessComparison(Box::new(refusal))
    }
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

/// The names of one protocol clause, from its controls and channels
/// by declared name, its roles, `finish` member and clause node, and
/// the premises that give each channel its ends.
#[implements("FR-571-AC-4", "FR-578-AC-7")]
pub(crate) fn arena_names_from_parts(
    named_controls: Vec<(String, CheckedNodeId)>,
    named_channels: Vec<(String, CheckedNodeId)>,
    mut roles: Vec<CheckedNodeId>,
    finish: CheckedNodeId,
    clause: CheckedNodeId,
    premises: &ProtocolPremises,
) -> ArenaNames {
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
        if let (Some(sender), Some(receiver)) = (index(&channel.sender), index(&channel.receiver)) {
            ends.insert(channel.channel.clone(), (sender, receiver));
        }
    }
    ArenaNames::from_members(
        by_name(named_controls),
        by_name(named_channels),
        ends,
        roles,
        finish,
        clause,
    )
}

/// The control `fsl-eval` names by the path `path`: `fsl-eval` exposes
/// a step's control only as this string.
#[ix_trace_rs::string_edge]
#[implements("FR-571-AC-4")]
pub(crate) fn node<'a>(names: &'a ArenaNames, path: &str) -> Result<&'a CheckedNodeId, ArenaError> {
    let name = path.rsplit('/').next().unwrap_or(path);
    names
        .control_members()
        .get(name)
        .and_then(Option::as_ref)
        .ok_or_else(|| ArenaError::UnnamedNode(path.to_owned()))
}

/// The channel `fsl-eval` names `qualified`: `fsl-eval` exposes a
/// step's channel only as this string.
#[ix_trace_rs::string_edge]
#[implements("FR-571-AC-4")]
pub(crate) fn channel_node<'a>(
    names: &'a ArenaNames,
    qualified: &str,
) -> Result<&'a CheckedNodeId, ArenaError> {
    let name = qualified.rsplit("::").next().unwrap_or(qualified);
    names
        .channel_members()
        .get(name)
        .and_then(Option::as_ref)
        .ok_or_else(|| ArenaError::UnnamedNode(qualified.to_owned()))
}

/// The (sender, receiver) roles of the channel `fsl-eval` names
/// `qualified`.
#[implements("FR-571-AC-4")]
fn channel(names: &ArenaNames, qualified: &str) -> Result<(usize, usize), ArenaError> {
    names
        .end_members()
        .get(channel_node(names, qualified)?)
        .copied()
        .ok_or_else(|| ArenaError::UnnamedNode(qualified.to_owned()))
}

/// What a play has shown its roles: each started instance's captures, as
/// bound when the play first reached the instance live, by ordinal, and
/// each role's own sends and receives with their records, in step order.
pub struct Seen {
    captures: Vec<(u64, Vec<u8>)>,
    steps: Vec<ObservationClass>,
}

impl Seen {
    /// Nothing shown to any of `roles` roles.
    #[must_use]
    #[implements("FR-571-AC-4")]
    pub fn new(roles: usize) -> Self {
        Self {
            captures: Vec::new(),
            steps: vec![Vec::new(); roles],
        }
    }

    /// Arena::bind already admitted the moved payload. Vector growth moves old
    /// initialized rows, so only the new metadata row needs admission.
    #[implements("FR-571-AC-4")]
    fn bind_capture(
        &mut self,
        instance: u64,
        payload: Vec<u8>,
        owner: &mut OutputAdmission,
    ) -> Result<(), ArenaError> {
        if let Err(index) = self
            .captures
            .binary_search_by_key(&instance, |(held, _)| *held)
        {
            let count = self
                .captures
                .len()
                .checked_add(1)
                .ok_or_else(|| observation_capacity(usize::MAX))?;
            let bytes = count
                .checked_mul(std::mem::size_of::<(u64, Vec<u8>)>())
                .ok_or_else(|| observation_capacity(usize::MAX))?;
            std::alloc::Layout::array::<(u64, Vec<u8>)>(count)
                .map_err(|_| observation_capacity(bytes))?;
            owner.admit_output_materialization(std::mem::size_of::<(u64, Vec<u8>)>())?;
            self.captures.try_reserve_exact(1).map_err(|_| {
                ArenaError::ValueCopy(filament_exact::ValueFundingError::Allocation {
                    requested: bytes,
                })
            })?;
            self.captures.insert(index, (instance, payload));
        }
        Ok(())
    }

    /// This play extended by `step`, when a role takes it.
    /// Every retained prefix buffer is admitted before it is copied. A refusal
    /// leaves this original history unchanged and keeps the owner's admitted work.
    ///
    /// # Errors
    /// Returns the original request admission or native value-copy failure.
    ///
    /// # Panics
    /// `step` must name an existing role, as every step classified by the arena does.
    #[implements("FR-571-AC-4")]
    pub fn extended(
        &self,
        step: Option<&RoleStep>,
        owner: &mut OutputAdmission,
    ) -> Result<Self, ArenaError> {
        if let Some(step) = step {
            charge_observation_work(&step.observed, owner)?;
        }
        let mut captures = observation_storage(self.captures.len(), owner)?;
        for (instance, payload) in &self.captures {
            owner.admit_work(observation_work_bytes(payload.len()).saturating_add(1))?;
            captures.push((*instance, copy_observation_payload(payload, owner)?));
        }
        let mut steps = observation_storage(self.steps.len(), owner)?;
        for (role, prefix) in self.steps.iter().enumerate() {
            charge_observation_work(prefix, owner)?;
            let appended = step.filter(|step| step.role == role);
            let count = prefix
                .len()
                .checked_add(appended.map_or(0, |step| step.observed.len()))
                .ok_or_else(|| observation_capacity(usize::MAX))?;
            let mut copied = observation_storage(count, owner)?;
            for observation in prefix
                .iter()
                .chain(appended.into_iter().flat_map(|step| step.observed.iter()))
            {
                copied.push(copy_observation(observation, owner)?);
            }
            steps.push(copied);
        }
        if let Some(step) = step {
            assert!(
                step.role < steps.len(),
                "an arena-classified step names an existing role"
            );
        }
        Ok(Self { captures, steps })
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
    ///
    /// # Errors
    /// Preserves the originating owner's work/storage denial or the native
    /// identity-copy failure before the corresponding copied storage is used.
    #[implements("FR-571-AC-4")]
    pub fn observations(
        &self,
        owner: &mut OutputAdmission,
    ) -> Result<Vec<ObservationClass>, ArenaError> {
        for observations in &self.steps {
            let capture_work = self.captures.iter().fold(0u64, |total, (_, payload)| {
                total.saturating_add(observation_work_bytes(payload.len()))
            });
            owner.admit_work(capture_work)?;
            charge_observation_work(observations, owner)?;
        }
        let mut observations = observation_storage(self.steps.len(), owner)?;
        for own in &self.steps {
            let count = self
                .captures
                .len()
                .checked_add(own.len())
                .ok_or_else(|| observation_capacity(usize::MAX))?;
            let mut class = observation_storage(count, owner)?;
            for (instance, payload) in &self.captures {
                class.push(Observed::Captures {
                    instance: *instance,
                    payload: copy_observation_payload(payload, owner)?,
                });
            }
            for observed in own {
                class.push(copy_observation(observed, owner)?);
            }
            observations.push(class);
        }
        Ok(observations)
    }

    /// Whether this role's observation class matches another under the
    /// request's funded work and native-storage budget, without copying either class.
    #[implements("FR-571-AC-4")]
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
        for (position, (left, right)) in left_steps.iter().zip(right_steps).enumerate() {
            let work = observation_work(left).saturating_add(observation_work(right));
            owner.admit_work(work)?;
            let equal = match (left, right) {
                (
                    Observed::ActingInstance { object: left },
                    Observed::ActingInstance { object: right },
                ) => left
                    .compare_with_funding(right, &mut |request| owner.admit_value_funding(request))
                    .map_err(fsl_replay_base::result::CauseCodecError::IdentityComparison)?
                    .is_eq(),
                (
                    Observed::Captures {
                        instance: left,
                        payload: left_payload,
                    },
                    Observed::Captures {
                        instance: right,
                        payload: right_payload,
                    },
                ) => left == right && left_payload == right_payload,
                (
                    Observed::Sent {
                        node: left,
                        payload: left_payload,
                    },
                    Observed::Sent {
                        node: right,
                        payload: right_payload,
                    },
                )
                | (
                    Observed::Received {
                        node: left,
                        payload: left_payload,
                    },
                    Observed::Received {
                        node: right,
                        payload: right_payload,
                    },
                ) => {
                    observation_nodes_equal(left, right, position, owner)?
                        && left_payload == right_payload
                }
                _ => false,
            };
            if !equal {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[implements("FR-571-AC-4")]
fn observation_nodes_equal(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    position: usize,
    owner: &mut OutputAdmission,
) -> Result<bool, fsl_replay_base::result::CauseCodecError> {
    use filament_contract_model::CheckedNodeComparisonError;
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::PreparationSelection(position),
        form: "protocol_observation_node",
    };
    filament_contract_model::compare_checked_node_ids(
        left,
        right,
        &mut fsl_replay_base::result::identity_admission::IdentityAdmission::new(owner),
        locus,
    )
    .map(|order| order.is_eq())
    .map_err(|error| match error {
        CheckedNodeComparisonError::Budget(error) => error,
        CheckedNodeComparisonError::Allocation { requested, source } => {
            fsl_replay_base::result::CauseCodecError::NodeComparisonAllocation(
                CheckedNodeComparisonError::Allocation { requested, source },
            )
        }
    })
}

fn observation_capacity(requested: usize) -> ArenaError {
    ArenaError::ValueCopy(filament_exact::ValueFundingError::Capacity { requested })
}

fn observation_storage<T>(count: usize, owner: &mut OutputAdmission) -> Result<Vec<T>, ArenaError> {
    observation_storage_funded(count, owner).map_err(|error| match error {
        filament_exact::ValueFundingError::Policy(failure) => ArenaError::Admission(failure),
        original => ArenaError::ValueCopy(original),
    })
}

#[implements("FSpec-FR-331-AC-87")]
fn observation_storage_funded<T>(
    count: usize,
    owner: &mut OutputAdmission,
) -> Result<Vec<T>, filament_exact::ValueFundingError<OutputAdmissionFailure>> {
    use filament_exact::ValueFundingError;
    owner.admit_work(1).map_err(ValueFundingError::Policy)?;
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(ValueFundingError::Capacity {
            requested: usize::MAX,
        })?;
    std::alloc::Layout::array::<T>(count)
        .map_err(|_| ValueFundingError::Capacity { requested: bytes })?;
    owner
        .admit_output_materialization(bytes)
        .map_err(ValueFundingError::Policy)?;
    let mut storage = Vec::new();
    storage
        .try_reserve_exact(count)
        .map_err(|_| ValueFundingError::Allocation { requested: bytes })?;
    Ok(storage)
}

fn copy_observation_payload(
    payload: &[u8],
    owner: &mut OutputAdmission,
) -> Result<Vec<u8>, ArenaError> {
    let mut copied = observation_storage(payload.len(), owner)?;
    copied.extend_from_slice(payload);
    Ok(copied)
}

fn copy_observation_node(
    node: &CheckedNodeId,
    owner: &mut OutputAdmission,
) -> Result<CheckedNodeId, ArenaError> {
    copy_observation_node_funded(node, owner).map_err(|error| match error {
        filament_exact::ValueFundingError::Policy(failure) => ArenaError::Admission(failure),
        original => ArenaError::ValueCopy(original),
    })
}

#[implements("FSpec-FR-331-AC-87")]
/// Copy one observed node while charging the original output owner.
pub fn copy_observation_node_funded(
    node: &CheckedNodeId,
    owner: &mut OutputAdmission,
) -> Result<CheckedNodeId, filament_exact::ValueFundingError<OutputAdmissionFailure>> {
    let mut path = observation_storage_funded(node.path.len(), owner)?;
    for segment in &node.path {
        owner
            .admit_work(1)
            .map_err(filament_exact::ValueFundingError::Policy)?;
        path.push(segment.clone());
    }
    Ok(CheckedNodeId {
        package: node.package.clone(),
        path,
        ordinal: node.ordinal,
    })
}

fn copy_observation(
    observation: &Observed,
    owner: &mut OutputAdmission,
) -> Result<Observed, ArenaError> {
    match observation {
        Observed::ActingInstance { object } => object
            .try_clone_with_funding(&mut |request| owner.admit_value_funding(request))
            .map(|object| Observed::ActingInstance { object })
            .map_err(ArenaError::ValueCopy),
        Observed::Captures { instance, payload } => Ok(Observed::Captures {
            instance: *instance,
            payload: copy_observation_payload(payload, owner)?,
        }),
        Observed::Sent { node, payload } => Ok(Observed::Sent {
            node: copy_observation_node(node, owner)?,
            payload: copy_observation_payload(payload, owner)?,
        }),
        Observed::Received { node, payload } => Ok(Observed::Received {
            node: copy_observation_node(node, owner)?,
            payload: copy_observation_payload(payload, owner)?,
        }),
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
    #[implements("FR-571-AC-4")]
    pub fn classify(
        &self,
        transition: &ProtocolTransition,
        owner: &mut OutputAdmission,
    ) -> Result<Option<RoleStep>, ArenaError> {
        let unnamed = |what: &str| ArenaError::UnnamedNode(what.to_owned());
        let path = transition.node().unwrap_or_default();
        let (role, receive_from) = match transition.kind() {
            StepKind::Send => {
                let channel_name = transition
                    .send_record()
                    .map(|record| record.channel())
                    .ok_or_else(|| unnamed(path))?;
                (channel(&self.names, channel_name)?.0, None)
            }
            StepKind::Receive => {
                let (channel_name, _, _) = transition.received().ok_or_else(|| unnamed(path))?;
                let (sender, receiver) = channel(&self.names, channel_name)?;
                (receiver, Some(sender))
            }
            _ => return Ok(None),
        };
        let node = node(&self.names, path)?.clone();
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
                    peer: self.names.roles()[sender].clone(),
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
    /// Retains an original owner admission or native row-storage failure.
    #[implements("FR-571-AC-4")]
    pub fn bind(
        &self,
        state: &ProtocolState<Sc>,
        mut seen: Seen,
        owner: &mut OutputAdmission,
    ) -> Result<Seen, ArenaError> {
        for (instance, payload) in self.system.capture_bytes(state)? {
            owner.admit_output_bytes(payload.len())?;
            seen.bind_capture(instance, payload, owner)?;
        }
        Ok(seen)
    }
}

#[cfg(test)]
mod retained_prefix_tests {
    use super::*;
    use filament_contract_model::CheckedNodePathSegment;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    fn node(name: &str) -> CheckedNodeId {
        CheckedNodeId {
            package: "arena-fixture".into(),
            path: vec![CheckedNodePathSegment::Name(name.into())],
            ordinal: 7,
        }
    }

    fn history() -> Seen {
        let mut seen = Seen::new(2);
        seen.captures = vec![(2, vec![2]), (9, vec![9, 8])];
        seen.steps[0].push(Observed::Sent {
            node: node("sent"),
            payload: vec![3, 4, 5],
        });
        seen.steps[1].push(Observed::Received {
            node: node("received"),
            payload: vec![6, 7],
        });
        seen
    }

    /// Comparison component control; independent large identities cannot use fixed-size equality.
    #[test]
    #[trace("FR-571-AC-4")]
    fn actor_comparison_funds_large_equal_identities_and_cumulative_denial() {
        let actor = || {
            filament_exact::ObjectReference::new(
                fsl_replay_base::test_support::fixture_universe(1),
                fsl_replay_base::test_support::fixture_effective(2),
                filament_exact::ObjectId::new("a".repeat(8192)).expect("the original actor id"),
            )
        };
        let left_actor = actor();
        let right_actor = actor();
        assert_ne!(
            left_actor.object().as_str().as_ptr(),
            right_actor.object().as_str().as_ptr()
        );
        let mut oracle = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 1_048_576,
        });
        assert!(left_actor
            .compare_with_funding(&right_actor, &mut |event| oracle.admit_value_funding(event))
            .expect("the explicit finite observation oracle admits the native leaf")
            .is_eq());
        let base = 2 * u64::try_from(std::mem::size_of::<Observed>()).unwrap();
        let exact = base + oracle.work_units();
        assert!(exact > base + 8192);
        let mut left = Seen::new(1);
        left.steps[0].push(Observed::ActingInstance { object: left_actor });
        let mut right = Seen::new(1);
        right.steps[0].push(Observed::ActingInstance {
            object: right_actor,
        });
        for limit in [0, base, exact - 1, exact] {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: limit,
                output_bytes: 1_048_576,
            });
            let result = left.same_observations(&right, 0, &mut owner);
            if limit == exact {
                assert!(matches!(result, Ok(true)));
                assert_eq!(owner.work_units(), exact);
                assert_eq!(owner.output_bytes(), oracle.output_bytes());
            } else {
                let failure = match &result {
                    Err(ArenaError::Admission(failure)) => failure,
                    Err(ArenaError::WitnessCodec(
                        fsl_replay_base::result::CauseCodecError::IdentityComparison(
                            filament_exact::ValueFundingError::Policy(failure),
                        ),
                    )) => failure,
                    _ => panic!("comparison must preserve its actual structural or native denial"),
                };
                let OutputAdmissionFailure::Work {
                    limit: actual,
                    consumed,
                    requested,
                } = failure
                else {
                    panic!("only work is restricted in this observation request");
                };
                assert_eq!(*actual, limit);
                assert_eq!(*consumed, owner.work_units());
                assert!(*consumed + *requested > limit);
                if limit == base {
                    assert_eq!(*consumed, base);
                }
            }
        }
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 2 * exact - 1,
            output_bytes: 1_048_576,
        });
        assert!(left.same_observations(&right, 0, &mut owner).unwrap());
        assert_eq!(owner.work_units(), exact);
        let Err(ArenaError::WitnessCodec(
            fsl_replay_base::result::CauseCodecError::IdentityComparison(
                filament_exact::ValueFundingError::Policy(OutputAdmissionFailure::Work {
                    limit,
                    consumed,
                    requested,
                }),
            ),
        )) = left.same_observations(&right, 0, &mut owner)
        else {
            panic!("the second comparison retains the kernel's cumulative owner denial");
        };
        assert_eq!(limit, 2 * exact - 1);
        assert_eq!(consumed, owner.work_units());
        assert!(consumed >= exact && consumed + requested > limit);
        assert!(
            matches!(&left.steps[0][0], Observed::ActingInstance { object } if object.object().as_str() == "a".repeat(8192))
        );
        assert!(
            matches!(&right.steps[0][0], Observed::ActingInstance { object } if object.object().as_str() == "a".repeat(8192))
        );
    }

    /// Native checked-node traversal owns both variable path work and continuation storage.
    #[test]
    #[trace("FR-571-AC-4")]
    fn node_comparison_funds_long_paths_at_exact_and_one_short() {
        let long_node = || {
            let mut id = node(&"n".repeat(4096));
            for _ in 0..64 {
                id.path
                    .push(CheckedNodePathSegment::Name("p".repeat(128).into()));
            }
            id.path
                .push(CheckedNodePathSegment::Node(Arc::new(node("nested"))));
            id
        };
        let mut left = Seen::new(1);
        left.steps[0].push(Observed::Sent {
            node: long_node(),
            payload: vec![1, 2, 3],
        });
        let mut right = Seen::new(1);
        right.steps[0].push(Observed::Sent {
            node: long_node(),
            payload: vec![1, 2, 3],
        });
        let (
            Observed::Sent {
                node: left_node, ..
            },
            Observed::Sent {
                node: right_node, ..
            },
        ) = (&left.steps[0][0], &right.steps[0][0])
        else {
            panic!("authentic sent fixtures");
        };
        assert_ne!(left_node.path.as_ptr(), right_node.path.as_ptr());
        let mut oracle = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 1_048_576,
        });
        assert!(observation_nodes_equal(left_node, right_node, 0, &mut oracle).unwrap());
        let base = 2 * u64::try_from(std::mem::size_of::<Observed>() + 3).unwrap();
        let exact = base + oracle.work_units();
        assert!(exact > base + 4096);
        for limit in [0, base, exact - 1, exact] {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: limit,
                output_bytes: 1_048_576,
            });
            let result = left.same_observations(&right, 0, &mut owner);
            if limit == exact {
                assert!(matches!(result, Ok(true)));
                assert_eq!(owner.work_units(), exact);
                assert_eq!(owner.output_bytes(), oracle.output_bytes());
            } else {
                let failure = match &result {
                    Err(ArenaError::Admission(failure)) => failure,
                    Err(ArenaError::WitnessCodec(
                        fsl_replay_base::result::CauseCodecError::OutputAdmission(failure),
                    )) => failure,
                    _ => panic!(
                        "comparison must retain the actual structural or checked-node denial"
                    ),
                };
                let OutputAdmissionFailure::Work {
                    limit: actual,
                    consumed,
                    requested,
                } = failure
                else {
                    panic!("only work is restricted");
                };
                assert_eq!(*actual, limit);
                assert_eq!(*consumed, owner.work_units());
                assert!(*consumed + *requested > limit);
            }
        }
        assert!(
            oracle.output_bytes() > 0,
            "the nested node needs an admitted continuation"
        );
        for byte_limit in [0, oracle.output_bytes() - 1] {
            let mut byte_owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 1_000_000,
                output_bytes: byte_limit,
            });
            let Err(ArenaError::WitnessCodec(
                fsl_replay_base::result::CauseCodecError::OutputAdmission(
                    OutputAdmissionFailure::OutputBytes {
                        limit,
                        consumed,
                        requested,
                    },
                ),
            )) = left.same_observations(&right, 0, &mut byte_owner)
            else {
                panic!("native continuation admission must retain its original byte denial");
            };
            assert_eq!(limit, byte_limit);
            assert_eq!(consumed, byte_owner.output_bytes());
            assert!(consumed + requested > limit);
        }
        let mut exact_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: exact,
            output_bytes: oracle.output_bytes(),
        });
        assert!(left.same_observations(&right, 0, &mut exact_owner).unwrap());
        assert_eq!(exact_owner.work_units(), exact);
        assert_eq!(exact_owner.output_bytes(), oracle.output_bytes());
        let mut cumulative = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 2 * exact,
            output_bytes: 2 * oracle.output_bytes() - 1,
        });
        assert!(left.same_observations(&right, 0, &mut cumulative).unwrap());
        assert_eq!(cumulative.output_bytes(), oracle.output_bytes());
        let Err(ArenaError::WitnessCodec(
            fsl_replay_base::result::CauseCodecError::OutputAdmission(
                OutputAdmissionFailure::OutputBytes {
                    limit,
                    consumed,
                    requested,
                },
            ),
        )) = left.same_observations(&right, 0, &mut cumulative)
        else {
            panic!("the second native comparison must retain its cumulative storage denial");
        };
        assert_eq!(limit, 2 * oracle.output_bytes() - 1);
        assert_eq!(consumed, cumulative.output_bytes());
        assert!(consumed >= oracle.output_bytes() && consumed + requested > limit);
        assert_eq!(left_node.path.len(), 66);
        assert_eq!(right_node.path.len(), 66);
    }

    /// Every native variant, payload and scalar still participates in its role's ordered class.
    #[test]
    #[trace("FR-571-AC-4")]
    fn observation_comparison_keeps_role_variant_capture_and_node_distinctions() {
        let left = history();
        let mut right = history();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 1_048_576,
        });
        assert!(left.same_observations(&right, 0, &mut owner).unwrap());
        assert!(left.same_observations(&right, 1, &mut owner).unwrap());
        assert!(!left.same_observations(&right, 2, &mut owner).unwrap());
        right.captures[0].0 = 1;
        assert!(!left.same_observations(&right, 0, &mut owner).unwrap());
        right.captures[0].0 = 2;
        right.captures[0].1[0] = 0;
        assert!(!left.same_observations(&right, 0, &mut owner).unwrap());
        right.captures[0].1[0] = 2;
        let Observed::Sent { node: id, .. } = &mut right.steps[0][0] else {
            panic!("sent fixture");
        };
        id.ordinal += 1;
        assert!(!left.same_observations(&right, 0, &mut owner).unwrap());
        let Observed::Sent { node: id, payload } = &mut right.steps[0][0] else {
            panic!("sent fixture");
        };
        id.ordinal -= 1;
        payload[0] = 0;
        assert!(!left.same_observations(&right, 0, &mut owner).unwrap());
        right.steps[0][0] = Observed::Received {
            node: node("sent"),
            payload: vec![3, 4, 5],
        };
        assert!(!left.same_observations(&right, 0, &mut owner).unwrap());
        assert!(left.same_observations(&right, 1, &mut owner).unwrap());
        right.steps[0][0] = Observed::Sent {
            node: node("different"),
            payload: vec![3, 4, 5],
        };
        assert!(!left.same_observations(&right, 0, &mut owner).unwrap());
        right.steps[0][0] = Observed::Sent {
            node: node("sent"),
            payload: vec![3, 4, 5],
        };
        right.steps[0].push(Observed::Sent {
            node: node("extra"),
            payload: vec![],
        });
        assert!(!left.same_observations(&right, 0, &mut owner).unwrap());
        let mut actor_left = Seen::new(1);
        actor_left.steps[0].push(Observed::ActingInstance {
            object: filament_exact::ObjectReference::new(
                fsl_replay_base::test_support::fixture_universe(1),
                fsl_replay_base::test_support::fixture_effective(2),
                filament_exact::ObjectId::new("actor").unwrap(),
            ),
        });
        for (universe, effective, object) in [(3, 2, "actor"), (1, 4, "actor"), (1, 2, "other")] {
            let mut actor_right = Seen::new(1);
            actor_right.steps[0].push(Observed::ActingInstance {
                object: filament_exact::ObjectReference::new(
                    fsl_replay_base::test_support::fixture_universe(universe),
                    fsl_replay_base::test_support::fixture_effective(effective),
                    filament_exact::ObjectId::new(object).unwrap(),
                ),
            });
            assert!(!actor_left
                .same_observations(&actor_right, 0, &mut owner)
                .unwrap());
        }
    }

    /// Observation-preservation component control; this does not run the strategy game.
    #[test]
    #[trace("FR-571-AC-4")]
    fn prefix_denial_precedes_all_retained_copy_allocations() {
        let seen = history();
        let step = RoleStep {
            role: 1,
            action: StrategyAction::End,
            observed: vec![Observed::Captures {
                instance: 11,
                payload: vec![1, 2, 3],
            }],
        };
        let capture_pointer = seen.captures[0].1.as_ptr();
        let prefix_pointer = seen.steps[0].as_ptr();
        let _ = allocation_counter::measure(|| {});
        for appended in [None, Some(&step)] {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 100_000,
                output_bytes: 0,
            });
            let mut result = None;
            let measured = allocation_counter::measure(|| {
                result = Some(seen.extended(appended, &mut owner));
            });
            assert_eq!(
                measured.count_total, 0,
                "denial must precede every native prefix copy"
            );
            let Some(Err(ArenaError::Admission(OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested,
            }))) = result
            else {
                panic!(
                    "the original output owner must deny the first public capture-slot reservation"
                );
            };
            assert_eq!(
                requested,
                u64::try_from(2 * std::mem::size_of::<(u64, Vec<u8>)>()).unwrap()
            );
            assert_eq!(owner.output_bytes(), 0);
            let appended_work = if appended.is_some() {
                u64::try_from(std::mem::size_of::<Observed>() + 3).unwrap()
            } else {
                0
            };
            assert_eq!(owner.work_units(), appended_work + 1);
            assert_eq!(seen.captures, [(2, vec![2]), (9, vec![9, 8])]);
            assert_eq!(seen.captures[0].1.as_ptr(), capture_pointer);
            assert_eq!(seen.steps[0].as_ptr(), prefix_pointer);
            assert_eq!(seen.steps.iter().map(Vec::len).collect::<Vec<_>>(), [1, 1]);
        }
    }

    /// Checks exact storage and both roles' original ordered observation prefixes.
    #[test]
    #[trace("FR-571-AC-4")]
    fn prefix_exact_storage_preserves_capture_order_and_shared_node_sources() {
        let mut seen = history();
        let structural = Arc::new(node("structural"));
        let Observed::Sent { node: original, .. } = &mut seen.steps[0][0] else {
            panic!("the fixture starts with a sent observation");
        };
        original.path.push(CheckedNodePathSegment::Node(structural));
        let step = RoleStep {
            role: 1,
            action: StrategyAction::End,
            observed: vec![Observed::Sent {
                node: node("next"),
                payload: vec![8, 9],
            }],
        };
        let exact = 2 * std::mem::size_of::<(u64, Vec<u8>)>()
            + 3
            + 2 * std::mem::size_of::<ObservationClass>()
            + 3 * std::mem::size_of::<Observed>()
            + 4 * std::mem::size_of::<CheckedNodePathSegment>()
            + 7;
        let exact = u64::try_from(exact).unwrap();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: exact,
        });
        let next = seen
            .extended(Some(&step), &mut owner)
            .expect("the complete public prefix footprint fits exactly");
        assert_eq!(owner.output_bytes(), exact);
        assert_eq!(next.captures, [(2, vec![2]), (9, vec![9, 8])]);
        assert_eq!(next.steps.iter().map(Vec::len).collect::<Vec<_>>(), [1, 2]);
        let (
            Observed::Sent {
                node: original_node,
                payload: original_payload,
            },
            Observed::Sent {
                node: copied_node,
                payload: copied_payload,
            },
        ) = (&seen.steps[0][0], &next.steps[0][0])
        else {
            panic!("the other role retains its original sent observation");
        };
        assert_eq!(copied_payload, &[3, 4, 5]);
        assert_ne!(copied_payload.as_ptr(), original_payload.as_ptr());
        assert!(Arc::ptr_eq(&copied_node.package, &original_node.package));
        assert_eq!(copied_node.ordinal, original_node.ordinal);
        let (
            [CheckedNodePathSegment::Name(original_name), CheckedNodePathSegment::Node(original_child)],
            [CheckedNodePathSegment::Name(copied_name), CheckedNodePathSegment::Node(copied_child)],
        ) = (original_node.path.as_slice(), copied_node.path.as_slice())
        else {
            panic!("the exact original node path is retained");
        };
        assert!(Arc::ptr_eq(copied_name, original_name));
        assert!(Arc::ptr_eq(copied_child, original_child));
        assert_ne!(copied_node.path.as_ptr(), original_node.path.as_ptr());
        assert!(
            matches!(&next.steps[1][0], Observed::Received { node, payload } if node.package.as_ref() == "arena-fixture" && node.ordinal == 7 && matches!(node.path.as_slice(), [CheckedNodePathSegment::Name(name)] if name.as_ref() == "received") && payload == &[6, 7])
        );
        assert!(
            matches!(&next.steps[1][1], Observed::Sent { node, payload } if node.package.as_ref() == "arena-fixture" && node.ordinal == 7 && matches!(node.path.as_slice(), [CheckedNodePathSegment::Name(name)] if name.as_ref() == "next") && payload == &[8, 9])
        );
        let Err(ArenaError::Admission(OutputAdmissionFailure::OutputBytes {
            limit,
            consumed,
            requested,
        })) = next.observations(&mut owner)
        else {
            panic!("class materialization must reuse the prefix's exhausted output allowance");
        };
        assert_eq!(limit, exact);
        assert_eq!(consumed, exact);
        assert_eq!(
            requested,
            u64::try_from(2 * std::mem::size_of::<ObservationClass>()).unwrap()
        );
        assert_eq!(owner.output_bytes(), exact);
        let mut denied = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: exact - 1,
        });
        let Err(ArenaError::Admission(OutputAdmissionFailure::OutputBytes {
            limit,
            consumed,
            requested,
        })) = seen.extended(Some(&step), &mut denied)
        else {
            panic!("one byte below the exact prefix must refuse without changing its source");
        };
        assert_eq!(limit, exact - 1);
        assert_eq!(consumed, denied.output_bytes());
        assert!(consumed + requested > limit);
        assert_eq!(seen.captures, [(2, vec![2]), (9, vec![9, 8])]);
        assert_eq!(seen.steps.iter().map(Vec::len).collect::<Vec<_>>(), [1, 1]);
    }

    /// A denied descendant keeps its already admitted ancestor and request counters.
    #[test]
    #[trace("FR-571-AC-4")]
    fn successive_prefixes_reuse_the_original_cumulative_owner() {
        let step = RoleStep {
            role: 0,
            action: StrategyAction::End,
            observed: vec![Observed::Captures {
                instance: 4,
                payload: vec![42],
            }],
        };
        let bytes = u64::try_from(
            std::mem::size_of::<ObservationClass>() + std::mem::size_of::<Observed>() + 1,
        )
        .unwrap();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 2 * bytes - 1,
        });
        let first = Seen::new(1)
            .extended(Some(&step), &mut owner)
            .expect("the first prefix fits");
        assert_eq!(owner.output_bytes(), bytes);
        let work_before = owner.work_units();
        let Err(ArenaError::Admission(OutputAdmissionFailure::OutputBytes {
            limit,
            consumed,
            requested: 1,
        })) = first.extended(None, &mut owner)
        else {
            panic!("the second prefix must use the first prefix's remaining allowance");
        };
        assert_eq!(limit, 2 * bytes - 1);
        assert_eq!(consumed, 2 * bytes - 1);
        assert_eq!(owner.output_bytes(), consumed);
        assert!(owner.work_units() > work_before);
        assert!(
            matches!(first.steps[0].as_slice(), [Observed::Captures { instance: 4, payload }] if payload == &[42])
        );
    }

    /// The original kernel identity copier owns the actor leaf's policy refusal.
    #[test]
    #[trace("FR-571-AC-4")]
    fn actor_prefix_preserves_the_original_kernel_copy_denial() {
        let object = filament_exact::ObjectReference::new(
            fsl_replay_base::test_support::fixture_universe(1),
            fsl_replay_base::test_support::fixture_effective(2),
            filament_exact::ObjectId::new("actor").expect("the original actor id"),
        );
        let mut seen = Seen::new(1);
        seen.steps[0].push(Observed::ActingInstance { object });
        let before_kernel = 3 + u64::try_from(std::mem::size_of::<Observed>()).unwrap();
        let mut denied = OutputAdmission::new(OutputAdmissionLimits {
            work_units: before_kernel,
            output_bytes: 1_048_576,
        });
        let Err(ArenaError::ValueCopy(filament_exact::ValueFundingError::Policy(
            OutputAdmissionFailure::Work {
                limit,
                consumed,
                requested: 1,
            },
        ))) = seen.extended(None, &mut denied)
        else {
            panic!("the kernel copy must retain the actual originating work denial");
        };
        assert_eq!(limit, before_kernel);
        assert_eq!(consumed, before_kernel);
        assert_eq!(denied.work_units(), before_kernel);
        assert_eq!(
            denied.output_bytes(),
            u64::try_from(
                std::mem::size_of::<ObservationClass>() + std::mem::size_of::<Observed>()
            )
            .unwrap()
        );
        let mut admitted = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 1_048_576,
        });
        let copied = seen
            .extended(None, &mut admitted)
            .expect("the finite original request admits the actor copy");
        let (
            Observed::ActingInstance { object: original },
            Observed::ActingInstance { object: copied },
        ) = (&seen.steps[0][0], &copied.steps[0][0])
        else {
            panic!("the complete typed actor reference survives the prefix copy");
        };
        assert_eq!(original.object().as_str(), "actor");
        assert_eq!(
            copied
                .compare_with_funding(original, &mut |request| admitted
                    .admit_value_funding(request))
                .expect("the same request funds the exact identity comparison"),
            std::cmp::Ordering::Equal
        );
    }

    /// The copied class, including every capture prefix, belongs to this owner.
    #[test]
    #[trace("FR-571-AC-4")]
    fn observation_denial_precedes_copied_class_allocation() {
        let seen = history();
        let original = seen.captures[0].1.as_ptr();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 0,
        });
        let _ = allocation_counter::measure(|| {});
        let mut result = None;
        let measured = allocation_counter::measure(|| {
            result = Some(seen.observations(&mut owner));
        });
        assert_eq!(measured.count_total, 0);
        let Some(Err(ArenaError::Admission(OutputAdmissionFailure::OutputBytes {
            limit: 0,
            consumed: 0,
            requested,
        }))) = result
        else {
            panic!("the originating owner must deny the outer class buffer before copying");
        };
        assert_eq!(
            requested,
            u64::try_from(2 * std::mem::size_of::<ObservationClass>()).unwrap()
        );
        assert_eq!(owner.output_bytes(), 0);
        assert_eq!(
            owner.work_units(),
            u64::try_from(2 * std::mem::size_of::<Observed>() + 12).unwrap()
        );
        assert_eq!(seen.captures[0].1.as_ptr(), original);
        assert_eq!(seen.captures, [(2, vec![2]), (9, vec![9, 8])]);
    }

    /// Prefix and class copies share one explicit allowance, with no render reset.
    #[test]
    #[trace("FR-571-AC-4")]
    fn observation_classes_keep_order_at_exact_cumulative_storage() {
        let seen = history();
        let step = RoleStep {
            role: 1,
            action: StrategyAction::End,
            observed: vec![Observed::Sent {
                node: node("next"),
                payload: vec![8, 9],
            }],
        };
        let prefix_bytes = 2 * std::mem::size_of::<(u64, Vec<u8>)>()
            + 3
            + 2 * std::mem::size_of::<ObservationClass>()
            + 3 * std::mem::size_of::<Observed>()
            + 3 * std::mem::size_of::<CheckedNodePathSegment>()
            + 7;
        let class_bytes = 2 * std::mem::size_of::<ObservationClass>()
            + 7 * std::mem::size_of::<Observed>()
            + 3 * std::mem::size_of::<CheckedNodePathSegment>()
            + 13;
        let exact = u64::try_from(prefix_bytes + class_bytes).unwrap();
        for limit in [exact - 1, exact] {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 100_000,
                output_bytes: limit,
            });
            let next = seen
                .extended(Some(&step), &mut owner)
                .expect("this request admits the original prefix first");
            assert_eq!(owner.output_bytes(), u64::try_from(prefix_bytes).unwrap());
            let before_projection = owner.work_units();
            let source_pointer = next.captures[0].1.as_ptr();
            let observations = next.observations(&mut owner);
            assert!(owner.work_units() > before_projection);
            assert_eq!(next.captures[0].1.as_ptr(), source_pointer);
            assert_eq!(next.captures, [(2, vec![2]), (9, vec![9, 8])]);
            assert_eq!(next.steps.iter().map(Vec::len).collect::<Vec<_>>(), [1, 2]);
            if limit < exact {
                let Err(ArenaError::Admission(OutputAdmissionFailure::OutputBytes {
                    limit: configured,
                    consumed,
                    requested,
                })) = observations
                else {
                    panic!(
                        "one byte below the combined allowance must preserve the original refusal"
                    );
                };
                assert_eq!(configured, limit);
                assert_eq!(owner.output_bytes(), consumed);
                assert!(consumed + requested > limit);
                continue;
            }
            let observations =
                observations.expect("the complete prefix and class copies fit exactly");
            assert_eq!(owner.output_bytes(), exact);
            assert_eq!(
                observations.iter().map(Vec::len).collect::<Vec<_>>(),
                [3, 4]
            );
            for (role, own) in observations.iter().enumerate() {
                assert!(
                    matches!(own.as_slice(), [Observed::Captures { instance: 2, payload: first }, Observed::Captures { instance: 9, payload: second }, ..] if first == &[2] && second == &[9, 8])
                );
                for (original, copied) in next.steps[role].iter().zip(&own[2..]) {
                    let ((
                        Observed::Sent {
                            node: original_node,
                            payload: original_payload,
                        },
                        Observed::Sent {
                            node: copied_node,
                            payload: copied_payload,
                        },
                    )
                    | (
                        Observed::Received {
                            node: original_node,
                            payload: original_payload,
                        },
                        Observed::Received {
                            node: copied_node,
                            payload: copied_payload,
                        },
                    )) = (original, copied)
                    else {
                        panic!("each role retains the exact event variant and order after its captures");
                    };
                    assert_eq!(original_payload, copied_payload);
                    assert_ne!(original_payload.as_ptr(), copied_payload.as_ptr());
                    assert!(Arc::ptr_eq(&original_node.package, &copied_node.package));
                    assert_eq!(original_node.ordinal, copied_node.ordinal);
                    let (
                        [CheckedNodePathSegment::Name(original_name)],
                        [CheckedNodePathSegment::Name(copied_name)],
                    ) = (original_node.path.as_slice(), copied_node.path.as_slice())
                    else {
                        panic!("the complete original event path is retained");
                    };
                    assert!(Arc::ptr_eq(original_name, copied_name));
                }
            }
        }
    }

    /// Capture payload debits are supplied by bind; only a new metadata row is added here.
    #[test]
    #[trace("FR-571-AC-4")]
    fn capture_rows_admit_only_new_slots_and_keep_first_binding() {
        let row = u64::try_from(std::mem::size_of::<(u64, Vec<u8>)>()).unwrap();
        let exact = 2 * row + 6;
        let _ = allocation_counter::measure(|| {});
        for limit in [exact - 1, exact] {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 100_000,
                output_bytes: limit,
            });
            let mut seen = Seen::new(0);
            owner
                .admit_output_bytes(2)
                .expect("the actual original capture payload fits");
            seen.bind_capture(7, vec![1, 2], &mut owner)
                .expect("the first row fits");
            assert_eq!(owner.output_bytes(), row + 2);
            let original = seen.captures[0].1.as_ptr();
            owner
                .admit_output_bytes(1)
                .expect("bind still charges the duplicate payload once");
            seen.bind_capture(7, vec![99], &mut owner)
                .expect("an existing ordinal needs no additional row");
            assert_eq!(owner.output_bytes(), row + 3);
            assert_eq!(seen.captures, [(7, vec![1, 2])]);
            assert_eq!(seen.captures[0].1.as_ptr(), original);
            owner
                .admit_output_bytes(3)
                .expect("the new original payload fits before its row");
            let payload = vec![3, 4, 5];
            let mut result = None;
            let measured = allocation_counter::measure(|| {
                result = Some(seen.bind_capture(3, payload, &mut owner));
            });
            assert_eq!(
                owner.work_units(),
                0,
                "moving an owned row does not introduce a copy-work quota"
            );
            if limit < exact {
                assert_eq!(
                    measured.count_total, 0,
                    "row denial precedes vector growth and insertion"
                );
                let Some(Err(ArenaError::Admission(OutputAdmissionFailure::OutputBytes {
                    limit: configured,
                    consumed,
                    requested,
                }))) = result
                else {
                    panic!("the original owner must refuse the next metadata row");
                };
                assert_eq!(configured, limit);
                assert_eq!(consumed, row + 6);
                assert_eq!(requested, row);
                assert_eq!(owner.output_bytes(), consumed);
                assert_eq!(seen.captures, [(7, vec![1, 2])]);
                assert_eq!(seen.captures[0].1.as_ptr(), original);
            } else {
                assert!(matches!(result, Some(Ok(()))));
                assert_eq!(owner.output_bytes(), exact);
                assert_eq!(seen.captures, [(3, vec![3, 4, 5]), (7, vec![1, 2])]);
                assert_eq!(seen.captures[1].1.as_ptr(), original);
            }
        }
    }

    /// A class's actor copy retains the kernel's original refusal under the same owner.
    #[test]
    #[trace("FR-571-AC-4")]
    fn actor_observation_preserves_the_original_kernel_copy_denial() {
        let object = filament_exact::ObjectReference::new(
            fsl_replay_base::test_support::fixture_universe(1),
            fsl_replay_base::test_support::fixture_effective(2),
            filament_exact::ObjectId::new("actor").expect("the original actor id"),
        );
        let mut seen = Seen::new(1);
        seen.steps[0].push(Observed::ActingInstance { object });
        let before_kernel = 2 + u64::try_from(std::mem::size_of::<Observed>()).unwrap();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: before_kernel,
            output_bytes: 1_048_576,
        });
        let Err(ArenaError::ValueCopy(filament_exact::ValueFundingError::Policy(
            OutputAdmissionFailure::Work {
                limit,
                consumed,
                requested: 1,
            },
        ))) = seen.observations(&mut owner)
        else {
            panic!("class materialization must preserve the actual kernel policy denial");
        };
        assert_eq!(limit, before_kernel);
        assert_eq!(consumed, before_kernel);
        assert_eq!(owner.work_units(), before_kernel);
        assert_eq!(
            owner.output_bytes(),
            u64::try_from(
                std::mem::size_of::<ObservationClass>() + std::mem::size_of::<Observed>()
            )
            .unwrap()
        );
        assert!(
            matches!(&seen.steps[0][0], Observed::ActingInstance { object } if object.object().as_str() == "actor")
        );
    }
}
