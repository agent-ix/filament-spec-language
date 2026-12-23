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
use filament_exact::{Bounds, Stop, StorageLease};
use fsl_eval::simulation::model::ModelFinding;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepKind,
};
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::identity_text::WireLimits;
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
    /// A retained observation could not be materialized: its storage was
    /// not representable or not allocated.
    #[error("protocol observation value copy refused: {0:?}")]
    ValueCopy(filament_exact::Stop),
    /// The request owner refused funded comparison of the retained witness.
    #[error(transparent)]
    WitnessComparison(Box<fsl_replay_certificate_check::execute::refusal::ReplayRefusal>),
    /// The request owner refused or could not type-check the protocol witness wire comparison.
    #[error(transparent)]
    WitnessCodec(#[from] fsl_replay_base::result::CauseCodecError),
    /// The protocol refused while settling an initial state.
    #[error(transparent)]
    Protocol(fsl_eval::simulation::protocol::ProtocolRefusal),
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// An expansion stopped: an evaluation broke.
    #[error("the arena expansion stopped: {0:?}")]
    Stopped(ExpansionFailure),
    /// A step names a node the linked package does not hold.
    #[error("the step at `{0}` names no node of the linked package")]
    UnnamedNode(String),
}

impl From<fsl_replay_certificate_check::execute::refusal::ReplayRefusal> for ArenaError {
    fn from(refusal: fsl_replay_certificate_check::execute::refusal::ReplayRefusal) -> Self {
        Self::WitnessComparison(Box::new(refusal))
    }
}

impl From<ExpansionFailure> for ArenaError {
    fn from(stop: ExpansionFailure) -> Self {
        Self::Stopped(stop)
    }
}

impl From<Stop> for ArenaError {
    fn from(stop: Stop) -> Self {
        Self::ValueCopy(stop)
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
    storage: StorageLease,
}

impl Seen {
    /// Nothing shown to any of `roles` roles.
    #[implements("FR-571-AC-4")]
    pub fn new(roles: usize, wire: &WireLimits<'_>) -> Result<Self, ArenaError> {
        wire.bounds.poll()?;
        let mut storage = wire.storage.reserve(0)?;
        let mut steps = observation_storage(roles, &mut storage)?;
        steps.resize_with(roles, Vec::new);
        Ok(Self {
            captures: Vec::new(),
            steps,
            storage,
        })
    }

    /// Arena::bind already admitted the moved payload. Vector growth moves old
    /// initialized rows, so only the new metadata row needs admission.
    #[implements("FR-571-AC-4")]
    fn bind_capture(
        &mut self,
        instance: u64,
        payload: Vec<u8>,
        bounds: &Bounds,
    ) -> Result<(), ArenaError> {
        bounds.poll()?;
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
            let requested = std::mem::size_of::<(u64, Vec<u8>)>()
                .checked_add(payload.capacity())
                .ok_or_else(|| observation_capacity(usize::MAX))?;
            reserve_observation_storage(&mut self.storage, requested)?;
            self.captures
                .try_reserve_exact(1)
                .map_err(|_| observation_allocation(bytes))?;
            self.captures.insert(index, (instance, payload));
        }
        Ok(())
    }

    /// This play extended by `step`, when a role takes it.
    /// Every retained prefix buffer is admitted before it is copied.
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
        wire: &WireLimits<'_>,
    ) -> Result<Self, ArenaError> {
        wire.bounds.poll()?;
        let mut storage = wire.storage.reserve(0)?;
        let mut captures = observation_storage(self.captures.len(), &mut storage)?;
        for (instance, payload) in &self.captures {
            wire.bounds.poll()?;
            captures.push((*instance, copy_observation_payload(payload, &mut storage)?));
        }
        let mut steps = observation_storage(self.steps.len(), &mut storage)?;
        for (role, prefix) in self.steps.iter().enumerate() {
            wire.bounds.poll()?;
            let appended = step.filter(|step| step.role == role);
            let count = prefix
                .len()
                .checked_add(appended.map_or(0, |step| step.observed.len()))
                .ok_or_else(|| observation_capacity(usize::MAX))?;
            let mut copied = observation_storage(count, &mut storage)?;
            for observation in prefix
                .iter()
                .chain(appended.into_iter().flat_map(|step| step.observed.iter()))
            {
                copied.push(copy_observation(observation, wire.bounds, &mut storage)?);
            }
            steps.push(copied);
        }
        if let Some(step) = step {
            assert!(
                step.role < steps.len(),
                "an arena-classified step names an existing role"
            );
        }
        Ok(Self {
            captures,
            steps,
            storage,
        })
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
        bounds: &Bounds,
        storage: &mut StorageLease,
    ) -> Result<Vec<ObservationClass>, ArenaError> {
        bounds.poll()?;
        let mut observations = observation_storage(self.steps.len(), storage)?;
        for own in &self.steps {
            bounds.poll()?;
            let count = self
                .captures
                .len()
                .checked_add(own.len())
                .ok_or_else(|| observation_capacity(usize::MAX))?;
            let mut class = observation_storage(count, storage)?;
            for (instance, payload) in &self.captures {
                bounds.poll()?;
                class.push(Observed::Captures {
                    instance: *instance,
                    payload: copy_observation_payload(payload, storage)?,
                });
            }
            for observed in own {
                class.push(copy_observation(observed, bounds, storage)?);
            }
            observations.push(class);
        }
        Ok(observations)
    }

    /// Whether this role's observation class matches another under the
    /// request's bounds, borrowing both classes.
    #[implements("FR-571-AC-4")]
    pub(crate) fn same_observations(
        &self,
        other: &Self,
        role: usize,
        bounds: &Bounds,
    ) -> Result<bool, ArenaError> {
        bounds.poll()?;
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
                    bounds.poll()?;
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
            bounds.poll()?;
            let equal = match (left, right) {
                (
                    Observed::ActingInstance { object: left },
                    Observed::ActingInstance { object: right },
                ) => left == right,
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
                ) => left == right && left_payload == right_payload,
                _ => false,
            };
            if !equal {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn observation_capacity(requested: usize) -> ArenaError {
    ArenaError::ValueCopy(filament_exact::Stop::Physical(
        filament_exact::PhysicalStop::Capacity {
            requested: u64::try_from(requested).map_or(
                filament_exact::Needed::Unrepresentable,
                filament_exact::Needed::Exact,
            ),
        },
    ))
}

fn observation_allocation(requested_bytes: usize) -> ArenaError {
    ArenaError::ValueCopy(filament_exact::Stop::Physical(
        filament_exact::PhysicalStop::Allocation { requested_bytes },
    ))
}

#[implements("FSpec-FR-331-AC-87")]
fn observation_storage<T>(count: usize, held: &mut StorageLease) -> Result<Vec<T>, ArenaError> {
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(|| observation_capacity(usize::MAX))?;
    std::alloc::Layout::array::<T>(count).map_err(|_| observation_capacity(bytes))?;
    reserve_observation_storage(held, bytes)?;
    let mut storage = Vec::new();
    storage
        .try_reserve_exact(count)
        .map_err(|_| observation_allocation(bytes))?;
    Ok(storage)
}

fn reserve_observation_storage(held: &mut StorageLease, bytes: usize) -> Result<(), ArenaError> {
    let total = held
        .bytes()
        .checked_add(filament_exact::length_amount(bytes))
        .ok_or_else(|| observation_capacity(usize::MAX))?;
    held.resize(total)?;
    Ok(())
}

fn copy_observation_payload(
    payload: &[u8],
    storage: &mut StorageLease,
) -> Result<Vec<u8>, ArenaError> {
    let mut copied = observation_storage(payload.len(), storage)?;
    copied.extend_from_slice(payload);
    Ok(copied)
}

#[implements("FSpec-FR-331-AC-87")]
/// Copy an observed node under the original bounds and storage owner.
///
/// # Errors
/// The owner's admission refusal, or the copy's capacity or allocation stop.
pub fn copy_observation_node_funded(
    node: &CheckedNodeId,
    wire: &WireLimits<'_>,
) -> Result<CheckedNodeId, ArenaError> {
    let mut storage = wire.storage.reserve(0)?;
    copy_observation_node(node, wire.bounds, &mut storage)
}

fn copy_observation_node(
    node: &CheckedNodeId,
    bounds: &Bounds,
    storage: &mut StorageLease,
) -> Result<CheckedNodeId, ArenaError> {
    bounds.poll()?;
    let mut path = observation_storage(node.path.len(), storage)?;
    for segment in &node.path {
        bounds.poll()?;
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
    bounds: &Bounds,
    storage: &mut StorageLease,
) -> Result<Observed, ArenaError> {
    bounds.poll()?;
    match observation {
        Observed::ActingInstance { object } => {
            // The kernel reference copy shares its identity; it allocates nothing.
            Ok(Observed::ActingInstance {
                object: object.clone(),
            })
        }
        Observed::Captures { instance, payload } => Ok(Observed::Captures {
            instance: *instance,
            payload: copy_observation_payload(payload, storage)?,
        }),
        Observed::Sent { node, payload } => Ok(Observed::Sent {
            node: copy_observation_node(node, bounds, storage)?,
            payload: copy_observation_payload(payload, storage)?,
        }),
        Observed::Received { node, payload } => Ok(Observed::Received {
            node: copy_observation_node(node, bounds, storage)?,
            payload: copy_observation_payload(payload, storage)?,
        }),
    }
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
        bounds: &Bounds,
        storage: &mut StorageLease,
    ) -> Result<Option<RoleStep>, ArenaError> {
        bounds.poll()?;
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
        let node = copy_observation_node(node(&self.names, path)?, bounds, storage)?;
        let payload = self
            .system
            .binder_record_bytes(transition)?
            .unwrap_or_default();
        reserve_observation_storage(storage, payload.capacity())?;
        let mut observed =
            observation_storage(1 + usize::from(transition.actor().is_some()), storage)?;
        if let Some(actor) = transition.actor() {
            observed.push(Observed::ActingInstance {
                object: actor.object.clone(),
            });
        }
        let (action, event) = match receive_from {
            Some(sender) => (
                StrategyAction::Receive {
                    peer: copy_observation_node(&self.names.roles()[sender], bounds, storage)?,
                },
                Observed::Received { node, payload },
            ),
            None => (
                StrategyAction::Send {
                    node: copy_observation_node(&node, bounds, storage)?,
                },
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
        bounds: &Bounds,
    ) -> Result<Seen, ArenaError> {
        bounds.poll()?;
        for (instance, payload) in self.system.capture_bytes(state)? {
            seen.bind_capture(instance, payload, bounds)?;
        }
        Ok(seen)
    }
}

#[cfg(test)]
mod retained_prefix_tests {
    use super::*;
    use filament_contract_model::CheckedNodePathSegment;
    use filament_exact::{PhysicalStop, StorageBudget, StorageClass};
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use ix_trace_rs::trace;
    use std::sync::Arc;

    fn node(name: &str) -> CheckedNodeId {
        CheckedNodeId {
            package: "arena-fixture".into(),
            path: vec![CheckedNodePathSegment::Name(name.into())],
            ordinal: 7,
        }
    }

    fn wire(storage: &StorageBudget) -> WireLimits<'_> {
        WireLimits {
            bounds: fixture_bounds(),
            storage,
        }
    }

    fn workspace_stop(error: &ArenaError, bound: u64) -> bool {
        matches!(
            error,
            ArenaError::ValueCopy(Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Builder,
                bound: actual,
                ..
            })) if *actual == bound
        )
    }

    fn history() -> Seen {
        let mut seen = Seen::new(2, &wire(fixture_storage())).unwrap();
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

    /// Independently allocated actor identities compare by value.
    #[test]
    #[trace("FR-571-AC-4")]
    fn actor_comparison_matches_large_equal_identities() {
        let actor = || {
            fsl_replay_base::test_support::fixture_object_reference(
                fsl_replay_base::test_support::fixture_universe(1),
                fsl_replay_base::test_support::fixture_effective(2),
                &"a".repeat(8192),
            )
        };
        let left_actor = actor();
        let right_actor = actor();
        assert_ne!(
            left_actor.object().as_str().as_ptr(),
            right_actor.object().as_str().as_ptr()
        );
        let mut left = Seen::new(1, &wire(fixture_storage())).unwrap();
        left.steps[0].push(Observed::ActingInstance { object: left_actor });
        let mut right = Seen::new(1, &wire(fixture_storage())).unwrap();
        right.steps[0].push(Observed::ActingInstance {
            object: right_actor,
        });
        assert!(left.same_observations(&right, 0, fixture_bounds()).unwrap());
        assert!(
            matches!(&left.steps[0][0], Observed::ActingInstance { object } if object.object().as_str() == "a".repeat(8192))
        );
        assert!(
            matches!(&right.steps[0][0], Observed::ActingInstance { object } if object.object().as_str() == "a".repeat(8192))
        );
    }

    /// A nested checked-node path compares by value across independent allocations.
    #[test]
    #[trace("FR-571-AC-4")]
    fn node_comparison_matches_independent_long_paths() {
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
        let mut left = Seen::new(1, &wire(fixture_storage())).unwrap();
        left.steps[0].push(Observed::Sent {
            node: long_node(),
            payload: vec![1, 2, 3],
        });
        let mut right = Seen::new(1, &wire(fixture_storage())).unwrap();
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
        assert!(left.same_observations(&right, 0, fixture_bounds()).unwrap());
        assert_eq!(left_node.path.len(), 66);
        assert_eq!(right_node.path.len(), 66);
    }

    /// Every native variant, payload and scalar still participates in its role's ordered class.
    #[test]
    #[trace("FR-571-AC-4")]
    fn observation_comparison_keeps_role_variant_capture_and_node_distinctions() {
        let left = history();
        let mut right = history();
        assert!(left.same_observations(&right, 0, fixture_bounds()).unwrap());
        assert!(left.same_observations(&right, 1, fixture_bounds()).unwrap());
        assert!(!left.same_observations(&right, 2, fixture_bounds()).unwrap());
        right.captures[0].0 = 1;
        assert!(!left.same_observations(&right, 0, fixture_bounds()).unwrap());
        right.captures[0].0 = 2;
        right.captures[0].1[0] = 0;
        assert!(!left.same_observations(&right, 0, fixture_bounds()).unwrap());
        right.captures[0].1[0] = 2;
        let Observed::Sent { node: id, .. } = &mut right.steps[0][0] else {
            panic!("sent fixture");
        };
        id.ordinal += 1;
        assert!(!left.same_observations(&right, 0, fixture_bounds()).unwrap());
        let Observed::Sent { node: id, payload } = &mut right.steps[0][0] else {
            panic!("sent fixture");
        };
        id.ordinal -= 1;
        payload[0] = 0;
        assert!(!left.same_observations(&right, 0, fixture_bounds()).unwrap());
        right.steps[0][0] = Observed::Received {
            node: node("sent"),
            payload: vec![3, 4, 5],
        };
        assert!(!left.same_observations(&right, 0, fixture_bounds()).unwrap());
        assert!(left.same_observations(&right, 1, fixture_bounds()).unwrap());
        right.steps[0][0] = Observed::Sent {
            node: node("different"),
            payload: vec![3, 4, 5],
        };
        assert!(!left.same_observations(&right, 0, fixture_bounds()).unwrap());
        right.steps[0][0] = Observed::Sent {
            node: node("sent"),
            payload: vec![3, 4, 5],
        };
        right.steps[0].push(Observed::Sent {
            node: node("extra"),
            payload: vec![],
        });
        assert!(!left.same_observations(&right, 0, fixture_bounds()).unwrap());
        let mut actor_left = Seen::new(1, &wire(fixture_storage())).unwrap();
        actor_left.steps[0].push(Observed::ActingInstance {
            object: fsl_replay_base::test_support::fixture_object_reference(
                fsl_replay_base::test_support::fixture_universe(1),
                fsl_replay_base::test_support::fixture_effective(2),
                "actor",
            ),
        });
        for (universe, effective, object) in [(3, 2, "actor"), (1, 4, "actor"), (1, 2, "other")] {
            let mut actor_right = Seen::new(1, &wire(fixture_storage())).unwrap();
            actor_right.steps[0].push(Observed::ActingInstance {
                object: fsl_replay_base::test_support::fixture_object_reference(
                    fsl_replay_base::test_support::fixture_universe(universe),
                    fsl_replay_base::test_support::fixture_effective(effective),
                    object,
                ),
            });
            assert!(!actor_left
                .same_observations(&actor_right, 0, fixture_bounds())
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
            let storage = StorageBudget::new(StorageClass::Builder, 0);
            let wire = wire(&storage);
            let mut result = None;
            let measured = allocation_counter::measure(|| {
                result = Some(seen.extended(appended, &wire));
            });
            assert_eq!(
                measured.count_total, 0,
                "denial must precede every native prefix copy"
            );
            let Some(Err(error)) = result else {
                panic!("the route must refuse the first capture-slot reservation");
            };
            assert!(
                matches!(
                    error,
                    ArenaError::ValueCopy(Stop::Physical(PhysicalStop::WorkspaceLimit {
                        class: StorageClass::Builder,
                        bound: 0,
                        requested: filament_exact::Needed::Exact(requested),
                    })) if requested == filament_exact::length_amount(
                        2 * std::mem::size_of::<(u64, Vec<u8>)>(),
                    )
                ),
                "{error:?}"
            );
            assert_eq!(storage.live(), 0);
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
        let storage = StorageBudget::new(StorageClass::Builder, exact);
        let next = seen
            .extended(Some(&step), &wire(&storage))
            .expect("the complete public prefix footprint fits exactly");
        assert_eq!(storage.live(), exact);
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
        let mut classes = storage.reserve(0).unwrap();
        let Err(error) = next.observations(fixture_bounds(), &mut classes) else {
            panic!("class materialization must reuse the prefix's exhausted storage owner");
        };
        assert!(workspace_stop(&error, exact), "{error:?}");
        assert_eq!(classes.bytes(), 0);
        assert_eq!(storage.live(), exact);
        let short_storage = StorageBudget::new(StorageClass::Builder, exact - 1);
        let Err(error) = seen.extended(Some(&step), &wire(&short_storage)) else {
            panic!("one byte below the exact prefix must refuse");
        };
        assert!(workspace_stop(&error, exact - 1), "{error:?}");
        assert_eq!(short_storage.live(), 0);
        assert_eq!(seen.captures, [(2, vec![2]), (9, vec![9, 8])]);
        assert_eq!(seen.steps.iter().map(Vec::len).collect::<Vec<_>>(), [1, 1]);
    }

    /// A live ancestor keeps its reservation while a descendant is built.
    #[test]
    #[trace("FR-571-AC-4")]
    fn successive_prefixes_share_the_live_storage_owner() {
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
        let limit = 2 * bytes - 1;
        let storage = StorageBudget::new(StorageClass::Builder, limit);
        let bounded_wire = wire(&storage);
        let first = Seen::new(1, &wire(fixture_storage()))
            .unwrap()
            .extended(Some(&step), &bounded_wire)
            .expect("the first prefix fits");
        assert_eq!(storage.live(), bytes);
        let Err(error) = first.extended(None, &bounded_wire) else {
            panic!("the second prefix must use the first prefix's remaining space");
        };
        assert!(workspace_stop(&error, limit), "{error:?}");
        assert_eq!(
            storage.live(),
            bytes,
            "the denied descendant releases its lease"
        );
        assert!(
            matches!(first.steps[0].as_slice(), [Observed::Captures { instance: 4, payload }] if payload == &[42])
        );
    }

    /// Extending a prefix keeps the complete actor identity.
    #[test]
    #[trace("FR-571-AC-4")]
    fn actor_prefix_preserves_the_copied_identity() {
        let object = fsl_replay_base::test_support::fixture_object_reference(
            fsl_replay_base::test_support::fixture_universe(1),
            fsl_replay_base::test_support::fixture_effective(2),
            "actor",
        );
        let mut seen = Seen::new(1, &wire(fixture_storage())).unwrap();
        seen.steps[0].push(Observed::ActingInstance { object });
        let copied = seen
            .extended(None, &wire(fixture_storage()))
            .expect("the finite original request admits the actor copy");
        let (
            Observed::ActingInstance { object: original },
            Observed::ActingInstance { object: copied },
        ) = (&seen.steps[0][0], &copied.steps[0][0])
        else {
            panic!("the complete typed actor reference survives the prefix copy");
        };
        assert_eq!(original.object().as_str(), "actor");
        assert_eq!(copied, original);
    }

    /// The copied class, including every capture prefix, belongs to this owner.
    #[test]
    #[trace("FR-571-AC-4")]
    fn observation_denial_precedes_copied_class_allocation() {
        let seen = history();
        let original = seen.captures[0].1.as_ptr();
        let storage = StorageBudget::new(StorageClass::Builder, 0);
        let mut lease = storage.reserve(0).unwrap();
        let _ = allocation_counter::measure(|| {});
        let mut result = None;
        let measured = allocation_counter::measure(|| {
            result = Some(seen.observations(fixture_bounds(), &mut lease));
        });
        assert_eq!(measured.count_total, 0);
        let Some(Err(error)) = result else {
            panic!("the originating owner must deny the outer class buffer before copying");
        };
        assert!(
            matches!(
                error,
                ArenaError::ValueCopy(Stop::Physical(PhysicalStop::WorkspaceLimit {
                    class: StorageClass::Builder,
                    bound: 0,
                    requested: filament_exact::Needed::Exact(requested),
                })) if requested == filament_exact::length_amount(
                    2 * std::mem::size_of::<ObservationClass>(),
                )
            ),
            "{error:?}"
        );
        assert_eq!(storage.live(), 0);
        assert_eq!(seen.captures[0].1.as_ptr(), original);
        assert_eq!(seen.captures, [(2, vec![2]), (9, vec![9, 8])]);
    }

    /// Prefix and class copies share one explicit allowance, with no render reset.
    #[test]
    #[trace("FR-571-AC-4")]
    fn observation_classes_keep_order_at_exact_live_storage() {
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
            let storage = StorageBudget::new(StorageClass::Builder, limit);
            let next = seen
                .extended(Some(&step), &wire(&storage))
                .expect("this request admits the original prefix first");
            assert_eq!(storage.live(), filament_exact::length_amount(prefix_bytes));
            let source_pointer = next.captures[0].1.as_ptr();
            let mut classes = storage.reserve(0).unwrap();
            let observations = next.observations(fixture_bounds(), &mut classes);
            assert_eq!(next.captures[0].1.as_ptr(), source_pointer);
            assert_eq!(next.captures, [(2, vec![2]), (9, vec![9, 8])]);
            assert_eq!(next.steps.iter().map(Vec::len).collect::<Vec<_>>(), [1, 2]);
            if limit < exact {
                let Err(error) = observations else {
                    panic!(
                        "one byte below the combined allowance must preserve the original refusal"
                    );
                };
                assert!(workspace_stop(&error, limit), "{error:?}");
                assert_eq!(storage.live(), next.storage.bytes() + classes.bytes());
                continue;
            }
            let observations =
                observations.expect("the complete prefix and class copies fit exactly");
            assert_eq!(storage.live(), exact);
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

    /// A duplicate keeps the first binding without taking another storage slot.
    #[test]
    #[trace("FR-571-AC-4")]
    fn capture_rows_admit_only_new_slots_and_keep_first_binding() {
        let row = filament_exact::length_amount(std::mem::size_of::<(u64, Vec<u8>)>());
        let exact = 2 * row + 5;
        let _ = allocation_counter::measure(|| {});
        for limit in [exact - 1, exact] {
            let storage = StorageBudget::new(StorageClass::Builder, limit);
            let mut seen = Seen::new(0, &wire(&storage)).unwrap();
            seen.bind_capture(7, vec![1, 2], fixture_bounds())
                .expect("the first row fits");
            assert_eq!(storage.live(), row + 2);
            let original = seen.captures[0].1.as_ptr();
            seen.bind_capture(7, vec![99], fixture_bounds())
                .expect("an existing ordinal needs no additional row");
            assert_eq!(storage.live(), row + 2);
            assert_eq!(seen.captures, [(7, vec![1, 2])]);
            assert_eq!(seen.captures[0].1.as_ptr(), original);
            let payload = vec![3, 4, 5];
            let mut result = None;
            let measured = allocation_counter::measure(|| {
                result = Some(seen.bind_capture(3, payload, fixture_bounds()));
            });
            if limit < exact {
                assert_eq!(
                    measured.count_total, 0,
                    "row denial precedes vector growth and insertion"
                );
                let Some(Err(error)) = result else {
                    panic!("the original owner must refuse the next row and its payload");
                };
                assert!(workspace_stop(&error, limit), "{error:?}");
                assert_eq!(storage.live(), row + 2);
                assert_eq!(seen.captures, [(7, vec![1, 2])]);
                assert_eq!(seen.captures[0].1.as_ptr(), original);
            } else {
                assert!(matches!(result, Some(Ok(()))));
                assert_eq!(storage.live(), exact);
                assert_eq!(seen.captures, [(3, vec![3, 4, 5]), (7, vec![1, 2])]);
                assert_eq!(seen.captures[1].1.as_ptr(), original);
            }
        }
    }
}
