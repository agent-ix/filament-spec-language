// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 §2.2 ST-1, ST-2, ST-6 to ST-10: the thread steps of a protocol
//! state other than the channel steps (`channel`), each applied atomically
//! and followed by FO-1's settling, and PD-4's blocked threads of a state
//! none of whose steps is enabled.
//!
//! After every step the instance it moved is normalised: a parallel
//! instance's dispositions follow its branch threads; a thread that is
//! neither `running` nor unread by its instance's join leaves the state; a
//! parallel instance whose join has settled and none of whose branch threads
//! is `running` leaves it (PS-3, PS-4); each live thread drops every entry
//! of its binder environment through which it reaches no reader, and the
//! environment of a thread that leaves goes with it (PS-5); and a `repeat`
//! counter of a thread that is no longer running leaves it (PS-6). The key
//! is then a function of what the protocol can still do (PS-8).

use crate::context::EvalContext;
use filament_checked::model::protocol::{CheckedJoinPolicy, CheckedOutstanding, ControlStep};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_checked::model::protocol::AccessClass;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{Stop, StorageBox, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::protocol::AccessOrdering;

use filament_checked::CheckedBody;
use ix_trace_rs::implements;

use super::access::{
    cell_unchanged, effective_access, effective_ordering, EnabledApplication, EnabledReader,
    InstanceAccess, StateWeakAccesses, ThreadAttempt,
};
use super::identity::{
    BlockedThread, ProtocolTransition, StepKind, ThreadPath, VisibilityRead, WaitCause,
};
use super::memory::{
    Access, Chosen, GatedStep, MemoryModel, Read, ReadChoice, SharedCell, Written,
};
use super::program::{Cursor, Join, Rest};
use super::race::AccessRecord;
use super::settle::Settled;
use super::{
    undetermined, Bound, Instance, Parallel, ParallelKey, PendingAccess, ProtocolRefusal,
    ProtocolState, ProtocolSystem, ProtocolThreadDisposition, Thread,
};
use crate::simulation::expansion::{Expansion, ExpansionLimit, ExpansionStop};
use crate::simulation::footprint::Location;
use crate::simulation::model::encode::{reference_enc, value_enc, Enc};
use crate::simulation::model::FootprintError;
use crate::simulation::model::ModelKeyExpansionError;
use crate::simulation::model::{
    Applied, CandidateCount, ClauseEvaluationVerdict, ClauseOutcome, FirstApplication,
    ModelFinding, ModelSimState, Observed, ObservedIdentities, OperationRef, EXHAUSTED,
};
use crate::simulation::subject::Cut;

/// One application of an attempt, the observation it was applied over and
/// the message it read there (FR-229).
struct Observation<'o, 's> {
    applied: &'o Applied,
    observed: &'o Observed<'s>,
    read: Option<ReadChoice>,
}

/// A control step owned by one protocol thread.
#[derive(Clone, Copy)]
struct ThreadStep<'a> {
    ordinal: u64,
    path: &'a ThreadPath,
    node: ProtocolNodeId,
}

/// One successor of a protocol state.
pub(super) type Successor<M> = (ProtocolTransition, ProtocolState<M>);

/// One protocol state's expansion.
pub(super) type ProtocolExpansion<M> =
    Expansion<ProtocolTransition, ProtocolState<M>, ModelFinding>;
pub(super) type Keyed<M> =
    crate::simulation::Bounded<(Vec<u8>, ProtocolTransition), ProtocolState<M>>;

/// What one expansion gathers: its candidate budget, its successors and its
/// findings.
pub(super) struct Gathered<M: MemoryModel> {
    /// Diagnostic replay alone records where each rejected binding's
    /// successors begin, paired with its first failing clause index.
    pub(super) rejected: Option<Vec<(usize, usize)>>,
    pub(super) identity: IdentityLimits,
    pub(super) budget: CandidateCount,
    pub(super) successors: Vec<Successor<M>>,
    pub(super) findings: Vec<ModelFinding>,
    /// What a method bound left unexpanded (ADR-025 MB-3, ADR-027 AE-4).
    pub(super) cut: Cut,
}

/// The thread that reads a node's slots, and the node.
#[derive(Clone, Copy)]
pub(super) struct Reader<'r> {
    pub(super) instance: &'r Instance,
    pub(super) path: &'r ThreadPath,
    pub(super) node: ProtocolNodeId,
}

include!("steps_identity_helpers.rs");
mod related_replay;

/// Whether `policy` holds over `completed` of the joined labels (FSpec
/// FR-171): `all`, every one; `any`, one; `quorum(n)`, `n`.
///
/// A `predicate` join is decided by its function instead, in
/// [`ProtocolSystem::join_enabled`].
fn policy_holds(
    policy: &CheckedJoinPolicy,
    joined: usize,
    completed: usize,
) -> Result<bool, ProtocolRefusal> {
    match policy {
        CheckedJoinPolicy::All => Ok(completed == joined),
        CheckedJoinPolicy::Any => Ok(completed >= 1),
        CheckedJoinPolicy::Quorum(count) => {
            Ok(u64::try_from(completed).is_ok_and(|done| done >= *count))
        }
        CheckedJoinPolicy::Predicate { .. } => Err(ProtocolRefusal::fault(
            "a-predicate-join-is-decided-by-its-function",
        )),
    }
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// Every transition identity of the running protocol threads, including
    /// disabled model applications at attempt nodes (FR-156). The ordinary
    /// expansion contains only enabled steps; the POR candidate also needs
    /// the disabled attempts whose enabling footprints an enabled step may
    /// affect.
    #[implements("FR-162-AC-8")]
    pub fn transition_identities(
        &self,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ProtocolTransition>, ExpansionStop> {
        let expansion = self.expand_bounded(state, ctx)?.0;
        let mut identities: Vec<ProtocolTransition> = expansion
            .successors
            .iter()
            .map(|(identity, _)| identity.clone())
            .collect();
        let model_identities = self.model.transition_identities(&state.model, ctx)?;
        for instance in state.instances.values() {
            for (path, thread) in &instance.threads {
                if thread.disposition != ProtocolThreadDisposition::Running {
                    continue;
                }
                let Rest::Node(node) = thread.rest else {
                    continue;
                };
                let Some(attempt) = self.program.attempts.get(&node) else {
                    continue;
                };
                let Some(operation) = self
                    .model
                    .operation_text(attempt.declaring.clone(), &attempt.operation)
                else {
                    return Err(super::broken());
                };
                let text = self.program.text(node).map_err(|_| super::broken())?;
                for application in &model_identities {
                    if application.operation() != operation {
                        continue;
                    }
                    let Some(receiver) = application.receiver() else {
                        return Err(super::broken());
                    };
                    let Some(receiver) = super::super::model::encode::parse_reference(
                        receiver,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(ExpansionStop::from_stop)?
                    else {
                        return Err(super::broken());
                    };
                    let arguments = application
                        .arguments()
                        .iter()
                        .map(|argument| {
                            serde_json::from_str(argument)
                                .map(Enc::Json)
                                .map_err(|_| super::broken())
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    identities.push(ProtocolTransition::attempt(
                        path.clone(),
                        text.to_owned(),
                        application.clone(),
                        reference_enc(&receiver),
                        arguments,
                        None,
                    ));
                }
            }
        }
        identities.sort();
        identities.dedup();
        Ok(identities)
    }

    /// FR-148/FR-379: classify one admitted protocol state using the same
    /// bounded expansion and terminal predicate used by the ordinary
    /// protocol subject interface.
    pub fn terminal_class_for_state(
        &self,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::simulation::model::TerminalClass, ExpansionStop> {
        self.successors_and_terminal(state, ctx)
            .map(|(_, terminal)| terminal)
    }

    /// One bounded expansion and terminal classification of the same state,
    /// so product relation checks account for exactly the successors they
    /// inspect.
    pub fn successors_and_terminal(
        &self,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<super::ProtocolSuccessorsAndTerminal<M>, ExpansionStop> {
        let (expansion, cut) = self.expand_bounded(state, ctx)?;
        let terminal = self.classify(state, &expansion, cut, ctx)?;
        Ok((expansion, terminal))
    }

    /// The protocol transition's complete binder record in FR-181's typed
    /// canonical JSON form. `None` means the transition has no record binder.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when the admitted binder has no typed canonical
    /// representation.
    pub fn binder_record_json(
        &self,
        transition: &ProtocolTransition,
    ) -> Result<Option<serde_json::Value>, ExpansionStop> {
        let Some(bytes) = self.binder_record_bytes(transition)? else {
            return Ok(None);
        };
        serde_json::from_slice(&bytes)
            .map(Some)
            .map_err(|_| super::broken())
    }

    /// The protocol transition's complete binder record as FR-181's typed
    /// canonical bytes. `None` means the transition has no record binder.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when the admitted binder has no typed canonical
    /// representation.
    pub fn binder_record_bytes(
        &self,
        transition: &ProtocolTransition,
    ) -> Result<Option<Vec<u8>>, ExpansionStop> {
        let Some(record) = transition.binder_record() else {
            return Ok(None);
        };
        let encoded = value_enc(record, self.model.typing());
        filament_canonical::to_vec(&encoded, filament_canonical::Limits::new(u64::MAX))
            .map(Some)
            .map_err(|_| super::broken())
    }

    /// Every enabled step of `state` with its successor, in ascending JCS
    /// bytes of its identity (FR-215 "The system"), and the state's
    /// findings: FR-120's invariant findings of its model state, then each
    /// running thread's contract and protocol-expression findings, threads
    /// in ascending JCS bytes of their paths (ADR-027 TS-4).
    ///
    /// Beside the expansion, what a method bound left of the state
    /// unexpanded: a store the memory bound cut (ADR-025 MB-3), or an
    /// `activate` step the instance bound did not expand (ADR-027 AE-4).
    pub(super) fn expand_bounded(
        &self,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(ProtocolExpansion<M>, Cut), ExpansionStop> {
        self.expand_bounded_with_identity(state, super::identity_limits(), ctx)
            .map_err(default_expansion_stop)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-101-AC-1")]
    pub(super) fn expand_keyed(
        &self,
        state: &ProtocolState<M>,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Keyed<M>, ModelKeyExpansionError> {
        let mut budget = self.model.budget();
        let identities = ObservedIdentities::new(&state.model);
        let accesses = self.state_accesses_observing(state, &mut budget, &identities, ctx)?;
        let access_findings = accesses
            .shared()
            .iter()
            .cloned()
            .map(|location| ModelFinding::WeakAccessShared { location });
        let mut gathered = Gathered {
            rejected: None,
            identity,
            budget,
            successors: Vec::new(),
            findings: self.model.invariant_findings(&state.model, ctx)?,
            cut: Cut::default(),
        };
        gathered
            .findings
            .extend(state.initial_findings.iter().cloned());
        gathered.findings.extend(access_findings);
        let mut running = Vec::new();
        for (ordinal, instance) in &state.instances {
            for (path, thread) in &instance.threads {
                if thread.disposition == ProtocolThreadDisposition::Running {
                    running.push((
                        jcs_with_identity(path, identity)?,
                        *ordinal,
                        instance,
                        path,
                        thread,
                    ));
                }
            }
        }
        running.sort_by(|left, right| left.0.cmp(&right.0));
        for (_, ordinal, instance, path, thread) in running {
            match thread.rest {
                Rest::Fork(node) => {
                    if self.gate(state, path, GatedStep::Fork) {
                        self.fork(state, ordinal, path, node, &mut gathered, ctx)?;
                    }
                }
                Rest::Join(node) => {
                    if self.join_enabled(instance, path, node, &mut gathered.findings, ctx)?
                        && self.gate(state, path, GatedStep::Join)
                    {
                        self.join(state, ordinal, path, node, &mut gathered, ctx)?;
                    }
                }
                Rest::Node(node) => {
                    self.by_owner_with_identity(
                        instance,
                        self.program.acting.get(&node).copied(),
                        None,
                        &mut gathered,
                        |gathered| {
                            self.event_node(
                                state,
                                ThreadStep {
                                    ordinal,
                                    path,
                                    node,
                                },
                                Cursor::Exit(node),
                                &accesses,
                                &identities,
                                gathered,
                                ctx,
                            )
                        },
                    )?;
                }
                Rest::Await(node) => {
                    let awaited = self.program.awaited(node)?;
                    let text = self.program.text(node)?.to_owned();
                    let mut next = state.clone();
                    if self.place(
                        &mut next,
                        ordinal,
                        path,
                        Cursor::Enter(awaited.timeout),
                        &mut gathered.findings,
                        ctx,
                    )? {
                        self.normalize(&mut next, ordinal)?;
                        gathered.successors.push((
                            ProtocolTransition::control(StepKind::Timeout, path.clone(), text),
                            next,
                        ));
                    }
                    self.by_owner_with_identity(
                        instance,
                        self.program.acting.get(&awaited.event).copied(),
                        None,
                        &mut gathered,
                        |gathered| {
                            self.event_node(
                                state,
                                ThreadStep {
                                    ordinal,
                                    path,
                                    node: awaited.event,
                                },
                                Cursor::Enter(awaited.then),
                                &accesses,
                                &identities,
                                gathered,
                                ctx,
                            )
                        },
                    )?;
                }
                Rest::Finish => self.finish(state, ordinal, path, &mut gathered, ctx)?,
                Rest::Compensate(index) | Rest::Retry(index) => {
                    self.by_owner_with_identity(
                        instance,
                        self.program.template(index)?.role,
                        Some(&[StepKind::CAttempt, StepKind::CFail, StepKind::CTimeout]),
                        &mut gathered,
                        |gathered| {
                            self.compensation(state, ordinal, path, thread.rest, gathered, ctx)
                                .map_err(Into::into)
                        },
                    )?;
                }
                Rest::Check(_) | Rest::End => {}
            }
        }
        for (ordinal, instance) in &state.instances {
            self.role_steps(state, *ordinal, instance, &mut gathered, ctx)?;
        }
        gathered.cut.instances = self.activate_steps(state, &mut gathered, ctx)?;
        self.channel_steps(state, &mut gathered)?;
        for step in self.memory.internal_steps(&state.memory, &state.model) {
            let mut next = state.clone();
            next.model = step.model;
            next.memory = step.component;
            gathered
                .successors
                .push((ProtocolTransition::memory(step.identity), next));
        }
        let mut keyed = Vec::with_capacity(gathered.successors.len());
        for (transition, next) in gathered.successors {
            let bytes = jcs_with_identity(&transition, identity)?;
            keyed.push(((bytes, transition), next));
        }
        keyed.sort_by(|((left, _), _), ((right, _), _)| left.cmp(right));
        Ok((
            Expansion {
                successors: keyed,
                findings: gathered.findings,
            },
            gathered.cut,
        ))
    }

    /// EN-1 MA-1: classify the applications admitted at each live thread's
    /// current observation. Potential footprints are used only to enumerate
    /// memory-model reads that may back a later enabled application.
    pub(super) fn state_accesses(
        &self,
        state: &ProtocolState<M>,
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<StateWeakAccesses, ExpansionStop> {
        self.state_accesses_observing(state, budget, &ObservedIdentities::new(&state.model), ctx)
    }

    /// [`Self::state_accesses`], each observation of `state`'s model
    /// identified through `identities`.
    #[implements("FR-220-AC-11", "FR-220-AC-15", "FR-224-AC-7", "FR-224-AC-8")]
    fn state_accesses_observing(
        &self,
        state: &ProtocolState<M>,
        budget: &mut CandidateCount,
        identities: &ObservedIdentities<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<StateWeakAccesses, ExpansionStop> {
        let mut applications = Vec::new();
        let mut readers = Vec::new();
        let empty_transitions = BTreeSet::new();
        for (instance_ordinal, instance) in &state.instances {
            for (path, thread) in &instance.threads {
                if thread.disposition == ProtocolThreadDisposition::Cancelled {
                    continue;
                }
                let mut observations = Vec::new();
                match thread.rest {
                    Rest::Node(_) => observations.push(path.clone()),
                    Rest::Fork(node) => {
                        let join = self
                            .program
                            .joins
                            .get(&node)
                            .ok_or_else(|| ProtocolRefusal::fault("a-fork-has-a-join"))?;
                        let text = self.program.text(node)?;
                        let fork_ordinal = Self::free_ordinal(instance, path, node, text, join)?;
                        let inherited: Vec<_> = instance
                            .environment(path)
                            .map(|(node, bound)| (node, bound.clone()))
                            .collect();
                        for (label, body) in &join.branches {
                            let child = path.child(text, label, fork_ordinal);
                            observations.push(child.clone());
                            let mut preview = instance.clone();
                            for (bound_node, bound) in &inherited {
                                Self::bind(&mut preview, *bound_node, &child, bound.clone());
                            }
                            if let super::settle::Settled::Rest(Rest::Node(reader)) = self
                                .settle(
                                    &mut preview,
                                    &child,
                                    Cursor::Enter(*body),
                                    &state.model,
                                    ctx,
                                )
                                .map_err(ExpansionStop::from)?
                            {
                                if self.program.events.contains_key(&reader)
                                    || self.program.messages.contains_key(&reader)
                                {
                                    readers.push(EnabledReader {
                                        instance: *instance_ordinal,
                                        path: child,
                                        node: reader,
                                        locations: self
                                            .potential
                                            .node_reads(self.program.text(reader)?)
                                            .iter()
                                            .cloned()
                                            .collect(),
                                    });
                                }
                            }
                        }
                    }
                    Rest::End if thread.disposition == ProtocolThreadDisposition::Completed => {
                        observations.push(path.clone());
                    }
                    _ => {}
                }
                for observation_path in observations {
                    let observed_context = self.weak_observation_context(&observation_path);
                    let Some(attempt_nodes) = self.attempts_by_weak_context.get(&observed_context)
                    else {
                        continue;
                    };
                    // Every attempt of the observation reads the same probe
                    // and the same messages of a location, so each is
                    // observed, and its memo identity encoded, once.
                    let probe = self.model.observed_from(
                        self.memory
                            .observe(&state.memory, &observation_path, &state.model),
                        identities,
                    );
                    let mut reads_at: BTreeMap<&Location, Vec<Observed<'_>>> = BTreeMap::new();
                    for node in attempt_nodes.iter().copied() {
                        let Some(attempt) = self.program.attempts.get(&node) else {
                            continue;
                        };
                        let operation = self.operation(node)?;
                        let select = |clause| attempt.contracts.contains(&clause);
                        let load_candidates = self.potential.load_candidates(node);
                        let readable: Vec<(&Location, _)> = load_candidates
                            .into_iter()
                            .flat_map(|candidates| candidates.keys())
                            .filter_map(|location| {
                                self.potential.cell(location).map(|cell| (location, cell))
                            })
                            .collect();
                        for &(location, cell) in &readable {
                            if reads_at.contains_key(location) {
                                continue;
                            }
                            let shared = super::memory::SharedCell {
                                location,
                                cell,
                                non_atomic: self.non_atomic.contains(location),
                            };
                            let reads = self.memory.reads(
                                &state.memory,
                                &observation_path,
                                &state.model,
                                &shared,
                            );
                            reads_at.insert(
                                location,
                                reads
                                    .into_iter()
                                    .map(|read| self.model.observed_from(read.observed, identities))
                                    .collect(),
                            );
                        }
                        let mut observations = vec![(&probe, None)];
                        let mut read_locations = BTreeSet::new();
                        for (location, _) in readable {
                            let reads = reads_at.get(location).map_or(&[][..], Vec::as_slice);
                            if !reads.is_empty() {
                                observations
                                    .extend(reads.iter().map(|read| (read, Some(location))));
                                read_locations.insert(location.clone());
                            }
                        }
                        for (observed, read_location) in observations {
                            let selected_transitions = read_location.map(|location| {
                                load_candidates
                                    .and_then(|candidates| candidates.get(location))
                                    .unwrap_or(&empty_transitions)
                            });
                            let package_constraint = self
                                .package_program
                                .as_ref()
                                .and_then(|package| package.controls.get(&node))
                                .is_some_and(|control| control.constraint.is_some());
                            let enabled: Vec<(ModelTransition, Option<Value>)> =
                                if attempt.constraint.is_some() || package_constraint {
                                    let applications = self.model.apply_attempt(
                                        &format!("{node:?}"),
                                        observed,
                                        &operation,
                                        &select,
                                        selected_transitions,
                                        budget,
                                        ctx,
                                    )?;
                                    let mut enabled =
                                        Vec::with_capacity(applications.successors.len());
                                    for applied in &applications.successors {
                                        let result = applied
                                            .result
                                            .as_ref()
                                            .map(|result| {
                                                result.checked_copy(ctx.bounds(), ctx.builder())
                                            })
                                            .transpose()?;
                                        enabled.push((applied.transition.clone(), result));
                                    }
                                    enabled
                                } else {
                                    self.model
                                        .enabled_attempt(
                                            &format!("{node:?}"),
                                            observed,
                                            &operation,
                                            &select,
                                            selected_transitions,
                                            budget,
                                            ctx,
                                        )?
                                        .into_iter()
                                        .map(|transition| (transition, None))
                                        .collect()
                                };
                            for (transition, result) in enabled {
                                let potential_access = self
                                    .potential
                                    .of(node)
                                    .and_then(|potential| potential.instance(&transition));
                                let potential_read = match potential_access {
                                    Some(InstanceAccess::Access {
                                        class: AccessClass::Load | AccessClass::Rmw,
                                        location: Some(location),
                                    }) => Some(location),
                                    Some(InstanceAccess::Shape { locations, .. }) => read_location
                                        .filter(|location| locations.contains(*location)),
                                    _ => None,
                                };
                                if let Some(location) = read_location {
                                    if potential_read != Some(location) {
                                        continue;
                                    }
                                } else if potential_read
                                    .is_some_and(|location| read_locations.contains(location))
                                {
                                    continue;
                                }
                                if attempt.constraint.is_some() || package_constraint {
                                    let mut frame =
                                        self.frame(instance, &observation_path, node, ctx)?;
                                    if let (Some(slot), Some(result)) =
                                        (self.program.binder_of.get(&node), result)
                                    {
                                        if let Some(entry) = frame.get_mut(*slot) {
                                            *entry = Some(result);
                                        }
                                    }
                                    let verdict = if let Some(constraint) = attempt.constraint {
                                        self.evaluate_observed(constraint, frame, observed, ctx)?
                                    } else {
                                        self.evaluate_package_control(
                                            node,
                                            frame,
                                            observed.state(),
                                            ctx,
                                        )?
                                        .unwrap_or(ClauseEvaluationVerdict::True)
                                    };
                                    if !matches!(verdict, ClauseEvaluationVerdict::True) {
                                        continue;
                                    }
                                }
                                let footprint = self.model_footprint(node, attempt, &transition)?;
                                applications.push(EnabledApplication {
                                    key: ThreadAttempt {
                                        instance: *instance_ordinal,
                                        path: observation_path.clone(),
                                        node,
                                    },
                                    transition,
                                    reads: footprint.reads.clone(),
                                    writes: footprint.writes.clone(),
                                });
                            }
                        }
                    }
                }
                if let Rest::Node(node) = thread.rest {
                    if self.program.events.contains_key(&node)
                        || self.program.messages.contains_key(&node)
                    {
                        readers.push(EnabledReader {
                            instance: *instance_ordinal,
                            path: path.clone(),
                            node,
                            locations: self
                                .potential
                                .node_reads(self.program.text(node)?)
                                .iter()
                                .cloned()
                                .collect(),
                        });
                    }
                }
            }
        }
        let classified = if let Some(protocol) = self.protocol {
            super::access::classify_enabled_state(
                &self.model,
                protocol,
                &self.program,
                &self.weak_ancestors,
                &state.model,
                applications,
                readers,
                ctx,
            )
        } else {
            let orderings = self
                .package_program
                .as_ref()
                .map(|package| {
                    package
                        .controls
                        .values()
                        .filter(|control| {
                            control.operation
                                == fsl_package_read::protocol_view::ControlOperation::Attempt
                        })
                        .map(|control| (control.id, control.ordering))
                        .collect()
                })
                .unwrap_or_default();
            super::access::classify_enabled_package_state(
                &self.model,
                &self.program,
                &self.weak_ancestors,
                &state.model,
                applications,
                readers,
                &orderings,
                ctx,
            )
        };
        classified.map_err(ExpansionStop::from)
    }

    /// The model locations the application `transition` of the attempt
    /// `node` reads and writes over the clauses its `contracts` select, its
    /// protocol locations left out.
    fn model_footprint(
        &self,
        node: ProtocolNodeId,
        attempt: &super::program::Attempt<'_>,
        transition: &ModelTransition,
    ) -> Result<Arc<super::ModelFootprint>, ProtocolRefusal> {
        let footprints = || {
            self.model_footprints
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        };
        let key = (node, transition.clone());
        if let Some(footprint) = footprints().get(&key) {
            return Ok(Arc::clone(footprint));
        }
        let node_name = self.program.text(node)?;
        let footprint = self
            .model
            .footprint_selecting(transition, Some(&attempt.contracts))
            .map_err(|error| match error {
                FootprintError::Refused(refusal) => ProtocolRefusal::NodeFootprint {
                    node: node_name.to_owned(),
                    refusal,
                },
                FootprintError::UnknownTransition | FootprintError::UnknownConstraint => {
                    ProtocolRefusal::fault("an-attempt-transition-has-a-footprint")
                }
            })?;
        let model_only = |locations: BTreeSet<Location>| -> BTreeSet<Location> {
            locations
                .into_iter()
                .filter(|location| !matches!(location, Location::Protocol(_)))
                .collect()
        };
        let footprint = Arc::new(super::ModelFootprint {
            reads: model_only(footprint.reads),
            writes: model_only(footprint.writes),
        });
        footprints().insert(key, Arc::clone(&footprint));
        Ok(footprint)
    }

    /// The weak-parallel branch steps of one path, in path order. This
    /// context selects the statically indexed attempt nodes for an
    /// observation.
    fn weak_observation_context(&self, path: &ThreadPath) -> Vec<(String, String)> {
        path.steps
            .iter()
            .filter_map(|step| {
                let super::identity::PathStep::Branch { node, branch, .. } = step else {
                    return None;
                };
                self.weak_parallel_paths
                    .contains(node)
                    .then(|| (node.clone(), branch.clone()))
            })
            .collect()
    }

    /// The steps of the thread `path` at the event node `node`, by its kind,
    /// each settling the thread from `after`.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn event_node(
        &self,
        state: &ProtocolState<M>,
        step: ThreadStep<'_>,
        after: Cursor,
        accesses: &StateWeakAccesses,
        identities: &ObservedIdentities<'_>,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ModelKeyExpansionError> {
        match self.program.control(step.node)?.step {
            ControlStep::Attempt => {
                if self.gate(state, step.path, GatedStep::Attempt) {
                    self.attempt(state, step, after, accesses, identities, gathered, ctx)?;
                }
            }
            ControlStep::Send => {
                if self.gate(state, step.path, GatedStep::Send) {
                    self.send(
                        state,
                        step.ordinal,
                        step.path,
                        step.node,
                        after,
                        gathered,
                        ctx,
                    )?;
                }
            }
            ControlStep::Receive => {
                if self.gate(state, step.path, GatedStep::Receive) {
                    self.receive(
                        state,
                        step.ordinal,
                        step.path,
                        step.node,
                        after,
                        gathered,
                        ctx,
                    )?;
                }
            }
            ControlStep::Event if self.program.recommendations.contains_key(&step.node) => {
                if self.gate(state, step.path, GatedStep::Attempt) {
                    self.recommend(state, step, after, gathered, ctx)?;
                }
            }
            ControlStep::Event => self.event(
                state,
                step.ordinal,
                step.path,
                step.node,
                after,
                accesses,
                gathered,
                ctx,
            )?,
            ControlStep::Fence => {
                let ordering = self.program.fence_ordering(step.node)?;
                if self.gate(state, step.path, GatedStep::Fence(ordering)) {
                    self.fence(
                        state,
                        step.ordinal,
                        step.path,
                        step.node,
                        after,
                        gathered,
                        ctx,
                    )?;
                }
            }
            ControlStep::Sequence
            | ControlStep::Branch
            | ControlStep::Parallel
            | ControlStep::Choice
            | ControlStep::Case
            | ControlStep::Repeat
            | ControlStep::Await
            | ControlStep::Check
            | ControlStep::Finish
            | ControlStep::CompensationTemplate => {
                return Err(ProtocolRefusal::fault("a-thread-rests-at-an-event-node").into());
            }
        }
        Ok(())
    }

    /// Settle the thread `path` of instance `ordinal` of `next` from
    /// `cursor` (FO-1), setting its rest point and, at the end of a branch
    /// body, its disposition. `false`, with the finding pushed, when a guard
    /// is undecided: the step is not taken, unless it reached a loop-proof
    /// failure that must remain available to the proof checker and replay.
    pub(super) fn place(
        &self,
        next: &mut ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        cursor: Cursor,
        findings: &mut Vec<ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionStop> {
        let ProtocolState {
            model,
            instances,
            initial_findings,
            ..
        } = next;
        let instance = instances
            .get_mut(&ordinal)
            .ok_or_else(|| ProtocolRefusal::fault("a-stepped-instance-is-live"))?;
        match self.settle(instance, path, cursor, model, ctx)? {
            Settled::Undecided(finding) => {
                if instance.loop_proof_violation.is_some() {
                    // Report the undecided guard at the reached state, so it
                    // cannot hide the proof failure by rejecting this step.
                    initial_findings.push(*finding);
                    return Ok(true);
                }
                findings.push(*finding);
                Ok(false)
            }
            Settled::Rest(rest) => {
                if let Some(thread) = instance.threads.get_mut(path) {
                    thread.rest = rest;
                    if rest == Rest::End {
                        thread.disposition = ProtocolThreadDisposition::Completed;
                    }
                }
                Ok(true)
            }
        }
    }

    /// The binding of an attempt's `result`: a copy retained under `ctx`.
    ///
    /// # Errors
    /// The stop of copying or retaining the value under `ctx`.
    fn result_binding(&self, result: &Value, ctx: &EvalContext<'_>) -> Result<Bound, Stop> {
        let enc = value_enc(result, self.model.typing());
        Bound::retained(result.checked_copy(ctx.bounds(), ctx.builder())?, enc, ctx)
    }

    /// Bind the binder of `node` of the thread `path` to `bound` (PS-5): the
    /// entry joins `path`'s own environment, replacing an earlier entry for
    /// the node. Every other thread keeps its own copy.
    pub(super) fn bind(
        instance: &mut Instance,
        node: ProtocolNodeId,
        path: &ThreadPath,
        bound: Bound,
    ) {
        instance
            .environments
            .entry(path.clone())
            .or_default()
            .insert(node, bound);
    }

    /// Whether `constraint` holds for the binder of the reader's node bound
    /// to `record`, read by the reader's thread at `observed`; an undecided
    /// constraint
    /// pushes its finding and holds for no record.
    pub(super) fn admits(
        &self,
        reader: Reader<'_>,
        constraint: Option<&CheckedBody>,
        slot: usize,
        record: &Value,
        observed: &ModelSimState,
        findings: &mut Vec<ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionStop> {
        let Reader {
            instance,
            path,
            node,
        } = reader;
        let mut frame = self.frame(instance, path, node, ctx)?;
        if let Some(entry) = frame.get_mut(slot) {
            *entry = Some(record.checked_copy(ctx.bounds(), ctx.builder())?);
        }
        let verdict = if let Some(constraint) = constraint {
            self.evaluate(constraint, frame, observed, ctx)?
        } else {
            self.evaluate_package_control(node, frame, observed, ctx)?
                .unwrap_or(ClauseEvaluationVerdict::True)
        };
        Ok(match verdict {
            ClauseEvaluationVerdict::True => true,
            ClauseEvaluationVerdict::False => false,
            ClauseEvaluationVerdict::Undecided(outcome) => {
                findings.push(undetermined(self.program.text(node)?, outcome));
                false
            }
        })
    }

    /// Whether every checked relationship premise holds for this candidate
    /// event binding in the same observed state as its constraint (FR-731).
    #[allow(
        clippy::too_many_arguments,
        reason = "the relatedness check reads the protocol's distinct step inputs"
    )]
    #[implements("FR-731-AC-3", "FSpec-FR-051-AC-9")]
    pub(super) fn related_admits(
        &self,
        instance: &Instance,
        path: &ThreadPath,
        node: ProtocolNodeId,
        slot: Option<usize>,
        record: Option<&Value>,
        observed: &ModelSimState,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionStop> {
        let Some(clauses) = self.program.related.get(&node) else {
            return Ok(true);
        };
        let text = self.program.text(node)?;
        for (index, clause) in clauses.iter().enumerate() {
            let mut frame = self.frame(instance, path, node, ctx)?;
            if let (Some(slot), Some(record)) = (slot, record) {
                if let Some(entry) = frame.get_mut(slot) {
                    *entry = Some(record.checked_copy(ctx.bounds(), ctx.builder())?);
                }
            }
            let [first, second] = self.related_values(&clause.ends, frame, observed, ctx)?;
            let source = match first {
                Ok(Value::Reference(reference)) => reference,
                Ok(_) => return Ok(false),
                Err(outcome) => {
                    gathered.findings.push(undetermined(text, outcome));
                    return Ok(false);
                }
            };
            let target = match second {
                Ok(Value::Reference(reference)) => reference,
                Ok(_) => return Ok(false),
                Err(outcome) => {
                    gathered.findings.push(undetermined(text, outcome));
                    return Ok(false);
                }
            };
            let holds = observed.state().extents.iter().any(|extent| {
                extent.relationship == clause.relationship
                    && extent
                        .instances
                        .iter()
                        .any(|instance| instance.source == source && instance.target == target)
            });
            if !holds {
                if let Some(rejected) = &mut gathered.rejected {
                    rejected.push((gathered.successors.len(), index));
                    return Ok(true);
                }
                return Ok(false);
            }
        }
        Ok(gathered.rejected.is_none())
    }

    /// The first relationship premise that rejects `transition` at `state`.
    /// Replay uses this only after expansion reports that the transition is
    /// not enabled, so a node-constraint or control-flow refusal keeps its
    /// ordinary cause instead of being mislabeled as a relationship failure.
    ///
    /// # Errors
    /// The stop of evaluating a constraint or relationship end under `ctx`.
    pub fn related_by_failure(
        &self,
        state: &ProtocolState<M>,
        transition: &ProtocolTransition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<String>, ExpansionStop> {
        let (Some(path), Some(thread)) = (transition.node(), transition.thread()) else {
            return Ok(None);
        };
        let Some((&node, _)) = self
            .program
            .controls
            .iter()
            .find(|(_, control)| control.text == path)
        else {
            return Ok(None);
        };
        let (Some(clauses), Some(instance)) = (
            self.program.related.get(&node),
            state.instances.get(&thread.instance),
        ) else {
            return Ok(None);
        };
        let at_node = |instance: &Instance| {
            instance.threads.get(thread).is_some_and(|running| {
                running.disposition == ProtocolThreadDisposition::Running
                    && running.rest == Rest::Node(node)
            })
        };
        if let Some(message) = self.program.messages.get(&node) {
            if !at_node(instance) {
                return Ok(None);
            }
            if !instance.pending_sends.contains_key(&(thread.clone(), node)) {
                let Some(record) = transition.binder_record() else {
                    return Ok(None);
                };
                let reader = Reader {
                    instance,
                    path: thread,
                    node,
                };
                let constraint = message.record.constraint;
                let slot = message.record.slot;
                let admitted = self.admits(
                    reader,
                    constraint,
                    slot,
                    record,
                    &state.model,
                    &mut Vec::new(),
                    ctx,
                )?;
                if !admitted {
                    return Ok(None);
                }
            }
        }
        let mut frame = self.frame(instance, thread, node, ctx)?;
        if let (Some(slot), Some(record)) = (
            self.program.binder_of.get(&node).copied(),
            transition.binder_record(),
        ) {
            if let Some(entry) = frame.get_mut(slot) {
                *entry = Some(record.checked_copy(ctx.bounds(), ctx.builder())?);
            }
        }
        if let Some(attempt) = self
            .program
            .attempts
            .get(&node)
            .filter(|_| self.weak_parallel_paths.is_empty())
        {
            if !at_node(instance) {
                return Ok(None);
            }
            let frame = super::copy_frame(&frame, ctx)?;
            let verdict = if let Some(constraint) = attempt.constraint {
                self.evaluate(constraint, frame, &state.model, ctx)?
            } else {
                self.evaluate_package_control(node, frame, &state.model, ctx)?
                    .unwrap_or(ClauseEvaluationVerdict::True)
            };
            if !matches!(verdict, ClauseEvaluationVerdict::True) {
                return Ok(None);
            }
        }
        for clause in clauses {
            let ends = super::copy_frame(&frame, ctx)?;
            let [first, second] = self.related_values(&clause.ends, ends, &state.model, ctx)?;
            let (Ok(Value::Reference(source)), Ok(Value::Reference(target))) = (first, second)
            else {
                return Ok(Some(clause.alias.to_owned()));
            };
            let holds = state.model.state().extents.iter().any(|extent| {
                extent.relationship == clause.relationship
                    && extent
                        .instances
                        .iter()
                        .any(|instance| instance.source == source && instance.target == target)
            });
            if !holds {
                return Ok(Some(clause.alias.to_owned()));
            }
        }
        Ok(None)
    }

    /// ST-2: for a domain `event` or `commit` node, one step per record of
    /// its type that satisfies its constraint; the binder is bound and the
    /// model state is unchanged.
    #[allow(
        clippy::too_many_arguments,
        reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
    )]
    #[implements("FR-1048-AC-1", "FR-1048-AC-2")]
    #[implements("FR-731-AC-3")]
    fn event(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        after: Cursor,
        accesses: &StateWeakAccesses,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let record = self
            .program
            .events
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("an-event-node-is-an-event"))?;
        let text = self.program.text(node)?.to_owned();
        let instance = Self::instance(state, ordinal)?;
        let effect_occurrence = self.program.effects.contains_key(&node).then(|| {
            let occurrence = instance
                .effect_ordinals
                .get(&(node, path.clone()))
                .copied()
                .unwrap_or(0);
            (
                occurrence,
                super::BusinessEffectOccurrence::new(
                    ordinal,
                    text.clone(),
                    path.clone(),
                    occurrence,
                ),
            )
        });
        // ST-2: an `effect` is enabled only while its attempt's binder is
        // bound in its thread's environment.
        if let Some(attempt) = self.program.effects.get(&node) {
            if instance.entry(*attempt, path).is_none() {
                return Ok(());
            }
        }
        let locations = accesses.reader_locations(&text);
        let mut observations = vec![(
            self.memory
                .observe(&state.memory, path, &state.model)
                .into_owned(),
            state.model.clone(),
            state.memory.clone(),
            Vec::<(Location, ReadChoice)>::new(),
            Vec::<AccessRecord>::new(),
            None,
        )];
        for location in locations {
            let cell = accesses
                .cell(&location)
                .ok_or_else(|| ProtocolRefusal::fault("a-reader-location-has-a-cell"))?;
            let shared = SharedCell {
                location: &location,
                cell,
                non_atomic: self.non_atomic.contains(&location),
            };
            let mut expanded = Vec::new();
            for (observed, _committed, component, choices, records, race) in observations {
                let reads = self.memory.reads(&component, path, &observed, &shared);
                if reads.is_empty() {
                    let access = Access {
                        class: AccessClass::Load,
                        ordering: Some(AccessOrdering::Relaxed),
                        shared: Some(shared),
                    };
                    for chosen in self.memory.write(
                        &component,
                        path,
                        &access,
                        None,
                        &state.model,
                        observed.clone(),
                    ) {
                        let Written::Applied(next_model, next_component) = chosen.written else {
                            continue;
                        };
                        let mut records = records.clone();
                        records.push(AccessRecord {
                            thread: path.clone(),
                            location: location.clone(),
                            reads: true,
                            writes: false,
                            ordering: Some(AccessOrdering::Relaxed),
                        });
                        expanded.push((
                            observed.clone(),
                            *next_model,
                            next_component,
                            choices.clone(),
                            records,
                            chosen.race.or(race.clone()),
                        ));
                    }
                    continue;
                }
                for read in reads {
                    let value = read
                        .observed
                        .cell(cell)
                        .map(|value| value.checked_copy(ctx.bounds(), ctx.builder()))
                        .transpose()?;
                    let access = Access {
                        class: AccessClass::Load,
                        ordering: Some(AccessOrdering::Relaxed),
                        shared: Some(shared),
                    };
                    for chosen in self.memory.write(
                        &component,
                        path,
                        &access,
                        Some(read.choice),
                        &state.model,
                        read.observed.into_owned(),
                    ) {
                        let Written::Applied(committed, next_component) = chosen.written else {
                            continue;
                        };
                        let mut observed = (*committed).clone();
                        let copied = value
                            .as_ref()
                            .map(|value| value.checked_copy(ctx.bounds(), ctx.builder()))
                            .transpose()?;
                        observed.set_cell(cell, copied);
                        let mut choices = choices.clone();
                        choices.push((location.clone(), read.choice));
                        let mut records = records.clone();
                        records.push(AccessRecord {
                            thread: path.clone(),
                            location: location.clone(),
                            reads: true,
                            writes: false,
                            ordering: Some(AccessOrdering::Relaxed),
                        });
                        expanded.push((
                            observed,
                            *committed,
                            next_component,
                            choices,
                            records,
                            chosen.race.or(race.clone()),
                        ));
                    }
                }
            }
            observations = expanded;
        }
        for (observed, committed, component, choices, records, race) in observations {
            let values = self
                .model
                .values_of(&record.record_type, &observed, &mut gathered.budget, ctx)?
                .ok_or_else(|| ProtocolRefusal::fault("an-event-type-is-bounded"))?;
            for value in values {
                if !self.admits(
                    Reader {
                        instance,
                        path,
                        node,
                    },
                    record.constraint,
                    record.slot,
                    &value,
                    &observed,
                    &mut gathered.findings,
                    ctx,
                )? {
                    continue;
                }
                if !self.related_admits(
                    instance,
                    path,
                    node,
                    Some(record.slot),
                    Some(&value),
                    &observed,
                    gathered,
                    ctx,
                )? {
                    continue;
                }
                let value = StorageBox::admitted(value, ctx.bounds(), ctx.builder())?;
                let enc = value_enc(&value, self.model.typing());
                let mut next = state.clone();
                next.model = committed.clone();
                next.memory = component.clone();
                let target = Self::instance_mut(&mut next, ordinal)?;
                if let Some((occurrence, _)) = &effect_occurrence {
                    let following = occurrence.checked_add(1).ok_or_else(|| {
                        ProtocolRefusal::fault("a-business-effect-ordinal-does-not-overflow")
                    })?;
                    target
                        .effect_ordinals
                        .insert((node, path.clone()), following);
                }
                Self::bind(
                    target,
                    node,
                    path,
                    Bound {
                        value: Some(value.clone()),
                        enc: enc.clone(),
                    },
                );
                if self.fold(&mut next, ordinal, path, node, &mut gathered.findings, ctx)?
                    && self.place(&mut next, ordinal, path, after, &mut gathered.findings, ctx)?
                {
                    self.normalize(&mut next, ordinal)?;
                    let mut transition = ProtocolTransition::record(
                        StepKind::Event,
                        path.clone(),
                        text.clone(),
                        enc,
                        value,
                    );
                    for record in records.clone() {
                        self.carry_after(&mut next, &record);
                        transition = transition.accessing(record);
                    }
                    for (location, choice) in choices.clone() {
                        let cell = accesses.cell(&location).ok_or_else(|| {
                            ProtocolRefusal::fault("a-reader-location-has-a-cell")
                        })?;
                        let limits = filament_canonical::Limits::new(u64::MAX);
                        transition = transition.observing_visibility(VisibilityRead {
                            thread: filament_canonical::to_vec(path, limits).map_err(|_| {
                                ProtocolRefusal::fault("a-visibility-thread-encodes")
                            })?,
                            location: filament_canonical::to_vec(
                                &super::access::location_enc(&location, Some(cell)),
                                limits,
                            )
                            .map_err(|_| ProtocolRefusal::fault("a-visibility-location-encodes"))?,
                            fresh: choice.depth == 0,
                        });
                    }
                    transition = transition.racing(race.clone());
                    let transition = match effect_occurrence.as_ref() {
                        Some((_, key)) => transition.identifying_business_effect(key.clone()),
                        None => transition,
                    };
                    gathered.successors.push((transition, next));
                }
            }
        }
        Ok(())
    }

    /// SE-5: the `fence` at `node`, whose identity names its ordering (TS-2),
    /// moves its thread past the node and changes no model state; its memory model's fence rule, the gate, is
    /// its only enabling condition.
    fn fence(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        after: Cursor,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let text = self.program.text(node)?.to_owned();
        let ordering = self.program.fence_ordering(node)?;
        let mut next = state.clone();
        // SE-5: the memory model's fence rule; a fence it disables is no
        // step.
        let Some(memory) = self.memory.fence(&state.memory, path, ordering) else {
            return Ok(());
        };
        next.memory = memory;
        if self.place(&mut next, ordinal, path, after, &mut gathered.findings, ctx)? {
            self.normalize(&mut next, ordinal)?;
            gathered.successors.push((
                ProtocolTransition::fence(path.clone(), text, ordering),
                next,
            ));
        }
        Ok(())
    }

    pub(super) fn gate(
        &self,
        state: &ProtocolState<M>,
        path: &ThreadPath,
        step: GatedStep,
    ) -> bool {
        self.memory.gate(&state.memory, path, step)
    }

    pub(super) fn instance_mut(
        state: &mut ProtocolState<M>,
        ordinal: u64,
    ) -> Result<&mut Instance, ProtocolRefusal> {
        state
            .instances
            .get_mut(&ordinal)
            .ok_or_else(|| ProtocolRefusal::fault("a-stepped-instance-is-live"))
    }

    pub(super) fn instance(
        state: &ProtocolState<M>,
        ordinal: u64,
    ) -> Result<&Instance, ProtocolRefusal> {
        state
            .instances
            .get(&ordinal)
            .ok_or_else(|| ProtocolRefusal::fault("a-stepped-instance-is-live"))
    }

    /// ST-6: `path` forks the parallel instance of `node` with the smallest
    /// ordinal no live sibling holds (PS-2), one `running` branch thread per
    /// branch, each with a copy of `path`'s binder environment (PS-5) and
    /// settled from its body's start; the owner rests at the join. A reused
    /// ordinal reuses only paths no live thread extends, whose environments
    /// and counters left the state with their threads.
    fn fork(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let join = self
            .program
            .joins
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-fork-has-a-join"))?;
        let text = self.program.text(node)?.to_owned();
        let mut next = state.clone();
        let instance = Self::instance_mut(&mut next, ordinal)?;
        let free = Self::free_ordinal(instance, path, node, &text, join)?;
        let owner = ParallelKey {
            parent: path.clone(),
            node,
            ordinal: free,
        };
        let branches: Vec<(ThreadPath, &String, ProtocolNodeId)> = join
            .branches
            .iter()
            .map(|(label, body)| (path.child(&text, label, free), label, *body))
            .collect();
        let inherited: Vec<(ProtocolNodeId, Bound)> = instance
            .environment(path)
            .map(|(bound_node, bound)| (bound_node, bound.clone()))
            .collect();
        let mut dispositions = std::collections::BTreeMap::new();
        let mut children = Vec::with_capacity(branches.len());
        for (child, label, body) in &branches {
            for (bound_node, bound) in &inherited {
                Self::bind(instance, *bound_node, child, bound.clone());
            }
            let rest =
                match self.settle(instance, child, Cursor::Enter(*body), &state.model, ctx)? {
                    Settled::Rest(rest) => rest,
                    Settled::Undecided(finding) => {
                        gathered.findings.push(*finding);
                        return Ok(());
                    }
                };
            let disposition = if rest == Rest::End {
                ProtocolThreadDisposition::Completed
            } else {
                ProtocolThreadDisposition::Running
            };
            instance.threads.insert(
                child.clone(),
                Thread {
                    rest,
                    disposition,
                    owner: Some((owner.clone(), (*label).clone())),
                    pending_access: None,
                },
            );
            dispositions.insert((*label).clone(), disposition);
            children.push(child.clone());
        }
        instance.parallels.insert(
            owner,
            Parallel {
                settled: false,
                dispositions,
            },
        );
        if let Some(thread) = instance.threads.get_mut(path) {
            thread.rest = Rest::Join(node);
        }
        // `new` resolved a model for every `parallel`, so a missing one is
        // a broken invariant, never a silent `sc`.
        let model = self
            .governing
            .get(&node)
            .copied()
            .ok_or_else(|| ProtocolRefusal::fault("a-forked-parallel-has-a-model"))?;
        let cells: Vec<SharedCell<'_>> = self
            .potential
            .shared()
            .iter()
            .filter_map(|location| {
                Some(SharedCell {
                    location,
                    cell: self.potential.cell(location)?,
                    non_atomic: self.non_atomic.contains(location),
                })
            })
            .collect();
        next.memory = self
            .memory
            .split(&next.memory, path, &children, model, &cells, &next.model);
        self.normalize(&mut next, ordinal)?;
        gathered.successors.push((
            ProtocolTransition::fork(path.clone(), text).forking(children),
            next,
        ));
        Ok(())
    }

    /// The ordinal of the parallel instance `path`'s fork of `node`, whose
    /// static declaration path is `text`, creates in `instance` (PS-2): the
    /// smallest no live sibling holds. A fork holds its ordinal while its
    /// parallel instance is live and, after that, while any live thread's
    /// path extends one of the instance's branch paths.
    pub(super) fn free_ordinal(
        instance: &Instance,
        path: &ThreadPath,
        node: ProtocolNodeId,
        text: &str,
        join: &Join,
    ) -> Result<u64, ProtocolRefusal> {
        (0u64..)
            .find(|candidate| {
                !instance.parallels.contains_key(&ParallelKey {
                    parent: path.clone(),
                    node,
                    ordinal: *candidate,
                }) && !join.branches.iter().any(|(label, _)| {
                    let branch = path.child(text, label, *candidate);
                    instance
                        .threads
                        .keys()
                        .any(|thread| branch.is_prefix_of(thread))
                })
            })
            .ok_or_else(|| ProtocolRefusal::fault("an-ordinal-is-free"))
    }

    /// The parallel instance `path` waits at the join of `node` for: the one
    /// it forked and has not yet joined.
    pub(super) fn joined_instance<'i>(
        instance: &'i Instance,
        path: &ThreadPath,
        node: ProtocolNodeId,
    ) -> Option<(&'i ParallelKey, &'i Parallel)> {
        instance
            .parallels
            .iter()
            .find(|(key, parallel)| key.parent == *path && key.node == node && !parallel.settled)
    }

    /// ST-7's enabledness: the join policy holds over the dispositions of
    /// the labels it awaits, a branch counting once `completed`.
    #[implements("FR-206-AC-11", "FR-226-AC-13")]
    #[implements("FR-941-AC-16")]
    fn join_enabled(
        &self,
        instance: &Instance,
        path: &ThreadPath,
        node: ProtocolNodeId,
        findings: &mut Vec<ModelFinding>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionStop> {
        let join = self
            .program
            .joins
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-join-is-a-parallel"))?;
        let Some((_, parallel)) = Self::joined_instance(instance, path, node) else {
            return Err(ProtocolRefusal::fault("a-waiting-join-has-its-instance").into());
        };
        let is_completed = |label: &String| {
            parallel.dispositions.get(label) == Some(&ProtocolThreadDisposition::Completed)
        };
        if let CheckedJoinPolicy::Predicate { function } = &join.policy {
            // The function receives one Boolean per distinct joined label, in
            // ascending UTF-8 byte order whatever order the join lists them.
            let labels: BTreeSet<&String> = join.joined.iter().collect();
            let arguments = labels
                .into_iter()
                .map(|label| Value::Boolean(is_completed(label)))
                .collect();
            let evaluation = self
                .evaluator
                .evaluate_join_predicate(function, arguments, &mut *ctx)
                .map_err(|_| ProtocolRefusal::fault("a-join-predicate-evaluates"))?;
            return match super::evaluation_verdict(&self.model, evaluation)? {
                ClauseEvaluationVerdict::True => Ok(true),
                ClauseEvaluationVerdict::False => Ok(false),
                ClauseEvaluationVerdict::Undecided(ClauseOutcome::KernelStopped(stop)) => {
                    Err(ExpansionStop::from_stop(stop))
                }
                ClauseEvaluationVerdict::Undecided(outcome) => {
                    findings.push(undetermined(self.program.text(node)?, outcome));
                    Ok(false)
                }
            };
        }
        let completed = join
            .joined
            .iter()
            .filter(|label| is_completed(label))
            .count();
        Ok(policy_holds(&join.policy, join.joined.len(), completed)?)
    }

    /// ST-7: the instance is settled; under `outstanding cancel` every
    /// branch thread still `running` is `cancelled`, together with every
    /// thread at or below it, and every parallel instance those threads
    /// forked is settled with it; under policy `all` the owner's binder
    /// environment gains the entries in each joined branch's `Out` (PS-5);
    /// the owner settles past the join.
    fn join(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let join = self
            .program
            .joins
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-join-is-a-parallel"))?;
        let text = self.program.text(node)?.to_owned();
        let mut next = state.clone();
        let instance = Self::instance_mut(&mut next, ordinal)?;
        let key = Self::joined_instance(instance, path, node)
            .map(|(key, _)| key.clone())
            .ok_or_else(|| ProtocolRefusal::fault("a-waiting-join-has-its-instance"))?;
        let branches: Vec<ThreadPath> = join
            .branches
            .iter()
            .map(|(label, _)| path.child(&text, label, key.ordinal))
            .collect();
        if join.outstanding == Some(CheckedOutstanding::Cancel) {
            let cancelled: Vec<&ThreadPath> = branches
                .iter()
                .filter(|branch| {
                    instance.threads.get(*branch).is_some_and(|thread| {
                        thread.disposition == ProtocolThreadDisposition::Running
                    })
                })
                .collect();
            let within =
                |thread: &ThreadPath| cancelled.iter().any(|branch| branch.is_prefix_of(thread));
            for (thread_path, thread) in &mut instance.threads {
                if within(thread_path) && thread.disposition == ProtocolThreadDisposition::Running {
                    thread.disposition = ProtocolThreadDisposition::Cancelled;
                }
            }
            for (inner, parallel) in &mut instance.parallels {
                if within(&inner.parent) {
                    parallel.settled = true;
                }
            }
        }
        if let Some(parallel) = instance.parallels.get_mut(&key) {
            parallel.settled = true;
        }
        if join.policy == CheckedJoinPolicy::All {
            let mut joined = Vec::new();
            for (label, body) in &join.branches {
                if !join.joined.contains(label) {
                    continue;
                }
                let branch = path.child(&text, label, key.ordinal);
                for (bound_node, bound) in instance.environment(&branch) {
                    // The entries of the branch's `Out`: bound by the branch
                    // or below it after the fork, and escaping it.
                    if self.program.escapes(*body, bound_node)? {
                        joined.push((bound_node, bound.clone()));
                    }
                }
            }
            for (bound_node, bound) in joined {
                Self::bind(instance, bound_node, path, bound);
            }
        }
        next.memory = self.memory.merge(&next.memory, path, &branches);
        if self.place(
            &mut next,
            ordinal,
            path,
            Cursor::Exit(node),
            &mut gathered.findings,
            ctx,
        )? {
            self.normalize(&mut next, ordinal)?;
            gathered
                .successors
                .push((ProtocolTransition::join(path.clone(), text), next));
        }
        Ok(())
    }

    /// The attempt `node`'s operation, as FR-120's application function
    /// takes it.
    fn operation(&self, node: ProtocolNodeId) -> Result<OperationRef<'_>, ProtocolRefusal> {
        let attempt = self
            .program
            .attempts
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("an-attempt-node-is-an-attempt"))?;
        Ok(OperationRef {
            declaring: attempt.declaring.clone(),
            name: &attempt.operation,
            receiver: attempt.receiver.clone(),
        })
    }

    /// FR-206: emit each checked call as a typed recommendation while
    /// keeping the model component untouched.
    #[implements("FR-1048-AC-1")]
    #[implements("FR-731-AC-3")]
    fn recommend(
        &self,
        state: &ProtocolState<M>,
        step: ThreadStep<'_>,
        after: Cursor,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let recommendation = self
            .program
            .recommendations
            .get(&step.node)
            .ok_or_else(|| ProtocolRefusal::fault("a-recommend-node-has-a-call"))?;
        let operation = OperationRef {
            declaring: recommendation.declaring.clone(),
            name: &recommendation.operation,
            receiver: recommendation.receiver.clone(),
        };
        let select = |clause| recommendation.contracts.contains(&clause);
        let observed = self.memory.observe(&state.memory, step.path, &state.model);
        let applications = self.model.recommend_operation(
            &observed,
            &operation,
            &select,
            &mut gathered.budget,
            ctx,
        )?;
        gathered
            .findings
            .extend(applications.findings.iter().cloned());
        if applications.applications.is_empty() {
            return Ok(());
        }
        let instance = Self::instance(state, step.ordinal)?;
        let frame = self.frame(instance, step.path, step.node, ctx)?;
        let constraint = if let Some(constraint) = recommendation.constraint {
            self.evaluate(constraint, frame, &observed, ctx)?
        } else {
            self.evaluate_package_control(step.node, frame, &observed, ctx)?
                .unwrap_or(ClauseEvaluationVerdict::True)
        };
        match constraint {
            ClauseEvaluationVerdict::True => {}
            ClauseEvaluationVerdict::False => return Ok(()),
            ClauseEvaluationVerdict::Undecided(outcome) => {
                gathered
                    .findings
                    .push(undetermined(self.program.text(step.node)?, outcome));
                return Ok(());
            }
        }
        if !self.related_admits(
            instance, step.path, step.node, None, None, &observed, gathered, ctx,
        )? {
            return Ok(());
        }
        let text = self.program.text(step.node)?.to_owned();
        for application in applications.applications {
            let mut next = state.clone();
            if self.place(
                &mut next,
                step.ordinal,
                step.path,
                after,
                &mut gathered.findings,
                ctx,
            )? {
                self.normalize(&mut next, step.ordinal)?;
                gathered.successors.push((
                    ProtocolTransition::recommended(
                        step.path.clone(),
                        text.clone(),
                        recommendation.role.clone(),
                        application.operation,
                        reference_enc(&application.receiver),
                        application
                            .arguments
                            .iter()
                            .map(|value| value_enc(value, self.model.typing()))
                            .collect(),
                    ),
                    next,
                ));
            }
        }
        Ok(())
    }

    /// ST-1: one step per FR-120 application of `node`'s operation (every
    /// receiver and argument vector) and post-state, over the clauses its
    /// `contracts` select and the thread's observation, whose binder
    /// constraint holds; the delta is written through the memory model.
    #[implements("FR-731-AC-3")]
    fn attempt(
        &self,
        state: &ProtocolState<M>,
        step: ThreadStep<'_>,
        after: Cursor,
        accesses: &StateWeakAccesses,
        identities: &ObservedIdentities<'_>,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let ThreadStep {
            ordinal,
            path,
            node,
        } = step;
        let attempt = self
            .program
            .attempts
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("an-attempt-node-is-an-attempt"))?;
        let text = self.program.text(node)?.to_owned();
        let operation = self.operation(node)?;
        let select = |clause| attempt.contracts.contains(&clause);
        let pending = state
            .instances
            .get(&ordinal)
            .and_then(|instance| instance.threads.get(path))
            .and_then(|thread| thread.pending_access.clone());
        if let Some(pending) = &pending {
            if pending
                .locations
                .iter()
                .any(|location| !pending.reads.contains_key(location))
            {
                self.read_pending_access(
                    state, ordinal, path, node, &text, accesses, pending, gathered, ctx,
                )?;
                return Ok(());
            }
        }
        let reading = self.reading(state, ordinal, path, node, accesses);
        let mut probe_state = self
            .memory
            .observe(&state.memory, path, &state.model)
            .into_owned();
        if let Some(pending) = &pending {
            for (location, read) in &pending.reads {
                let cell = accesses
                    .cell(location)
                    .ok_or_else(|| ProtocolRefusal::fault("a-pending-location-has-a-cell"))?;
                probe_state.set_cell(cell, super::frame_value(read.value.as_ref(), ctx)?);
            }
        }
        let probe = self
            .model
            .observed_from(Cow::Owned(probe_state), identities);
        let attempt_tag = format!("{node:?}");
        let probe_applications = self.model.apply_attempt(
            &attempt_tag,
            &probe,
            &operation,
            &select,
            None,
            &mut gathered.budget,
            ctx,
        )?;
        gathered
            .findings
            .extend(probe_applications.findings.iter().cloned());
        if pending.is_none() {
            let key = ThreadAttempt {
                instance: ordinal,
                path: path.clone(),
                node,
            };
            let multi_reads: Vec<_> = probe_applications
                .successors
                .iter()
                .filter_map(|applied| {
                    let InstanceAccess::Shape { reads, writes, .. } =
                        accesses.attempt(&key)?.instance(&applied.transition)?
                    else {
                        return None;
                    };
                    (!reads.is_empty() && writes.is_empty()).then(|| PendingAccess {
                        transition: applied.transition.clone(),
                        receiver: reference_enc(&applied.receiver),
                        arguments: applied
                            .arguments
                            .iter()
                            .map(|value| value_enc(value, self.model.typing()))
                            .collect(),
                        locations: reads.clone(),
                        reads: BTreeMap::new(),
                    })
                })
                .collect();
            if !multi_reads.is_empty() {
                for pending in multi_reads {
                    self.read_pending_access(
                        state, ordinal, path, node, &text, accesses, &pending, gathered, ctx,
                    )?;
                }
                return Ok(());
            }
            let locked: Vec<_> = accesses
                .attempt(&key)
                .into_iter()
                .flat_map(|attempt| attempt.instances.iter())
                .filter(|instance| {
                    matches!(
                        &instance.access,
                        InstanceAccess::Shape { reads, writes, .. }
                            if !reads.is_empty() && !writes.is_empty()
                    )
                })
                .map(|instance| instance.transition.clone())
                .collect();
            if !locked.is_empty() {
                for candidate in locked {
                    self.locked_multi_attempt(
                        state, ordinal, path, node, after, &text, accesses, &candidate, identities,
                        gathered, ctx,
                    )?;
                }
                return Ok(());
            }
        }
        // FR-229: a load or read-modify-write of a location the memory
        // model gives several messages is enabled by its precondition over
        // each message separately.
        let reading: Vec<(&Location, Vec<(Observed<'_>, ReadChoice)>)> = reading
            .into_iter()
            .map(|(location, reads)| {
                let reads = reads
                    .into_iter()
                    .map(|read| {
                        (
                            self.model.observed_from(read.observed, identities),
                            read.choice,
                        )
                    })
                    .collect();
                (location, reads)
            })
            .collect();
        let mut read_applications = Vec::new();
        for (location, reads) in &reading {
            for (observed, choice) in reads {
                let applications = self.model.apply_attempt(
                    &attempt_tag,
                    observed,
                    &operation,
                    &select,
                    None,
                    &mut gathered.budget,
                    ctx,
                )?;
                gathered
                    .findings
                    .extend(applications.findings.iter().cloned());
                read_applications.push((*location, observed, *choice, applications));
            }
        }
        let mut observations: Vec<Observation<'_, '_>> = probe_applications
            .successors
            .iter()
            .filter(|applied| {
                pending
                    .as_ref()
                    .is_none_or(|pending| applied.transition == pending.transition)
                    && self
                        .loaded(ordinal, path, node, applied, accesses)
                        .is_none_or(|at| !reading.iter().any(|(location, _)| *location == at))
            })
            .map(|applied| Observation {
                applied,
                observed: &probe,
                read: None,
            })
            .collect();
        for (location, observed, choice, applications) in &read_applications {
            observations.extend(
                applications
                    .successors
                    .iter()
                    .filter(|applied| {
                        self.loaded(ordinal, path, node, applied, accesses) == Some(*location)
                    })
                    .map(|applied| Observation {
                        applied,
                        observed,
                        read: Some(*choice),
                    }),
            );
        }
        let instance = state
            .instances
            .get(&ordinal)
            .ok_or_else(|| ProtocolRefusal::fault("a-stepped-instance-is-live"))?;
        for Observation {
            applied,
            observed,
            read,
        } in observations
        {
            let bound = attempt
                .binds
                .and(applied.result.as_ref())
                .map(|result| self.result_binding(result, ctx))
                .transpose()?;
            if attempt.constraint.is_some()
                || self
                    .package_program
                    .as_ref()
                    .and_then(|package| package.controls.get(&node))
                    .is_some_and(|control| control.constraint.is_some())
            {
                let mut frame = self.frame(instance, path, node, ctx)?;
                if let (Some(slot), Some(bound)) = (self.program.binder_of.get(&node), &bound) {
                    if let Some(entry) = frame.get_mut(*slot) {
                        *entry = super::frame_value(bound.value.as_ref(), ctx)?;
                    }
                }
                let verdict = if let Some(constraint) = attempt.constraint {
                    self.evaluate_observed(constraint, frame, observed, ctx)?
                } else {
                    self.evaluate_package_control(node, frame, observed.state(), ctx)?
                        .unwrap_or(ClauseEvaluationVerdict::True)
                };
                match verdict {
                    ClauseEvaluationVerdict::True => {}
                    ClauseEvaluationVerdict::False => continue,
                    ClauseEvaluationVerdict::Undecided(outcome) => {
                        gathered.findings.push(undetermined(&text, outcome));
                        continue;
                    }
                }
            }
            if !self.related_admits(
                instance,
                path,
                node,
                self.program.binder_of.get(&node).copied(),
                bound.as_ref().and_then(|bound| bound.value.as_deref()),
                observed.state(),
                gathered,
                ctx,
            )? {
                continue;
            }
            // ST-1 binds every attempt binder to the record (receiver,
            // arguments, result). With no result of the binder's type the
            // binder is still bound, but S3 refuses each read of it
            // (FR-218-AC-44), so no expression reads it here; the attempt's
            // effects' ST-2 enabledness reads the record.
            let bound = bound.or_else(|| {
                self.program.binder_of.contains_key(&node).then(|| Bound {
                    value: None,
                    enc: Enc::tagged(
                        "attempt-record",
                        vec![
                            ("receiver", reference_enc(&applied.receiver)),
                            (
                                "arguments",
                                Enc::Array(
                                    applied
                                        .arguments
                                        .iter()
                                        .map(|value| value_enc(value, self.model.typing()))
                                        .collect(),
                                ),
                            ),
                        ],
                    ),
                })
            });
            let access = self.access(
                state,
                ordinal,
                path,
                node,
                applied,
                observed.state(),
                accesses,
            )?;
            let memory_access =
                self.memory_access(node, applied, observed.state(), access, accesses)?;
            let multi_writes =
                self.multi_accesses(ordinal, path, node, applied, accesses, false)?;
            let written = if multi_writes.is_empty() {
                self.memory.write(
                    &state.memory,
                    path,
                    &memory_access,
                    read,
                    &state.model,
                    applied.state.clone(),
                )
            } else {
                self.write_multi(
                    &state.memory,
                    path,
                    &multi_writes,
                    &state.model,
                    applied.state.clone(),
                )
            };
            for chosen in written {
                let mut identity = ProtocolTransition::attempt(
                    path.clone(),
                    text.clone(),
                    applied.transition.clone(),
                    reference_enc(&applied.receiver),
                    applied
                        .arguments
                        .iter()
                        .map(|value| value_enc(value, self.model.typing()))
                        .collect(),
                    bound.as_ref().and_then(|bound| bound.value.clone()),
                )
                .choosing(chosen.choice);
                if matches!(memory_access.class, AccessClass::Load | AccessClass::Rmw) {
                    if let (Some(shared), Some(read_depth)) = (
                        memory_access.shared,
                        chosen.choice.as_ref().and_then(|choice| choice.read_depth),
                    ) {
                        let limits = filament_canonical::Limits::new(u64::MAX);
                        let thread = filament_canonical::to_vec(path, limits)
                            .map_err(|_| ProtocolRefusal::fault("a-visibility-thread-encodes"))?;
                        let location = filament_canonical::to_vec(
                            &super::access::location_enc(shared.location, Some(shared.cell)),
                            limits,
                        )
                        .map_err(|_| ProtocolRefusal::fault("a-visibility-location-encodes"))?;
                        identity = identity.observing_visibility(VisibilityRead {
                            thread,
                            location,
                            fresh: read_depth == 0,
                        });
                    }
                }
                let (model, memory) = match chosen.written {
                    Written::Applied(model, memory) => (*model, memory),
                    Written::Disabled => continue,
                    Written::Cut => {
                        gathered.cut.steps.push(identity.clone());
                        gathered.cut.memory = true;
                        continue;
                    }
                };
                let mut next = state.clone();
                next.model = model;
                next.memory = memory;
                if pending.is_some() {
                    if let Some(thread) = next
                        .instances
                        .get_mut(&ordinal)
                        .and_then(|instance| instance.threads.get_mut(path))
                    {
                        thread.pending_access = None;
                    }
                }
                if let Some(shared) = memory_access.shared {
                    let record = AccessRecord {
                        thread: path.clone(),
                        location: shared.location.clone(),
                        reads: matches!(memory_access.class, AccessClass::Load | AccessClass::Rmw),
                        writes: matches!(
                            memory_access.class,
                            AccessClass::Store | AccessClass::Rmw
                        ),
                        ordering: memory_access.ordering,
                    };
                    self.carry_after(&mut next, &record);
                    identity = identity.accessing(record).racing(chosen.race);
                } else if !multi_writes.is_empty() {
                    for access in &multi_writes {
                        let Some(shared) = access.shared else {
                            continue;
                        };
                        let record = AccessRecord {
                            thread: path.clone(),
                            location: shared.location.clone(),
                            reads: false,
                            writes: true,
                            ordering: access.ordering,
                        };
                        self.carry_after(&mut next, &record);
                        identity = identity.accessing(record);
                    }
                    identity = identity.racing(chosen.race);
                }
                if let Some(bound) = bound.clone() {
                    Self::bind(Self::instance_mut(&mut next, ordinal)?, node, path, bound);
                }
                if self.fold(&mut next, ordinal, path, node, &mut gathered.findings, ctx)?
                    && self.place(&mut next, ordinal, path, after, &mut gathered.findings, ctx)?
                {
                    self.normalize(&mut next, ordinal)?;
                    gathered.successors.push((identity, next));
                }
            }
        }
        Ok(())
    }

    /// Take the next per-location load of a multi-location application and
    /// retain its value in the thread state until the apply step (FR-902).
    #[allow(
        clippy::too_many_arguments,
        reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
    )]
    fn read_pending_access(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        text: &str,
        accesses: &StateWeakAccesses,
        pending: &super::PendingAccess,
        gathered: &mut Gathered<M>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let Some(location) = pending
            .locations
            .iter()
            .find(|location| !pending.reads.contains_key(*location))
        else {
            return Ok(());
        };
        let key = ThreadAttempt {
            instance: ordinal,
            path: path.clone(),
            node,
        };
        let ordering = accesses
            .attempt(&key)
            .map(|attempt| attempt.ordering)
            .ok_or_else(|| ProtocolRefusal::fault("a-pending-access-has-a-weak-attempt"))?;
        let cell = accesses
            .cell(location)
            .ok_or_else(|| ProtocolRefusal::fault("a-pending-location-has-a-cell"))?;
        let shared = SharedCell {
            location,
            cell,
            non_atomic: self.non_atomic.contains(location),
        };
        let reads = self
            .memory
            .reads(&state.memory, path, &state.model, &shared);
        for read in reads {
            let value = read
                .observed
                .cell(cell)
                .map(|value| value.checked_copy(ctx.bounds(), ctx.builder()))
                .transpose()?
                .map(|value| StorageBox::admitted(value, ctx.bounds(), ctx.builder()))
                .transpose()?;
            let encoded = value
                .as_ref()
                .map(|value| {
                    value_enc(value, self.model.typing())
                        .canonical_text(filament_canonical::Limits::new(u64::MAX))
                })
                .transpose()
                .map_err(|_| ProtocolRefusal::fault("a-pending-access-value-encodes"))?;
            let access = Access {
                class: AccessClass::Load,
                ordering: effective_ordering(AccessClass::Load, ordering),
                shared: Some(shared),
            };
            let written = self.memory.write(
                &state.memory,
                path,
                &access,
                Some(read.choice),
                &state.model,
                read.observed.into_owned(),
            );
            for chosen in written {
                let (model, memory) = match chosen.written {
                    Written::Applied(model, memory) => (*model, memory),
                    Written::Disabled => continue,
                    Written::Cut => {
                        gathered.cut.steps.push(ProtocolTransition::control(
                            StepKind::Attempt,
                            path.clone(),
                            text.to_owned(),
                        ));
                        gathered.cut.memory = true;
                        continue;
                    }
                };
                let mut next = state.clone();
                next.model = model;
                next.memory = memory;
                let mut continued = pending.clone();
                continued.reads.insert(
                    location.clone(),
                    super::PendingRead {
                        value: value.clone(),
                        key: encoded.clone(),
                        choice: read.choice,
                    },
                );
                if let Some(thread) = next
                    .instances
                    .get_mut(&ordinal)
                    .and_then(|instance| instance.threads.get_mut(path))
                {
                    thread.pending_access = Some(continued);
                }
                let record = AccessRecord {
                    thread: path.clone(),
                    location: location.clone(),
                    reads: true,
                    writes: false,
                    ordering,
                };
                self.carry_after(&mut next, &record);
                let mut identity = ProtocolTransition::attempt(
                    path.clone(),
                    text.to_owned(),
                    pending.transition.clone(),
                    pending.receiver.clone(),
                    pending.arguments.clone(),
                    None,
                )
                .choosing(chosen.choice);
                if let Some(read_depth) =
                    chosen.choice.as_ref().and_then(|choice| choice.read_depth)
                {
                    let limits = filament_canonical::Limits::new(u64::MAX);
                    let thread = filament_canonical::to_vec(path, limits)
                        .map_err(|_| ProtocolRefusal::fault("a-visibility-thread-encodes"))?;
                    let location_bytes = filament_canonical::to_vec(
                        &super::access::location_enc(location, Some(cell)),
                        limits,
                    )
                    .map_err(|_| ProtocolRefusal::fault("a-visibility-location-encodes"))?;
                    identity = identity.observing_visibility(VisibilityRead {
                        thread,
                        location: location_bytes,
                        fresh: read_depth == 0,
                    });
                }
                gathered
                    .successors
                    .push((identity.accessing(record).racing(chosen.race), next));
            }
        }
        Ok(())
    }

    /// Evaluate a multi-location read-modify-write from the latest value of
    /// each location and commit all of its updates in one locked step.
    #[allow(clippy::too_many_arguments)]
    fn locked_multi_attempt(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        after: Cursor,
        text: &str,
        accesses: &StateWeakAccesses,
        candidate: &ModelTransition,
        identities: &ObservedIdentities<'_>,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let key = ThreadAttempt {
            instance: ordinal,
            path: path.clone(),
            node,
        };
        let Some(weak) = accesses.attempt(&key) else {
            return Ok(());
        };
        let Some(InstanceAccess::Shape { reads, writes, .. }) = weak.instance(candidate) else {
            return Ok(());
        };
        let mut observation = self
            .memory
            .observe(&state.memory, path, &state.model)
            .into_owned();
        for location in reads {
            let cell = accesses
                .cell(location)
                .ok_or_else(|| ProtocolRefusal::fault("a-shared-location-has-a-cell"))?;
            let shared = SharedCell {
                location,
                cell,
                non_atomic: self.non_atomic.contains(location),
            };
            let latest = self
                .memory
                .reads(&state.memory, path, &state.model, &shared)
                .into_iter()
                .find(|read| read.choice.depth == 0);
            let Some(latest) = latest else {
                return Ok(());
            };
            let latest = latest
                .observed
                .cell(cell)
                .map(|value| value.checked_copy(ctx.bounds(), ctx.builder()))
                .transpose()?;
            observation.set_cell(cell, latest);
        }
        let observed = self
            .model
            .observed_from(Cow::Owned(observation), identities);
        let attempt = self
            .program
            .attempts
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("an-attempt-node-is-an-attempt"))?;
        let operation = self.operation(node)?;
        let select = |clause| attempt.contracts.contains(&clause);
        let applications = self.model.apply_attempt(
            &format!("{node:?}"),
            &observed,
            &operation,
            &select,
            None,
            &mut gathered.budget,
            ctx,
        )?;
        gathered
            .findings
            .extend(applications.findings.iter().cloned());
        let instance = state
            .instances
            .get(&ordinal)
            .ok_or_else(|| ProtocolRefusal::fault("a-stepped-instance-is-live"))?;
        for applied in applications
            .successors
            .iter()
            .filter(|applied| &applied.transition == candidate)
        {
            if attempt.constraint.is_some()
                || self
                    .package_program
                    .as_ref()
                    .and_then(|package| package.controls.get(&node))
                    .is_some_and(|control| control.constraint.is_some())
            {
                let mut frame = self.frame(instance, path, node, ctx)?;
                if let (Some(slot), Some(result)) = (
                    self.program.binder_of.get(&node),
                    attempt.binds.and(applied.result.as_ref()),
                ) {
                    if let Some(entry) = frame.get_mut(*slot) {
                        *entry = Some(result.checked_copy(ctx.bounds(), ctx.builder())?);
                    }
                }
                let verdict = if let Some(constraint) = attempt.constraint {
                    self.evaluate_observed(constraint, frame, &observed, ctx)?
                } else {
                    self.evaluate_package_control(node, frame, observed.state(), ctx)?
                        .unwrap_or(ClauseEvaluationVerdict::True)
                };
                match verdict {
                    ClauseEvaluationVerdict::True => {}
                    ClauseEvaluationVerdict::False => continue,
                    ClauseEvaluationVerdict::Undecided(outcome) => {
                        gathered.findings.push(undetermined(text, outcome));
                        continue;
                    }
                }
            }
            let locked_accesses =
                self.multi_accesses(ordinal, path, node, applied, accesses, true)?;
            let written = self.write_multi(
                &state.memory,
                path,
                &locked_accesses,
                &state.model,
                applied.state.clone(),
            );
            for chosen in written {
                let mut identity = ProtocolTransition::attempt(
                    path.clone(),
                    text.to_owned(),
                    applied.transition.clone(),
                    reference_enc(&applied.receiver),
                    applied
                        .arguments
                        .iter()
                        .map(|value| value_enc(value, self.model.typing()))
                        .collect(),
                    attempt
                        .binds
                        .and(applied.result.as_ref())
                        .map(|result| super::retained_copy(result, ctx))
                        .transpose()?,
                )
                .choosing(chosen.choice);
                for location in reads {
                    let cell = accesses
                        .cell(location)
                        .ok_or_else(|| ProtocolRefusal::fault("a-shared-location-has-a-cell"))?;
                    let limits = filament_canonical::Limits::new(u64::MAX);
                    identity = identity.observing_visibility(VisibilityRead {
                        thread: filament_canonical::to_vec(path, limits)
                            .map_err(|_| ProtocolRefusal::fault("a-visibility-thread-encodes"))?,
                        location: filament_canonical::to_vec(
                            &super::access::location_enc(location, Some(cell)),
                            limits,
                        )
                        .map_err(|_| ProtocolRefusal::fault("a-visibility-location-encodes"))?,
                        fresh: true,
                    });
                }
                let (model, memory) = match chosen.written {
                    Written::Applied(model, memory) => (*model, memory),
                    Written::Disabled => continue,
                    Written::Cut => {
                        gathered.cut.steps.push(identity.clone());
                        gathered.cut.memory = true;
                        continue;
                    }
                };
                let mut next = state.clone();
                next.model = model;
                next.memory = memory;
                for access in &locked_accesses {
                    let Some(shared) = access.shared else {
                        continue;
                    };
                    let record = AccessRecord {
                        thread: path.clone(),
                        location: shared.location.clone(),
                        reads: reads.contains(shared.location),
                        writes: writes.contains(shared.location),
                        ordering: access.ordering,
                    };
                    self.carry_after(&mut next, &record);
                    identity = identity.accessing(record);
                }
                identity = identity.racing(chosen.race);
                let bound = attempt
                    .binds
                    .and(applied.result.as_ref())
                    .map(|result| self.result_binding(result, ctx))
                    .transpose()?
                    .or_else(|| {
                        self.program.effected(node).then(|| Bound {
                            value: None,
                            enc: Enc::tagged(
                                "attempt-record",
                                vec![
                                    ("receiver", reference_enc(&applied.receiver)),
                                    (
                                        "arguments",
                                        Enc::Array(
                                            applied
                                                .arguments
                                                .iter()
                                                .map(|value| value_enc(value, self.model.typing()))
                                                .collect(),
                                        ),
                                    ),
                                ],
                            ),
                        })
                    });
                if let Some(bound) = bound {
                    Self::bind(Self::instance_mut(&mut next, ordinal)?, node, path, bound);
                }
                if self.fold(&mut next, ordinal, path, node, &mut gathered.findings, ctx)?
                    && self.place(&mut next, ordinal, path, after, &mut gathered.findings, ctx)?
                {
                    self.normalize(&mut next, ordinal)?;
                    gathered.successors.push((identity, next));
                }
            }
        }
        Ok(())
    }

    /// The shared single-location store steps of a multi-location write, in
    /// their canonical footprint order.
    fn multi_accesses<'a>(
        &'a self,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        applied: &Applied,
        accesses: &'a StateWeakAccesses,
        locked: bool,
    ) -> Result<Vec<Access<'a>>, ProtocolRefusal> {
        let key = ThreadAttempt {
            instance: ordinal,
            path: path.clone(),
            node,
        };
        let Some(weak) = accesses.attempt(&key) else {
            return Ok(Vec::new());
        };
        let Some(InstanceAccess::Shape { writes, reads, .. }) = weak.instance(&applied.transition)
        else {
            return Ok(Vec::new());
        };
        if writes.is_empty() {
            return Ok(Vec::new());
        }
        let locations: BTreeSet<_> = reads.iter().chain(writes).collect();
        let mut accesses: Vec<_> = locations
            .into_iter()
            .map(|location| {
                let cell = accesses
                    .cell(location)
                    .ok_or_else(|| ProtocolRefusal::fault("a-shared-location-has-a-cell"))?;
                let access_kind = match (reads.contains(location), writes.contains(location)) {
                    (true, true) => AccessClass::Rmw,
                    (true, false) => AccessClass::Load,
                    (false, true) => AccessClass::Store,
                    (false, false) => AccessClass::Local,
                };
                let class = if locked
                    && self.memory.models().contains(&MemoryModelName::Tso)
                    && access_kind == AccessClass::Store
                {
                    AccessClass::Rmw
                } else {
                    access_kind
                };
                Ok::<_, ProtocolRefusal>(Access {
                    class,
                    ordering: if locked && weak.ordering.is_none() {
                        Some(AccessOrdering::AcqRel)
                    } else {
                        effective_ordering(access_kind, weak.ordering)
                    },
                    shared: Some(SharedCell {
                        location,
                        cell,
                        non_atomic: self.non_atomic.contains(location),
                    }),
                })
            })
            .collect::<Result<_, _>>()?;
        if self.memory.models().contains(&MemoryModelName::Tso) {
            accesses.sort_by_key(|access| access.class != AccessClass::Rmw);
        }
        Ok(accesses)
    }

    /// Apply a multi-location store's per-location memory writes as one
    /// protocol apply step. Memory state is threaded through the canonical
    /// location order, so RA views include preceding stores.
    fn write_multi(
        &self,
        component: &M::Component,
        thread: &ThreadPath,
        accesses: &[Access<'_>],
        pre: &ModelSimState,
        post: ModelSimState,
    ) -> Vec<Chosen<M::Component>> {
        let mut partial = vec![(post.clone(), component.clone(), None, None)];
        for access in accesses {
            let mut next = Vec::new();
            for (model, memory, previous_choice, previous_race) in partial {
                let read = matches!(access.class, AccessClass::Load | AccessClass::Rmw)
                    .then_some(ReadChoice { depth: 0 });
                for chosen in self
                    .memory
                    .write(&memory, thread, access, read, pre, model.clone())
                {
                    match chosen.written {
                        Written::Applied(model, memory) => next.push((
                            *model,
                            memory,
                            chosen.choice.or(previous_choice),
                            chosen.race.or(previous_race.clone()),
                        )),
                        Written::Disabled => {
                            return Chosen::only(Written::Disabled);
                        }
                        Written::Cut => return Chosen::only(Written::Cut),
                    }
                }
            }
            partial = next;
        }
        partial
            .into_iter()
            .map(|(model, memory, choice, race)| Chosen {
                choice,
                written: Written::Applied(Box::new(model), memory),
                race,
            })
            .collect()
    }

    /// Route an enabled application through memory backing reserved by its
    /// potential footprint, while keeping EN-1 classification tied to the
    /// enabled footprints in `accesses`. A currently local application can
    /// still need the reserved message/store-buffer representation so that a
    /// later enabled application can observe it.
    #[implements("FR-229-AC-3", "FR-220-AC-14")]
    fn memory_access<'a>(
        &'a self,
        node: ProtocolNodeId,
        applied: &Applied,
        observed: &ModelSimState,
        classified: Access<'a>,
        accesses: &StateWeakAccesses,
    ) -> Result<Access<'a>, ProtocolRefusal> {
        if classified.shared.is_some() {
            return Ok(classified);
        }
        let Some(potential) = self.potential.of(node) else {
            return Ok(classified);
        };
        let Some(instance) = potential.instance(&applied.transition) else {
            return Ok(classified);
        };
        let super::access::InstanceAccess::Access {
            class: class @ (AccessClass::Load | AccessClass::Store | AccessClass::Rmw),
            location: Some(location),
        } = instance
        else {
            return Ok(classified);
        };
        if !self.deferred_memory_location(location, accesses) {
            return Ok(classified);
        }
        let Some(cell) = self.potential.cell(location) else {
            return Err(ProtocolRefusal::fault(
                "a-potential-shared-location-has-a-cell",
            ));
        };
        let unchanged = cell_unchanged(&self.model, observed, &applied.state, cell);
        let (class, ordering) = effective_access(*class, potential.ordering, unchanged);
        Ok(Access {
            class,
            ordering,
            shared: Some(SharedCell {
                location,
                cell,
                non_atomic: self.non_atomic.contains(location),
            }),
        })
    }

    /// Whether `location` must use reserved weak-memory backing while an
    /// ordered potential access to it is still locally classified. This does
    /// not mark the location shared for EN-1's refusal or race checks.
    fn deferred_memory_location(&self, location: &Location, accesses: &StateWeakAccesses) -> bool {
        if accesses.shared().contains(location) {
            return false;
        }
        self.potential.attempts().any(|attempt| {
            attempt.ordering.is_some()
                && attempt
                    .instances
                    .iter()
                    .any(|instance| match &instance.access {
                        InstanceAccess::Access {
                            location: Some(candidate),
                            ..
                        } => candidate == location,
                        InstanceAccess::Shape { locations, .. } => locations.contains(location),
                        InstanceAccess::Access { location: None, .. } => false,
                    })
        })
    }

    /// ADR-025 DR-3: the views queued `send`s carry are happens-before
    /// carriers, which `access` updates in `next`.
    fn carry_after(&self, next: &mut ProtocolState<M>, access: &AccessRecord) {
        for instance in next.instances.values_mut() {
            for entries in instance.queues.values_mut() {
                for entry in entries {
                    if let Some(carried) = &mut entry.carried {
                        self.memory.carried_after(carried, access);
                    }
                }
            }
        }
    }

    /// The shared locations the attempt `node` loads or reads-modifies-writes
    /// in a weak `parallel`, each with the messages the memory model lets
    /// `path` read there (FR-229); empty for a location the model gives one
    /// observation of.
    fn reading<'s, 'a>(
        &'a self,
        state: &'s ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        accesses: &'a StateWeakAccesses,
    ) -> BTreeMap<&'a Location, Vec<Read<'s>>> {
        let mut reading = BTreeMap::new();
        let key = ThreadAttempt {
            instance: ordinal,
            path: path.clone(),
            node,
        };
        if let Some(weak) = accesses.attempt(&key) {
            for instance in &weak.instances {
                let InstanceAccess::Access {
                    class: AccessClass::Load | AccessClass::Rmw,
                    location: Some(location),
                } = &instance.access
                else {
                    continue;
                };
                let Some(cell) = accesses.cell(location) else {
                    continue;
                };
                if reading.contains_key(location) {
                    continue;
                }
                let reads = self.memory.reads(
                    &state.memory,
                    path,
                    &state.model,
                    &SharedCell {
                        location,
                        cell,
                        non_atomic: self.non_atomic.contains(location),
                    },
                );
                if !reads.is_empty() {
                    reading.insert(location, reads);
                }
            }
        }
        // Potential footprints reserve only the backing needed to preserve
        // operations that may become enabled. Their locations do not enter
        // EN-1 sharing or refusal classification.
        if let Some(potential) = self.potential.of(node) {
            for instance in &potential.instances {
                let InstanceAccess::Access {
                    class: class @ (AccessClass::Load | AccessClass::Rmw),
                    location: Some(location),
                } = &instance.access
                else {
                    continue;
                };
                if *class == AccessClass::Load && !self.non_atomic.contains(location) {
                    continue;
                }
                if !self.deferred_memory_location(location, accesses)
                    || reading.contains_key(location)
                {
                    continue;
                }
                let Some(cell) = self.potential.cell(location) else {
                    continue;
                };
                let reads = self.memory.reads(
                    &state.memory,
                    path,
                    &state.model,
                    &SharedCell {
                        location,
                        cell,
                        non_atomic: self.non_atomic.contains(location),
                    },
                );
                if !reads.is_empty() {
                    reading.insert(location, reads);
                }
            }
        }
        reading
    }

    /// The shared location the application `applied` of the attempt `node`
    /// loads or reads-modifies-writes (FR-220).
    fn loaded<'a>(
        &'a self,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        applied: &Applied,
        accesses: &'a StateWeakAccesses,
    ) -> Option<&'a Location> {
        let key = ThreadAttempt {
            instance: ordinal,
            path: path.clone(),
            node,
        };
        if let Some(access) = accesses
            .attempt(&key)
            .and_then(|weak| weak.instance(&applied.transition))
        {
            match access {
                InstanceAccess::Access {
                    class: AccessClass::Load | AccessClass::Rmw,
                    location: Some(location),
                } => return Some(location),
                InstanceAccess::Access {
                    class: AccessClass::Local,
                    ..
                } => {}
                InstanceAccess::Access { .. } | InstanceAccess::Shape { .. } => return None,
            }
        }
        self.potential
            .of(node)
            .and_then(|potential| potential.instance(&applied.transition))
            .and_then(|access| match access {
                InstanceAccess::Access {
                    class: AccessClass::Load | AccessClass::Rmw,
                    location: Some(location),
                } if self.deferred_memory_location(location, accesses) => Some(location),
                InstanceAccess::Access { .. } | InstanceAccess::Shape { .. } => None,
            })
    }

    /// FR-220: what the application `applied` of the attempt `node` is, as
    /// EN-1 classified it; local for an attempt outside every weak
    /// `parallel`. A read-modify-write whose post-state leaves its location
    /// at the value `observed` gives it applies as a load (ADR-025 MA-5).
    #[allow(
        clippy::too_many_arguments,
        reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
    )]
    #[implements("FR-229-AC-3", "FR-220-AC-14")]
    fn access<'s>(
        &'s self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
        applied: &Applied,
        observed: &ModelSimState,
        accesses: &'s StateWeakAccesses,
    ) -> Result<Access<'s>, ProtocolRefusal> {
        if state
            .instances
            .get(&ordinal)
            .and_then(|instance| instance.threads.get(path))
            .is_some_and(|thread| thread.pending_access.is_some())
        {
            return Ok(Access::local());
        }
        let key = ThreadAttempt {
            instance: ordinal,
            path: path.clone(),
            node,
        };
        let Some(weak) = accesses.attempt(&key) else {
            return Ok(Access::local());
        };
        let Some(instance_access) = weak.instance(&applied.transition) else {
            return Err(ProtocolRefusal::fault(
                "a-weak-attempt-application-is-one-classified-access",
            ));
        };
        let InstanceAccess::Access { class, location } = instance_access else {
            return Ok(Access::local());
        };
        let shared = match location {
            Some(location) => Some(SharedCell {
                location,
                cell: accesses
                    .cell(location)
                    .ok_or_else(|| ProtocolRefusal::fault("a-shared-location-has-a-cell"))?,
                non_atomic: self.non_atomic.contains(location),
            }),
            None => None,
        };
        let unchanged = shared.is_some_and(|shared| {
            cell_unchanged(&self.model, observed, &applied.state, shared.cell)
        });
        let (class, ordering) = effective_access(*class, weak.ordering, unchanged);
        Ok(Access {
            class,
            ordering,
            shared,
        })
    }

    /// Every thread of the instance but `path` has left `running` (ST-9).
    fn others_settled(instance: &Instance, path: &ThreadPath) -> bool {
        instance.threads.iter().all(|(other, thread)| {
            other == path || thread.disposition != ProtocolThreadDisposition::Running
        })
    }

    /// ST-9: once every other thread of the instance has left `running`,
    /// one step per record of the finish type that satisfies its
    /// constraint; the binder is bound and the instance finished, which
    /// removes it (AE-3).
    fn finish(
        &self,
        state: &ProtocolState<M>,
        ordinal: u64,
        path: &ThreadPath,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionStop> {
        let instance = state
            .instances
            .get(&ordinal)
            .ok_or_else(|| ProtocolRefusal::fault("a-stepped-instance-is-live"))?;
        if !Self::others_settled(instance, path) {
            return Ok(());
        }
        let recovery_summary = instance.recovery_summary();
        let finish = &self.program.finish;
        let (slot, record_type) = &finish.binder;
        let records = self
            .model
            .values_of(record_type, &state.model, &mut gathered.budget, ctx)?
            .ok_or_else(|| ProtocolRefusal::fault("a-finish-type-is-bounded"))?;
        for record in records {
            let admitted = if self.package_program.is_some() {
                let mut frame = self.frame(instance, path, finish.node, ctx)?;
                if let Some(value) = frame.get_mut(*slot) {
                    *value = Some(record.checked_copy(ctx.bounds(), ctx.builder())?);
                }
                match self.evaluate_package_finish(frame, &state.model, ctx)? {
                    Some(ClauseEvaluationVerdict::True) | None => true,
                    Some(ClauseEvaluationVerdict::False) => false,
                    Some(ClauseEvaluationVerdict::Undecided(outcome)) => {
                        gathered.findings.push(undetermined(&finish.text, outcome));
                        false
                    }
                }
            } else {
                self.admits(
                    Reader {
                        instance,
                        path,
                        node: finish.node,
                    },
                    finish.constraint,
                    *slot,
                    &record,
                    &state.model,
                    &mut gathered.findings,
                    ctx,
                )?
            };
            if !admitted {
                continue;
            }
            let mut next = state.clone();
            next.instances.remove(&ordinal);
            gathered.successors.push((
                ProtocolTransition::finish(
                    path.clone(),
                    finish.text.clone(),
                    value_enc(&record, self.model.typing()),
                    StorageBox::admitted(record, ctx.bounds(), ctx.builder())?,
                    recovery_summary,
                ),
                next,
            ));
        }
        Ok(())
    }

    /// PS-3, PS-4, PS-5 after a step of instance `ordinal`.
    #[implements("FR-205-AC-14")]
    pub(super) fn normalize(
        &self,
        state: &mut ProtocolState<M>,
        ordinal: u64,
    ) -> Result<(), ProtocolRefusal> {
        let Some(instance) = state.instances.get_mut(&ordinal) else {
            return Ok(());
        };
        // Each branch thread's disposition, recorded on its instance.
        let owners: Vec<(ThreadPath, ParallelKey, String, ProtocolThreadDisposition)> = instance
            .threads
            .iter()
            .filter_map(|(path, thread)| {
                let (key, label) = thread.owner.as_ref()?;
                Some((path.clone(), key.clone(), label.clone(), thread.disposition))
            })
            .collect();
        let mut leaving = BTreeSet::new();
        for (path, key, label, disposition) in &owners {
            let Some(parallel) = instance.parallels.get_mut(key) else {
                return Err(ProtocolRefusal::fault("a-branch-thread-has-its-instance"));
            };
            parallel.dispositions.insert(label.clone(), *disposition);
            if parallel.settled && *disposition != ProtocolThreadDisposition::Running {
                leaving.insert(path.clone());
            }
        }
        for path in &leaving {
            instance.threads.remove(path);
        }
        instance.parallels.retain(|_, parallel| {
            !parallel.settled
                || parallel
                    .dispositions
                    .values()
                    .any(|disposition| *disposition == ProtocolThreadDisposition::Running)
        });
        // Each live thread keeps an entry of its environment while it
        // reaches a reader of the entry's node.
        let mut kept = BTreeSet::new();
        for (holder, environment) in &instance.environments {
            for node in environment.keys() {
                if self.reaches(instance, *node, holder)? {
                    kept.insert((holder.clone(), *node));
                }
            }
        }
        instance.environments.retain(|holder, environment| {
            environment.retain(|node, _| kept.contains(&(holder.clone(), *node)));
            !environment.is_empty()
        });
        let running: Vec<&ThreadPath> = instance
            .threads
            .iter()
            .filter(|(_, thread)| thread.disposition == ProtocolThreadDisposition::Running)
            .map(|(path, _)| path)
            .collect();
        let counting: BTreeSet<ThreadPath> = running.into_iter().cloned().collect();
        instance
            .counters
            .retain(|(_, thread), _| counting.contains(thread));
        // A stopped thread's path remains part of protocol identity until
        // its instance is removed. Keep message/effect ordinals for resting
        // and completed paths so a later path reuse cannot inherit a new
        // ordinal. Only live counters are tied to running threads.
        self.retire_scoped(instance);
        Ok(())
    }

    /// Whether the live thread `holder` reaches a reader of the binder of
    /// `node` (ADR-027 PS-5): from its rest point to the end of its scope
    /// ([`Program::reads_from`](super::program::Program::reads_from)), or,
    /// for a branch thread of an `all` join and an entry in its branch's
    /// `Out`, through everything its joiner reaches, up to the outermost
    /// joiner. A cancelled thread takes no further step and reaches none.
    fn reaches(
        &self,
        instance: &Instance,
        node: ProtocolNodeId,
        holder: &ThreadPath,
    ) -> Result<bool, ProtocolRefusal> {
        let Some(slot) = self.program.binder_of.get(&node).copied() else {
            return Ok(false);
        };
        let mut at = holder;
        loop {
            let Some(thread) = instance.threads.get(at) else {
                return Ok(false);
            };
            if thread.disposition == ProtocolThreadDisposition::Cancelled {
                return Ok(false);
            }
            if self.program.reads_from(thread.rest, slot) {
                return Ok(true);
            }
            let Some((key, label)) = &thread.owner else {
                return Ok(false);
            };
            let join = self
                .program
                .joins
                .get(&key.node)
                .ok_or_else(|| ProtocolRefusal::fault("a-fork-has-a-join"))?;
            let body = join
                .branches
                .iter()
                .find(|(branch, _)| branch == label)
                .map(|(_, body)| *body)
                .ok_or_else(|| ProtocolRefusal::fault("a-branch-thread-runs-a-branch"))?;
            let joined = join.policy == CheckedJoinPolicy::All && join.joined.contains(label);
            if !joined || !self.program.escapes(body, node)? {
                return Ok(false);
            }
            at = &key.parent;
        }
    }

    /// ADR-027 PD-4: every waiting thread of `state`, reached by the steps
    /// `prefix`, with its rest point and wait cause, in ascending JCS bytes
    /// of its path. A `running` thread with no enabled step waits; a
    /// completed or cancelled one does not.
    pub(super) fn blocked_threads(
        &self,
        state: &ProtocolState<M>,
        prefix: &[&ProtocolTransition],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<BlockedThread>, ExpansionStop> {
        self.blocked_threads_with_identity(state, prefix, super::identity_limits(), ctx)
            .map_err(default_expansion_stop)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn blocked_threads_with_identity(
        &self,
        state: &ProtocolState<M>,
        prefix: &[&ProtocolTransition],
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<BlockedThread>, ModelKeyExpansionError> {
        let (expansion, _) = self.expand_bounded_with_identity(state, identity, ctx)?;
        let stepping: BTreeSet<&ThreadPath> = expansion
            .successors
            .iter()
            .filter_map(|(transition, _)| transition.thread())
            .collect();
        let mut blocked = Vec::new();
        for instance in state.instances.values() {
            for (path, thread) in &instance.threads {
                if thread.disposition != ProtocolThreadDisposition::Running
                    || stepping.contains(path)
                {
                    continue;
                }
                let Some(cause) =
                    self.wait_cause(state, instance, path, thread.rest, prefix, identity, ctx)?
                else {
                    continue;
                };
                blocked.push(BlockedThread {
                    path: path.clone(),
                    rest_point: self.rest_point(thread.rest)?,
                    cause,
                });
            }
        }
        let mut keyed = Vec::with_capacity(blocked.len());
        for entry in blocked {
            keyed.push((jcs_with_identity(&entry.path, identity)?, entry));
        }
        keyed.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(keyed.into_iter().map(|(_, entry)| entry).collect())
    }

    /// The running threads of `instance` among `threads`, in ascending JCS
    /// bytes of their paths.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn running_of(
        instance: &Instance,
        threads: impl IntoIterator<Item = ThreadPath>,
        identity: IdentityLimits,
    ) -> Result<Vec<ThreadPath>, ModelKeyExpansionError> {
        let mut keyed = Vec::new();
        for path in threads {
            if instance
                .threads
                .get(&path)
                .is_some_and(|thread| thread.disposition == ProtocolThreadDisposition::Running)
            {
                keyed.push((jcs_with_identity(&path, identity)?, path));
            }
        }
        keyed.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(keyed.into_iter().map(|(_, path)| path).collect())
    }

    /// Why the running thread `path` resting at `rest`, which owns no
    /// enabled step, waits after the steps `prefix`; `None` at the end of
    /// its body.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn wait_cause(
        &self,
        state: &ProtocolState<M>,
        instance: &Instance,
        path: &ThreadPath,
        rest: Rest,
        prefix: &[&ProtocolTransition],
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<WaitCause>, ModelKeyExpansionError> {
        // ADR-027 PD-4: a node a replicated role owns is `NoRoleInstance`
        // first, before the memory model's gate.
        if let Rest::Node(node) = rest {
            let owner = self.program.acting.get(&node).copied();
            if let Some(cause) = self.no_role_instance(instance, owner) {
                return Ok(Some(cause));
            }
        }
        Ok(Some(match rest {
            Rest::Fork(_) => WaitCause::Gate,
            Rest::Join(node) => {
                // A finding the predicate yields is gathered at the join's step
                // expansion, not here.
                if !self.join_enabled(instance, path, node, &mut Vec::new(), ctx)? {
                    let join = self
                        .program
                        .joins
                        .get(&node)
                        .ok_or_else(|| ProtocolRefusal::fault("a-join-is-a-parallel"))?;
                    let text = self.program.text(node)?;
                    let key = Self::joined_instance(instance, path, node)
                        .map(|(key, _)| key.ordinal)
                        .ok_or_else(|| ProtocolRefusal::fault("a-waiting-join-has-its-instance"))?;
                    let needed = join.joined.iter().map(|label| path.child(text, label, key));
                    WaitCause::JoinWaiting {
                        threads: Self::running_of(instance, needed, identity)?,
                    }
                } else {
                    WaitCause::Gate
                }
            }
            Rest::Node(node) => match self.program.control(node)?.step {
                ControlStep::Attempt => {
                    if !self.gate(state, path, GatedStep::Attempt) {
                        WaitCause::Gate
                    } else {
                        self.attempt_cause(state, path, node, ctx)?
                    }
                }
                ControlStep::Send => {
                    if !self.gate(state, path, GatedStep::Send) {
                        WaitCause::Gate
                    } else {
                        self.send_cause(state, instance, path, node, ctx)?
                    }
                }
                ControlStep::Receive => {
                    if !self.gate(state, path, GatedStep::Receive) {
                        WaitCause::Gate
                    } else {
                        self.receive_cause(instance, path.instance, node, prefix, identity)?
                    }
                }
                ControlStep::Event => WaitCause::Constraint,
                // A fence waits on nothing but its memory model (SE-5).
                ControlStep::Fence => WaitCause::Gate,
                ControlStep::Sequence
                | ControlStep::Branch
                | ControlStep::Parallel
                | ControlStep::Choice
                | ControlStep::Case
                | ControlStep::Repeat
                | ControlStep::Await
                | ControlStep::Check
                | ControlStep::Finish
                | ControlStep::CompensationTemplate => {
                    return Err(ProtocolRefusal::fault("a-thread-rests-at-an-event-node").into());
                }
            },
            Rest::Check(node) => WaitCause::CheckFalse {
                node: self.program.text(node)?.to_owned(),
            },
            Rest::Compensate(template) => {
                self.compensation_cause(state, instance, path, template, ctx)?
            }
            // `cend` is always enabled at a retry point.
            Rest::Retry(_) => return Ok(None),
            // `timeout` is always enabled.
            Rest::Await(_) => return Ok(None),
            Rest::Finish => {
                if Self::others_settled(instance, path) {
                    WaitCause::Constraint
                } else {
                    let others = instance
                        .threads
                        .keys()
                        .filter(|other| *other != path)
                        .cloned();
                    WaitCause::FinishWaiting {
                        threads: Self::running_of(instance, others, identity)?,
                    }
                }
            }
            Rest::End => return Ok(None),
        }))
    }

    /// PD-4 for a waiting attempt: the first false selected precondition of
    /// its first application, in canonical order; else `no-post-state` when
    /// that application has no post-state, `constraint` when its binder
    /// constraint holds for none.
    fn attempt_cause(
        &self,
        state: &ProtocolState<M>,
        path: &ThreadPath,
        node: ProtocolNodeId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WaitCause, ExpansionStop> {
        let attempt = self
            .program
            .attempts
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("an-attempt-node-is-an-attempt"))?;
        let operation = self.operation(node)?;
        let observed = self.memory.observe(&state.memory, path, &state.model);
        let select = |clause| attempt.contracts.contains(&clause);
        Ok(
            match self
                .model
                .first_application(&observed, &operation, &select, ctx)?
            {
                FirstApplication::Precondition(clause) => WaitCause::Precondition { clause },
                FirstApplication::None => WaitCause::NoPostState,
                FirstApplication::Enabled(transition) => {
                    let mut budget = self.model.budget();
                    let applications =
                        self.model
                            .apply_operation(&observed, &operation, &select, &mut budget, ctx)?;
                    if applications
                        .successors
                        .iter()
                        .any(|applied| applied.transition == transition)
                    {
                        WaitCause::Constraint
                    } else {
                        WaitCause::NoPostState
                    }
                }
            },
        )
    }
}

impl<M: MemoryModel> super::ProtocolSystem<'_, M> {
    /// Pull only the original initial roots needed by the numeric selector.
    ///
    /// The route's bounds govern root construction; cancellation is observed
    /// between pulls.
    ///
    /// # Errors
    /// Original initial construction, resource and typed cancellation refusals.
    #[implements("FR-126-AC-26", "FR-120-AC-42")]
    pub fn initial_at_for_prefix_with_budget(
        &self,
        selected: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<super::ProtocolState<M>>, crate::simulation::model::ModelKeyExpansionError>
    {
        use crate::simulation::explore::InitialStream;
        let poll = |ctx: &EvalContext<'_>| ctx.bounds().poll();
        poll(ctx)?;
        let mut initial = crate::simulation::TransitionSystem::initial_iter(self);
        for ordinal in 0..=selected {
            poll(ctx)?;
            let next = initial.next_with(ctx);
            poll(ctx)?;
            match next {
                None => return Ok(None),
                Some(Err(refusal)) => return Err(refusal.into()),
                Some(Ok(state)) if ordinal == selected => return Ok(Some(state)),
                Some(Ok(_)) => {}
            }
        }
        Ok(None)
    }

    /// Expand the actual execution state without applying cycle/visited
    /// quotient renaming. Existing candidates, scalar evaluation, memory,
    /// live-instance and identity bounds remain the original engine's.
    ///
    /// # Errors
    /// Original expansion, resource and typed cancellation refusals.
    #[implements("FR-120-AC-42")]
    pub fn concrete_successors_for_prefix_with_budget(
        &self,
        state: &super::ProtocolState<M>,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        crate::simulation::subject::Bounded<ProtocolTransition, super::ProtocolState<M>>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        ctx.bounds().poll()?;
        let result = self.expand_bounded_with_identity(state, identity, ctx)?;
        ctx.bounds().poll()?;
        Ok(result)
    }
}
