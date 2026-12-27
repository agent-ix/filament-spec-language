// SPDX-License-Identifier: AGPL-3.0-or-later
//! The pending-delivery-at-finish search of an every-behaviour global
//! conformance claim (FR-896) and its join with the model check's outcome.

mod bounded;

use filament_exact::Stop;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    live_instance_bound, ProtocolRefusal, ProtocolSystem, ProtocolTransition, Ra, Sc, StepKind,
    SubjectMemory, Tso,
};
use fsl_eval::simulation::InitialStream as _;
use fsl_eval::simulation::{ExpansionFailure, StateKeyError, SubjectSystem, TransitionSystem};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_replay::{CounterexampleKind, TemporalCounterexample};
use fsl_replay_base::model_check::fingerprint::fingerprint as compute_fingerprint;
use fsl_replay_base::model_check::spill::{Frontier, Resident, SeenSet, SpillStorageError};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use super::conformance_system;
use super::AccountingCapture;
use crate::analyze::ModelCheckSearchOptions;

/// What the pending-delivery search found.
#[derive(Debug)]
pub(super) enum PendingFinish {
    /// A state offering `finish` with a delivery pending.
    Found(Box<TemporalCounterexample<ProtocolTransition>>),
    /// No such state in the protocol system.
    Absent,
    /// A limit or a cancellation ended the search before it covered the
    /// protocol system.
    Cut(fsl_foundation::stop_record::StopRecord),
}

/// Why the pending-delivery search could not go on.
#[derive(Debug)]
pub(super) enum PendingFinishError {
    Invariant,
    Expansion(ExpansionFailure),
    Initial(Box<ProtocolRefusal>),
    Admission(Box<AdmissionFailure>),
    Key(EncodingRefusal),
    Storage(SpillStorageError),
    Stopped(fsl_foundation::stop_record::StopRecord),
    KernelFailure(filament_exact::NotAStop),
}

impl From<SpillStorageError> for PendingFinishError {
    fn from(error: SpillStorageError) -> Self {
        Self::Storage(error)
    }
}

impl From<StateKeyError> for PendingFinishError {
    fn from(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Key(refusal),
            StateKeyError::Stopped(stop) => Self::Stopped(stop),
            StateKeyError::NotAStop(stop) => Self::KernelFailure(stop),
        }
    }
}

impl PendingFinishError {
    /// The item's refusal, with the codes the model check gives the same
    /// failure.
    #[implements("FR-896-AC-13")]
    fn into_refusal(self, exec: &EvalContext<'_>) -> crate::analyze::Refusal {
        use crate::model_check::refusal::ModelCheckRefusal;
        match self {
            Self::Invariant => crate::analyze::items::model_refusal(
                fsl_engine_kernel::model_check::refusal::fault("pending-delivery-search-state"),
                exec,
            ),
            Self::Expansion(stop) => crate::analyze::items::native_construction(stop),
            Self::Initial(refusal) => {
                crate::analyze::items::model_refusal(ModelCheckRefusal::Protocol(*refusal), exec)
            }
            Self::Admission(failure) => crate::analyze::items::admission(&failure),
            Self::Key(refusal) => {
                crate::analyze::items::model_refusal(ModelCheckRefusal::Encoding(refusal), exec)
            }
            Self::Storage(error) => {
                crate::analyze::items::model_refusal(ModelCheckRefusal::SpillStorage(error), exec)
            }
            Self::Stopped(stop) => {
                crate::analyze::Refusal::Incomplete(crate::analyze::stop_cause(&stop))
            }
            Self::KernelFailure(stop) => crate::analyze::items::native_construction(
                fsl_eval::simulation::ExpansionFailure::from_stop(stop.0),
            ),
        }
    }
}

#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-621-AC-37")]
pub(super) fn pending_finish_counterexample(
    subject: &ProtocolSubject<'_>,
    limits: fsl_replay::ModelCheckLimits,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    exec: &mut EvalContext<'_>,
    options: ModelCheckSearchOptions,
    accounting: &mut AccountingCapture,
) -> Result<PendingFinish, PendingFinishError> {
    let live = live_instance_bound(max_live_instances);
    let model = match ModelSystem::new(subject.model.simulation.clone(), exec) {
        Ok(model) => model,
        Err(failure) => return Err(unadmitted_model(failure, exec)),
    };
    let message_bound =
        max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND);
    match SubjectMemory::of(&subject.memory, None, None) {
        SubjectMemory::Sc => {
            let Some(system) = scan_system(conformance_system(model, subject, Sc, exec))? else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(message_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Sc>(&system, limits, exec, options, accounting)
        }
        SubjectMemory::Tso(memory) => {
            let Some(system) = scan_system(conformance_system(model, subject, memory, exec))?
            else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(message_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Tso>(&system, limits, exec, options, accounting)
        }
        SubjectMemory::Ra(memory) => {
            let channel_bound = memory.max_messages();
            let Some(system) = scan_system(conformance_system(model, subject, memory, exec))?
            else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(channel_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Ra>(&system, limits, exec, options, accounting)
        }
    }
}

/// Why the scan could not admit its model. The model check admitted the same
/// model, so no failure here says the subject has no system to scan.
#[implements("FR-896-AC-13")]
fn unadmitted_model(failure: AdmissionFailure, exec: &EvalContext<'_>) -> PendingFinishError {
    match failure {
        AdmissionFailure::Stopped(stop) => match exec.portable_stop(stop, None) {
            Ok(record) => PendingFinishError::Stopped(*record),
            Err(refusal) => PendingFinishError::KernelFailure(refusal),
        },
        AdmissionFailure::Recorded(record) => PendingFinishError::Stopped(record),
        failure @ (AdmissionFailure::Refused(_)
        | AdmissionFailure::Incomplete(_)
        | AdmissionFailure::Fault(_)) => PendingFinishError::Admission(Box::new(failure)),
    }
}

/// The protocol system to scan. A subject that has no such system has no
/// pending-delivery state; a stop, a spent resource or a fault while building
/// it says nothing about the states, and stays itself.
fn scan_system<S>(built: Result<S, ProtocolRefusal>) -> Result<Option<S>, PendingFinishError> {
    match built {
        Ok(system) => Ok(Some(system)),
        Err(ProtocolRefusal::Stopped(stop)) => Err(PendingFinishError::Stopped(stop)),
        Err(
            refusal @ (ProtocolRefusal::Encoding(_)
            | ProtocolRefusal::Allocation { .. }
            | ProtocolRefusal::Fault(_)
            | ProtocolRefusal::CatalogFault(_)),
        ) => Err(PendingFinishError::Initial(Box::new(refusal))),
        Err(
            ProtocolRefusal::PackageNodeFootprint { .. }
            | ProtocolRefusal::PackageParameterType { .. }
            | ProtocolRefusal::UnknownProtocol { .. }
            | ProtocolRefusal::RoleMapping { .. }
            | ProtocolRefusal::Capacity(_)
            | ProtocolRefusal::OverBinding { .. }
            | ProtocolRefusal::RolePopulation { .. }
            | ProtocolRefusal::Memory(_)
            | ProtocolRefusal::WeakAccessShape(_)
            | ProtocolRefusal::Unsupported(_)
            | ProtocolRefusal::NodeFootprint { .. },
        ) => Ok(None),
    }
}

/// A state lives only until expansion. The first incoming edge remains
/// available for a witness even after its parent has been expanded.
struct Discovery<S, E> {
    state: Option<Box<S>>,
    initial_state: usize,
    incoming: Option<(usize, Box<E>)>,
}

struct PendingSearch<S, E> {
    frontier: Frontier,
    seen: SeenSet,
    nodes: Vec<Discovery<S, E>>,
}

impl<S, E> PendingSearch<S, E> {
    #[implements("FR-126-AC-34")]
    fn new() -> Self {
        Self {
            frontier: Frontier::new(None),
            seen: SeenSet::new(),
            nodes: Vec::new(),
        }
    }

    #[implements("FR-126-AC-32", "FR-896-AC-15")]
    fn discover(
        &mut self,
        identity: &[u8],
        state: S,
        initial_state: usize,
        incoming: Option<(usize, E)>,
    ) -> Result<(), SpillStorageError> {
        if self.seen.get(identity)?.is_some() {
            return Ok(());
        }
        let handle = self.nodes.len();
        self.seen.insert(identity, handle, None, &mut None)?;
        self.frontier.push_back(handle, &mut None)?;
        self.nodes.push(Discovery {
            state: Some(Box::new(state)),
            initial_state,
            incoming: incoming.map(|(parent, step)| (parent, Box::new(step))),
        });
        Ok(())
    }

    #[implements("FR-126-AC-32")]
    fn pop(&mut self) -> Result<Option<(usize, Box<S>)>, PendingFinishError> {
        let Some(handle) = self.frontier.pop_front()? else {
            return Ok(None);
        };
        let state = self
            .nodes
            .get_mut(handle)
            .and_then(|node| node.state.take())
            .ok_or(PendingFinishError::Invariant)?;
        Ok(Some((handle, state)))
    }

    /// Only a winning path needs a prefix. Move the original edges into it.
    #[implements("FR-126-AC-32", "FR-896-AC-2")]
    fn prefix(&mut self, mut handle: usize) -> Vec<E> {
        let mut prefix = Vec::new();
        while let Some((parent, step)) = self.nodes[handle].incoming.take() {
            prefix.push(*step);
            handle = parent;
        }
        prefix.reverse();
        prefix
    }
}

/// Count the original attempt before looking up a duplicate. Reconstruction
/// and replay compare exact keys without going through this operation.
#[implements("FR-621-AC-37", "FR-126-AC-33")]
fn lookup_identity(
    bytes: &[u8],
    search: ModelCheckSearchOptions,
    accounting: &mut AccountingCapture,
) -> Option<Vec<u8>> {
    let fingerprint = search.fingerprint?;
    crate::analyze::accounting::update(accounting, |record| {
        record.add_fingerprint_key_inputs(fingerprint.bits.get(), &fingerprint.seed.bytes(), 1)
    });
    Some(compute_fingerprint(fingerprint, bytes))
}

/// The first state, breadth first, that offers `finish` while an
/// exactly-once-premise delivery is pending, as a deadlock counterexample.
///
/// Each protocol state is covered once: what it offers does not depend on
/// the initial state that reached it, and breadth first keeps the first
/// one to do so.
///
/// # Errors
///
/// [`PendingFinishError`] for the first initial state it cannot construct,
/// or state it cannot key or expand.
#[implements("FR-896-AC-13", "FR-896-AC-14", "FR-896-AC-15")]
fn pending_finish_in<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    limits: fsl_replay::ModelCheckLimits,
    exec: &mut EvalContext<'_>,
    options: ModelCheckSearchOptions,
    accounting: &mut AccountingCapture,
) -> Result<PendingFinish, PendingFinishError> {
    crate::analyze::accounting::update(accounting, |record| {
        if let Some(bytes) = options.spill_memory_ceiling_bytes {
            record.set_spill_memory_ceiling(bytes)?;
        }
        if let Some(fp) = options.fingerprint {
            record.add_fingerprint_key_inputs(fp.bits.get(), &fp.seed.bytes(), 0)?;
        }
        Ok(())
    });
    let Some(ceiling) = options.spill_memory_ceiling_bytes else {
        return scan(
            system,
            limits,
            exec,
            options,
            accounting,
            &mut Store::Memory(PendingSearch::new()),
        );
    };
    let resident = Resident::new(Some(ceiling));
    let Some(_reservation) = Resident::try_reserve(&resident, bounded::WORKSPACE) else {
        return Ok(PendingFinish::Cut(
            fsl_replay::ModelCheckLimit::SpillMemoryBytes.stop_record(ceiling, None),
        ));
    };
    let mut store = Store::Disk(bounded::Bounded::new(ceiling));
    let result = scan(system, limits, exec, options, accounting, &mut store);
    if let Store::Disk(disk) = &mut store {
        let closed = disk.close();
        if !matches!(&result, Err(PendingFinishError::Storage(_))) {
            closed?;
        }
    }
    result
}

enum Store<S> {
    Memory(PendingSearch<S, fsl_replay::ModelStep<ProtocolTransition>>),
    Disk(bounded::Bounded),
}

impl<S> Store<S> {
    fn is_empty(&self) -> bool {
        match self {
            Self::Memory(memory) => memory.frontier.is_empty(),
            Self::Disk(disk) => disk.frontier.is_empty(),
        }
    }
}

/// The cut a route stop leaves on the search: the stop's cause, no limit.
fn stopped(exec: &EvalContext<'_>) -> Result<PendingFinish, PendingFinishError> {
    let record = exec.poll().err().ok_or(PendingFinishError::Invariant)?;
    Ok(PendingFinish::Cut(*record))
}

#[implements("FR-896-AC-13", "FR-896-AC-14", "FR-896-AC-15", "FR-126-AC-34")]
fn scan<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    limits: fsl_replay::ModelCheckLimits,
    exec: &mut EvalContext<'_>,
    options: ModelCheckSearchOptions,
    accounting: &mut AccountingCapture,
    search: &mut Store<fsl_eval::simulation::protocol::ProtocolState<M>>,
) -> Result<PendingFinish, PendingFinishError> {
    let mut initial = system.initial_iter();
    let mut initial_state = 0_usize;
    while let Some(state) = initial.next_with(exec) {
        let state = state.map_err(|refusal| PendingFinishError::Initial(Box::new(refusal)))?;
        let (bytes, _) = system.state_key(&state, exec)?;
        let identity = lookup_identity(&bytes, options, accounting);
        let lookup = identity.as_deref().unwrap_or(&bytes);
        match search {
            Store::Memory(memory) => memory.discover(lookup, state, initial_state, None)?,
            Store::Disk(disk) => disk.discover(lookup, &bytes, initial_state, None)?,
        }
        initial_state += 1;
    }
    drop(initial);
    let max_states = u64::try_from(limits.limits.max_states).unwrap_or(u64::MAX);
    let max_transitions = u64::try_from(limits.limits.max_transitions).unwrap_or(u64::MAX);
    let reached = |limit: fsl_replay::ModelCheckLimit, value: u64| {
        PendingFinish::Cut(limit.stop_record(value, None))
    };
    let mut expanded = 0_u64;
    let mut transitions = 0_u64;
    while !search.is_empty() {
        if exec.poll().is_err() {
            return stopped(exec);
        }
        if expanded >= max_states {
            return Ok(reached(fsl_replay::ModelCheckLimit::MaxStates, max_states));
        }
        let (handle, initial_state, state) = match search {
            Store::Memory(memory) => {
                let (handle, state) = memory.pop()?.ok_or(PendingFinishError::Invariant)?;
                (handle, memory.nodes[handle].initial_state, *state)
            }
            Store::Disk(disk) => {
                let handle = disk
                    .frontier
                    .pop_front()?
                    .ok_or(PendingFinishError::Invariant)?;
                let Some((root, state)) = disk.restore(system, handle, exec, None)? else {
                    return stopped(exec);
                };
                (handle, root, state)
            }
        };
        expanded += 1;
        let result = system.successors_with_transition_keys(&state, exec);
        #[cfg(test)]
        let result = crate::model_check::scripted::apply_for_test(
            system.atom_state(&state).as_ref(),
            result,
        );
        let (expansion, _) = result.map_err(PendingFinishError::Expansion)?;
        if system.has_pending_exactly_once_delivery(&state)
            && expansion
                .successors
                .iter()
                .any(|((_, transition), _)| transition.kind() == StepKind::Finish)
        {
            drop(expansion);
            drop(state);
            let prefix = match search {
                Store::Memory(memory) => memory.prefix(handle),
                Store::Disk(disk) => {
                    let mut prefix = Vec::new();
                    if disk
                        .restore(system, handle, exec, Some(&mut prefix))?
                        .is_none()
                    {
                        return stopped(exec);
                    }
                    prefix
                }
            };
            return Ok(PendingFinish::Found(Box::new(TemporalCounterexample {
                initial_state,
                prefix,
                over_binding: None,
                fairness: Vec::new(),
                kind: CounterexampleKind::Deadlock,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            })));
        }
        for (ordinal, ((encoded, transition), next)) in expansion.successors.into_iter().enumerate()
        {
            if transitions >= max_transitions {
                return Ok(reached(
                    fsl_replay::ModelCheckLimit::MaxTransitions,
                    max_transitions,
                ));
            }
            transitions += 1;
            let (bytes, key) = system.state_key(&next, exec)?;
            let step = fsl_replay::ModelStep {
                transition,
                post_state: key,
                delay: None,
            };
            let identity = lookup_identity(&bytes, options, accounting);
            let lookup = identity.as_deref().unwrap_or(&bytes);
            match search {
                Store::Memory(memory) => {
                    memory.discover(lookup, next, initial_state, Some((handle, step)))?
                }
                Store::Disk(disk) => disk.discover(
                    lookup,
                    &bytes,
                    initial_state,
                    Some((handle, ordinal, &encoded)),
                )?,
            }
        }
    }
    Ok(PendingFinish::Absent)
}

/// The original named spill stop must survive without a second search.
#[implements("FR-126-AC-34", "FR-126-AC-35")]
pub(super) fn can_scan_after(outcome: &fsl_replay::ModelCheckOutcome<ProtocolTransition>) -> bool {
    use fsl_replay::ModelCheckOutcome::{Stopped, StoppedShared};
    match outcome {
        Stopped { stop, .. } => {
            stop.setting != Some(fsl_replay::ModelCheckLimit::SpillMemoryBytes.setting())
        }
        StoppedShared { stop, .. } => {
            stop.as_ref().setting != Some(fsl_replay::ModelCheckLimit::SpillMemoryBytes.setting())
        }
        _ => true,
    }
}

/// The model check's outcome joined with the pending-delivery search's.
///
/// # Errors
///
/// The refusal of the search's [`PendingFinishError`], when the check found
/// no violation and would report the item as holding.
#[implements("FR-896-AC-13", "FR-896-AC-14")]
pub(super) fn with_pending_finish(
    outcome: fsl_replay::ModelCheckOutcome<ProtocolTransition>,
    search: Result<PendingFinish, PendingFinishError>,
    exec: &EvalContext<'_>,
) -> Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, Box<crate::analyze::Refusal>> {
    use fsl_replay::ModelCheckOutcome as Outcome;
    let stats = outcome.stats();
    let holding = match &outcome {
        Outcome::Holds { .. }
        | Outcome::HoldsReduced { .. }
        | Outcome::FingerprintComplete { .. }
        | Outcome::BoundReached { .. } => true,
        Outcome::Reduction { .. }
        | Outcome::Memory { .. }
        | Outcome::RecoveryView { .. }
        | Outcome::Violated { .. }
        | Outcome::RefutedIgnoringConstraints { .. }
        | Outcome::Undecided { .. }
        | Outcome::Incomplete { .. }
        | Outcome::Stopped { .. }
        | Outcome::StoppedShared { .. } => false,
    };
    match search {
        Ok(PendingFinish::Found(counterexample)) => Ok(Outcome::Violated {
            counterexample,
            stats,
        }),
        Ok(PendingFinish::Cut(stop)) if holding => Ok(Outcome::Stopped { stop, stats }),
        Err(error @ (PendingFinishError::Storage(_) | PendingFinishError::Invariant)) => {
            Err(Box::new(error.into_refusal(exec)))
        }
        Err(error) if holding => Err(Box::new(error.into_refusal(exec))),
        Ok(PendingFinish::Cut { .. } | PendingFinish::Absent) | Err(_) => Ok(outcome),
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    fn join_pending_finish(
        outcome: fsl_replay::ModelCheckOutcome<ProtocolTransition>,
        search: Result<PendingFinish, PendingFinishError>,
    ) -> Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, Box<crate::analyze::Refusal>>
    {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        with_pending_finish(outcome, search, &exec)
    }

    use super::super::clone_protocol_subject;
    use super::*;
    use crate::counter::CounterStarts as _;

    #[trace("FR-896-AC-13")]
    #[test]
    fn a_model_the_scan_cannot_admit_refuses_a_holding_verdict() {
        let root = crate::test_context::TestRoot::new();
        let record = || {
            Box::new(fsl_semantics::model::observation::allocation_failed_record(
                64,
            ))
        };
        for failure in [
            AdmissionFailure::Refused(record()),
            AdmissionFailure::Incomplete(record()),
        ] {
            let holding = fsl_replay::ModelCheckOutcome::BoundReached {
                depth: 1,
                stats: Default::default(),
            };
            let search = Err(unadmitted_model(failure, &root.exec()));
            let refusal = join_pending_finish(holding, search).expect_err("no holding verdict");
            assert!(matches!(
                *refusal,
                crate::analyze::Refusal::Allocation { requested: 64, .. }
            ));
        }
    }

    #[trace("FR-896-AC-13")]
    #[test]
    fn a_refused_scan_system_is_not_a_subject_without_one() {
        for refusal in [
            ProtocolRefusal::Allocation {
                requested_bytes: 64,
            },
            ProtocolRefusal::Encoding(EncodingRefusal::Allocation { requested: 64 }),
        ] {
            let scanned = scan_system::<()>(Err(refusal.clone()));
            assert!(
                matches!(&scanned, Err(PendingFinishError::Initial(held)) if **held == refusal),
                "{scanned:?}"
            );
        }
        let absent = scan_system::<()>(Err(ProtocolRefusal::UnknownProtocol {
            protocol: "P".to_owned(),
        }));
        assert!(matches!(absent, Ok(None)), "{absent:?}");
    }

    fn capture() -> AccountingCapture {
        super::super::ItemAccounting::new(
            fsl_foundation::RequestIndex::new(0),
            super::super::AccountingSettlement::Result,
        )
    }

    #[trace("FR-126-AC-32", "FR-896-AC-15", "TC-2532")]
    #[test]
    fn pending_search_keeps_the_original_root_and_first_edges_after_expansion() {
        let mut search = PendingSearch::new();
        search.discover(b"a", 0, 0, None).unwrap();
        search.discover(b"a", 1, 1, None).unwrap();
        search.discover(b"b", 2, 2, None).unwrap();
        let (a, first) = search.pop().unwrap().unwrap();
        assert_eq!(*first, 0);
        assert!(search.nodes[a].state.is_none());
        let (b, second) = search.pop().unwrap().unwrap();
        assert_eq!(*second, 2);
        assert_eq!(search.nodes[b].initial_state, 2);
        assert!(search.pop().unwrap().is_none());

        for (key, step) in [(b"c", "first"), (b"c", "parallel"), (b"d", "other")] {
            search.discover(key, 3, 2, Some((b, step))).unwrap();
        }
        let (c, _) = search.pop().unwrap().unwrap();
        search.discover(b"e", 4, 2, Some((c, "winning"))).unwrap();
        let (d, _) = search.pop().unwrap().unwrap();
        search.discover(b"e", 5, 2, Some((d, "later"))).unwrap();
        let (e, state) = search.pop().unwrap().unwrap();
        assert_eq!(*state, 4);
        assert_eq!(search.nodes[e].initial_state, 2);
        assert!(search.nodes.iter().all(|node| node.state.is_none()));
        assert!(search.pop().unwrap().is_none());
        assert_eq!(search.prefix(e), ["first", "winning"]);
    }

    fn with_flow(test: impl FnOnce(ProtocolSubject<'_>)) {
        let document = crate::counter::symmetric_document();
        let package = crate::counter::package_with_profiles(
            &document,
            "profile p = \"filament.protocol.finite-global/v1\";\n",
            "protocol Flow using p over (input: M::Counter) on origin {\n\
                 role R on M::Counter;\n\
                 run sequence Main { event Started by R as (started: Boolean) { true }; }\n\
                 finish End as (outcome: Boolean) { true };\n\
             }\n",
        );
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("pending-search", &[("a", 0)])];
        let model = crate::counter::subject(&package, &documents, initial, &["a"]);
        let subject = crate::protocol_analysis::protocol_subject_from_input(
            model,
            "Flow".to_owned(),
            fsl_eval::model_subject::ModelInstance {
                population: crate::counter::key("counters"),
                key: "a".to_owned(),
            },
            vec![fsl_eval::model_subject::RoleBinding {
                role: "R".to_owned(),
                model: crate::counter::PACKAGE.to_owned(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .expect("the protocol subject builds");
        test(subject);
    }

    #[trace("FR-126-AC-33", "FR-126-AC-34", "FR-621-AC-37", "TC-3245")]
    #[test]
    fn pending_delivery_minimum_and_recovery_count_only_original_attempts() {
        use crate::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
        let minimum = Resident::minimum() + bounded::WORKSPACE;
        assert!(minimum <= 1024);
        with_flow(|subject| {
            let mut control = None;
            for ceiling in [
                None,
                Some(minimum - 1),
                Some(minimum),
                Some(minimum + 1),
                Some(1024),
            ] {
                let mut accounting = capture();
                let root = crate::test_context::TestRoot::new();
                let result = pending_finish_counterexample(
                    &subject,
                    Default::default(),
                    None,
                    None,
                    &mut root.exec(),
                    ModelCheckSearchOptions {
                        fingerprint: Some(FingerprintOptions {
                            bits: FingerprintBits::Bits128,
                            seed: FingerprintSeed::from_hex(&"19".repeat(32)).unwrap(),
                        }),
                        spill_memory_ceiling_bytes: ceiling,
                        ..ModelCheckSearchOptions::default()
                    },
                    &mut accounting,
                )
                .unwrap();
                let count = accounting.unwrap().fingerprint().unwrap().key_inputs();
                if ceiling == Some(minimum - 1) {
                    assert!(matches!(result, PendingFinish::Cut(stop)
                        if stop.setting == Some(fsl_replay::ModelCheckLimit::SpillMemoryBytes.setting())
                            && stop.bound == Some(minimum - 1)));
                    assert_eq!(count, 0);
                } else {
                    assert!(matches!(result, PendingFinish::Absent));
                    assert!(count > 1);
                    assert_eq!(*control.get_or_insert(count), count);
                }
            }
        });
    }

    #[trace("FR-126-AC-35", "FR-896-AC-13", "TC-3245")]
    #[test]
    fn pending_delivery_storage_precedes_a_witness_and_primary_spill_stops_skip_search() {
        use fsl_replay::ModelCheckOutcome;
        use fsl_replay_base::model_check::spill::inject_failure_once;
        use fsl_replay_base::proof_result::RetainedOutput;
        let reached = fsl_replay::ModelCheckLimit::SpillMemoryBytes.stop_record(1, None);
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        for stopped in [
            ModelCheckOutcome::Stopped {
                stop: reached.clone(),
                stats: Default::default(),
            },
            ModelCheckOutcome::StoppedShared {
                stop: RetainedOutput::admit(reached.clone(), exec.bounds(), exec.builder())
                    .expect("one stop record is retained"),
                stats: Default::default(),
            },
        ] {
            assert!(!can_scan_after(&stopped));
        }
        with_flow(|subject| {
            for operation in [
                "create", "write", "read", "flush", "verify", "close", "remove",
            ] {
                inject_failure_once("frontier", operation);
                let root = crate::test_context::TestRoot::new();
                let failed = pending_finish_counterexample(
                    &subject,
                    Default::default(),
                    None,
                    None,
                    &mut root.exec(),
                    ModelCheckSearchOptions {
                        fingerprint: None,
                        spill_memory_ceiling_bytes: Some(1024),
                        ..ModelCheckSearchOptions::default()
                    },
                    &mut capture(),
                );
                let violated = ModelCheckOutcome::Violated {
                    counterexample: Box::new(TemporalCounterexample {
                        initial_state: 0,
                        prefix: Vec::new(),
                        over_binding: None,
                        fairness: Vec::new(),
                        kind: CounterexampleKind::Deadlock,
                        lasso: None,
                        blocked: Vec::new(),
                        refinement: None,
                        final_delay: None,
                        closure_stutters: Vec::new(),
                    }),
                    stats: Default::default(),
                };
                assert!(can_scan_after(&violated));
                let refusal = join_pending_finish(violated, failed)
                    .expect_err("no verdict after a storage error");
                let crate::analyze::Refusal::SpillStorage(error) = *refusal else {
                    panic!("expected storage refusal for {operation}");
                };
                assert_eq!(
                    (error.store, error.operation, error.category),
                    ("frontier", operation, "other")
                );
            }
        });
    }

    /// FR-896-AC-13: a stopped expansion is the search's error with its
    /// cause; a holding check is refused with it, and a check that already
    /// reports a violation or a stop keeps its outcome.
    #[trace("TC-2532", "FR-896-AC-13", "FR-896-AC-14")]
    #[test]
    fn a_stopped_pending_delivery_search_reports_its_cause() {
        with_flow(assert_stopped);
    }

    fn assert_stopped(subject: ProtocolSubject<'_>) {
        use crate::model_check::scripted::{Script, Scripted};
        let search_under = |cancel: &filament_exact::Cancel,
                            limits: fsl_replay::ModelCheckLimits| {
            let root = crate::test_context::TestRoot::with_cancel(cancel);
            let mut exec = root.exec();
            pending_finish_counterexample(
                &subject,
                limits,
                None,
                None,
                &mut exec,
                ModelCheckSearchOptions::default(),
                &mut capture(),
            )
        };
        let search = || {
            search_under(
                &filament_exact::Cancel::new(),
                fsl_replay::ModelCheckLimits::default(),
            )
        };
        assert!(matches!(search(), Ok(PendingFinish::Absent)));
        let check = || {
            let root = crate::test_context::TestRoot::new();
            let mut exec = root.exec();
            let subject = match clone_protocol_subject(&subject, &exec) {
                Ok(subject) => subject,
                Err(stop) => std::panic::panic_any(stop),
            };
            match crate::model_check::check_protocol(
                crate::model_check::ProtocolCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    workers: 1,
                    subject,
                    temporal_clock_selections: &[],
                    item: fsl_replay::ModelCheckItem::DeadlockFreedom,
                    constraint: None,
                    max_depth: None,
                    max_store_buffer: None,
                    max_messages: None,
                    ignore_memory_constraints: false,
                    max_live_instances: None,
                    limits: fsl_replay::ModelCheckLimits::default(),
                },
                &mut exec,
            ) {
                Ok(outcome) => outcome,
                Err(stop) => std::panic::panic_any(stop),
            }
        };
        let holds = check();
        assert!(matches!(holds, fsl_replay::ModelCheckOutcome::Holds { .. }));
        let stats = holds.stats();

        let stop = ExpansionFailure::allocation(64);
        let _scripted = Scripted::install(|_| Some(Script::Stop(ExpansionFailure::allocation(64))));
        assert!(matches!(
            search(),
            Err(PendingFinishError::Expansion(found)) if found == stop
        ));
        let refused = |outcome, search| {
            let refusal = join_pending_finish(outcome, search).expect_err("no holding verdict");
            assert!(matches!(
                *refusal,
                crate::analyze::Refusal::Allocation { requested: 64, .. }
            ));
        };
        refused(holds, search());
        let bounded = || fsl_replay::ModelCheckOutcome::BoundReached { depth: 1, stats };
        refused(bounded(), search());

        let violated = fsl_replay::ModelCheckOutcome::Violated {
            counterexample: Box::new(TemporalCounterexample {
                initial_state: 0,
                prefix: Vec::new(),
                over_binding: None,
                fairness: Vec::new(),
                kind: CounterexampleKind::Deadlock,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            }),
            stats,
        };
        assert!(matches!(
            join_pending_finish(violated, search()),
            Ok(fsl_replay::ModelCheckOutcome::Violated { .. })
        ));
        let stopped = fsl_replay::ModelCheckOutcome::Stopped {
            stop: fsl_foundation::stop_record::StopRecord::interruption(
                filament_exact::CancelCause::Requested,
            ),
            stats,
        };
        assert!(matches!(
            join_pending_finish(stopped, search()),
            Ok(fsl_replay::ModelCheckOutcome::Stopped { .. })
        ));

        drop(_scripted);
        // A limit below what the search must cover leaves no holding
        // verdict, and names itself.
        let mut one_state = fsl_replay::ModelCheckLimits::default();
        one_state.limits.max_states = 1;
        let mut no_transition = fsl_replay::ModelCheckLimits::default();
        no_transition.limits.max_transitions = 0;
        for (limits, named, value) in [
            (one_state, fsl_replay::ModelCheckLimit::MaxStates, 1),
            (
                no_transition,
                fsl_replay::ModelCheckLimit::MaxTransitions,
                0,
            ),
        ] {
            let cut = search_under(&filament_exact::Cancel::new(), limits);
            assert!(matches!(
                join_pending_finish(check(), cut),
                Ok(fsl_replay::ModelCheckOutcome::Stopped { stop, .. })
                    if stop == named.stop_record(value, None)
            ));
        }

        // A cancelled route ends the search with its cancellation, at the
        // model's construction or in the scan, and leaves no holding verdict.
        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let cut = search_under(&cancel, fsl_replay::ModelCheckLimits::default());
        assert!(
            matches!(
                &cut,
                Ok(PendingFinish::Cut(
                    fsl_foundation::stop_record::StopRecord {
                        cause: fsl_foundation::stop_record::StopCause::Cancelled
                            | fsl_foundation::stop_record::StopCause::Deadline,
                        ..
                    }
                )) | Err(PendingFinishError::Stopped(
                    fsl_foundation::stop_record::StopRecord {
                        cause: fsl_foundation::stop_record::StopCause::Cancelled
                            | fsl_foundation::stop_record::StopCause::Deadline,
                        ..
                    }
                ))
            ),
            "{cut:?}"
        );
        assert!(!matches!(
            join_pending_finish(bounded(), cut),
            Ok(fsl_replay::ModelCheckOutcome::BoundReached { .. })
                | Ok(fsl_replay::ModelCheckOutcome::Holds { .. })
        ));
    }
}
